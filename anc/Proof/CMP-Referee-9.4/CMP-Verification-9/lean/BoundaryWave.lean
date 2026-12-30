import PurePhase
open Complex Polynomial CMP6.Fourier CMP7
open scoped ContDiff
noncomputable section
namespace CMP8
set_option maxHeartbeats 1200000

open intervalIntegral
variable {p q : ℂ[X]} {n : ℕ}

theorem low_const (h : low n p) (c : ℂ) : low n (C c*p) := by
  by_cases hc : c=0
  · rw [hc,map_zero,zero_mul];exact low_zero _
  rwa [low, degree_C_mul hc]

theorem low_up (h : low n p) : low (n+1) p :=
  lt_trans h (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n))

theorem low_pow (a : ℝ) (n : ℕ) : ((X-C (a:ℂ))^n).degree = (n:WithBot ℕ) := by
  rw [degree_pow,degree_X_sub_C,nsmul_one]

theorem low_times (a : ℝ) (k : ℕ) (h : low n p) :
    low (k+n) ((X-C (a:ℂ))^k*p) := by
  rw [low,degree_mul,low_pow,Nat.cast_add]
  exact WithBot.add_lt_add_left (WithBot.coe_ne_bot) h

theorem low_delta (a : ℝ) (c : ℂ) (h : low n p) :
    low (n+1) (C c*(X-C (a:ℂ))^n-p) := by
  refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt (low_const ?_ _) (low_up h))
  rw [low,low_pow];exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n)

theorem low_leg (i : ℕ) : low (i+1) (pol i) := by
  induction i using Nat.twoStepInduction with
  | zero => rw [pol,low,degree_one];exact WithBot.coe_lt_coe.mpr (by decide : 0<1)
  | one => rw [pol,low,degree_X];exact WithBot.coe_lt_coe.mpr (by decide : 1<2)
  | more n h k =>
    rw [pol,mul_assoc]
    apply low_const
    refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt (low_const ?_ _) (low_const (low_up (low_up h)) _))
    have aux := low_times 0 1 k
    simpa only [ofReal_zero,map_zero,sub_zero,pow_one,show 1+(n+1+1)=n+2+1 by omega] using aux

def shifted (a : ℝ) (p : ℂ[X]) := shift (-a) (Pev p)
theorem shifted_kernel (a w t : ℝ) (p : ℂ[X]) :
    kernel w t * shifted a p t = kernel (w-a) t * Pev p t := by
  simp only [shifted,shift,kernel,←mul_assoc,←Complex.exp_add,ofReal_neg,ofReal_sub]
  congr 2
  ring

theorem trig_factor (a w : ℝ) (p : ℂ[X]) :
    I*((w:ℂ)-a)*transform (shifted a p) w =
      kernel 1 w*(kernel 1 (-a)*Pev p 1) -
      kernel (-1) w*(kernel (-1) (-a)*Pev p (-1)) -
      transform (shifted a (derivative p)) w := by
  have h := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a:=(-1:ℝ)) (b:=1)
    (u:=kernel (w-a)) (u':=fun t => I*(↑(w-a):ℂ)*kernel (w-a) t) (v:=Pev p) (v':=Pev (derivative p))
    (kernel_cont _).continuousOn (pc _).continuousOn
    (fun t _ => kernel_deriv _ _) (fun t _ => (p.hasDerivAt (t:ℂ)).comp_ofReal)
    ((continuous_const.mul (kernel_cont _)).intervalIntegrable _ _) ((pc _).intervalIntegrable _ _)
  dsimp only at h
  simp_rw [mul_assoc (I*(↑(w-a):ℂ))] at h
  rw [intervalIntegral.integral_const_mul] at h
  have hk (t : ℝ) : kernel (w-a) t = kernel t w * kernel t (-a) := by
    rw [kernel,kernel,kernel,←Complex.exp_add,ofReal_neg,ofReal_sub]
    congr 1;ring
  rw [hk 1,hk (-1),ofReal_sub] at h
  unfold transform
  simp_rw [shifted_kernel]
  linear_combination h

def boundary (a : ℝ) (n : ℕ) (c : ℂ) (p : ℂ[X]) :=
  C I⁻¹ * (C c*(X-C (a:ℂ))^n-p)

theorem wave_exists (a : ℝ) (hp : low n p) :
    ∃ u v, low n u ∧ low n v ∧ weight a n (transform (shifted a p))=wave u v := by
  induction n generalizing p with
  | zero =>
    refine ⟨0,0,low_zero _,low_zero _,?_⟩
    rw [low_end hp]
    funext w
    simp [weight,transform,shifted,shift,Pev,wave,term]
  | succ n ih =>
    obtain ⟨u,v,hu,hv,he⟩ := ih (low_deriv hp)
    let c := kernel 1 (-a)*Pev p 1
    let d := -(kernel (-1) (-a)*Pev p (-1))
    refine ⟨boundary a n c u,boundary a n d v,low_const (low_delta _ _ hu) _,
      low_const (low_delta _ _ hv) _,?_⟩
    funext w
    have hw := congrFun he w
    simp only [weight,wave,Pi.add_apply,term,Pev] at hw
    simp only [weight,wave,Pi.add_apply,term,Pev,boundary,eval_mul,eval_C,eval_sub,
      eval_pow,eval_X,pow_succ,c,d]
    apply mul_left_cancel₀ I_ne_zero
    have hi := mul_inv_cancel₀ I_ne_zero
    have ht := trig_factor a w p
    unfold Pev at ht
    simp only [ofReal_neg,ofReal_one] at ht ⊢
    generalize (↑w - ↑a:ℂ)^n = U at *
    linear_combination U*ht - hw -
      (kernel 1 w * (kernel 1 (-a)*p.eval (1:ℂ)*U - u.eval (w:ℂ)) +
       kernel (-1) w * (-(kernel (-1) (-a)*p.eval (-1:ℂ))*U - v.eval (w:ℂ)))*hi
end CMP8
