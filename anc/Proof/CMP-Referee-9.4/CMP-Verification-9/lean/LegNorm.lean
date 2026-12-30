import Legendre
open Complex MeasureTheory intervalIntegral
open scoped ComplexConjugate
noncomputable section
namespace CMP6.Fourier
set_option maxHeartbeats 850000

theorem realP (n : ℕ) (x : ℝ) : conj (P n x)=P n x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [P]
  | one => simp [P]
  | more n h0 h1 => rw [P];simp [h0,h1,map_ofNat]

theorem primP (m : ℕ) (u : ℝ) :
    (2*(m:ℂ)+3)*primitive (P (m+1)) u=P (m+2) u-P m u := by
  let f := fun x => P (m+2) x-P m x
  have hd (x : ℝ) : HasDerivAt f ((2*(m:ℂ)+3)*P (m+1) x) x := by
    rw [←deriv_gap]; exact (hasP _ _).sub (hasP _ _)
  have hl : f (-1) = 0 := by
    unfold f;rw [edge _ _ (by norm_num),edge _ _ (by norm_num),pow_add]
    norm_num
  rw [primitive,←intervalIntegral.integral_const_mul,integral_deriv_eq_sub' f
    (funext fun x => (hd x).deriv) (fun x _ => (hd x).differentiableAt)
    ((continuous_const.mul (contP _)).continuousOn),hl,sub_zero]

theorem avgP (n : ℕ) : moment (n+1) (P 0)=0 := by
  have h := primP n 1
  rw [edge _ _ (by norm_num),edge _ _ (by norm_num)] at h
  norm_num at h
  simpa [P,moment,primitive] using h.resolve_left
    (by exact_mod_cast (by omega : 2*n+3 ≠ 0))

theorem leg_step (m n : ℕ) :
    (2*(n:ℂ)+3)*(moment (n+1) (P (m+1)) - moment (n+1) (P (m-1))) =
    (2*(m:ℂ)+1)*(moment n (P m)-moment (n+2) (P m)) := by
  have hp (u : ℝ) : P (m+1) u-P (m-1) u =
      (2*(m:ℂ)+1)*primitive (P m) u - (if m=0 then 2 else 0) := by
    cases m with
    | zero => simp [P,primitive];ring
    | succ m =>
      simp only [Nat.succ_sub_one, Nat.succ_ne_zero, if_false, sub_zero]
      rw [Nat.cast_succ,show 2*((m:ℂ)+1)+1=2*m+3 by ring,primP]
  have hh : moment (n+1) (P (m+1))-moment (n+1) (P (m-1)) =
      (2*(m:ℂ)+1)*moment (n+1) (primitive (P m)) := by
    have hz := avgP n
    simp only [moment,P,mul_one] at hz
    unfold moment
    rw [←integral_sub (((contP _).mul (contP _)).intervalIntegrable _ _)
      (((contP _).mul (contP _)).intervalIntegrable _ _)]
    simp_rw [←mul_sub,hp,mul_sub,mul_left_comm (P _ _) (2*(m:ℂ)+1)]
    rw [integral_sub ((continuous_const.mul ((contP _).mul (prim_cont (contP _)))).intervalIntegrable _ _)
      (((contP _).mul continuous_const).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const,hz,zero_mul,sub_zero]
  rw [hh,mul_left_comm,primitive_moment (contP _)]

theorem off_diag (m n : ℕ) (hlt : m < n) : moment n (P m)=0 := by
  induction m using Nat.strong_induction_on generalizing n with
  | h m ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases m with
      | zero => exact avgP _
      | succ m =>
        have h := leg_step m n
        rw [ih (m-1) (by omega) (n+1) (by omega),ih m (by omega) n (by omega),
          ih m (by omega) (n+2) (by omega),sub_zero,sub_zero,mul_zero] at h
        exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast (by omega : 2*n+3 ≠ 0))

theorem normP (m : ℕ) : (2*(m:ℂ)+1)*moment m (P m)=2 := by
  induction m with
  | zero => norm_num [moment,P]
  | succ m ih =>
    have h := leg_step m m
    rw [off_diag (m-1) (m+1) (by omega),off_diag m (m+2) (by omega),sub_zero,sub_zero,ih] at h
    rw [Nat.cast_succ,show 2*((m:ℂ)+1)+1=2*m+3 by ring];exact h
end CMP6.Fourier
