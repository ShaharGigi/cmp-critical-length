import Endpoints
open Complex Polynomial CMP6.Fourier CMP7 CMP8
open scoped ContDiff
noncomputable section
namespace Osc
set_option maxHeartbeats 1250000


variable {m r s a n : ℕ} {f : Fn} {q : ℂ[X]}

def W : ℂ[X] := 1-X^2

def four (a j : ℕ) := transform (Pev (W^a * X^j))

def G (a s j : ℕ) := weight 0 s (four a j)

theorem noShift (q : ℂ[X]) : shifted 0 q = Pev q := by
  funext x
  simp [shifted,shift,kernel]

theorem stepLow (hq : low (r+1) q) (a : ℕ) :
    low (r+1+1) (C (-2*((a:ℂ)+1))*(X*q)+W*derivative q) := by
  have hx (n k : ℕ) (p : ℂ[X]) (h : low n p) : low (k+n) (X^k*p) := by
    simpa using low_times 0 k h
  apply lt_of_le_of_lt (degree_add_le _ _)
  apply max_lt
  · apply low_const
    simpa [show 1+(r+1)=r+1+1 by omega] using hx _ 1 q hq
  rw [W,sub_mul,one_mul]
  apply lt_of_le_of_lt (degree_sub_le _ _)
  apply max_lt (low_up (low_up (low_deriv hq)))
  simpa only [show 2+r=r+1+1 by omega] using hx _ 2 _ (low_deriv hq)

theorem recurWave (a : ℕ) (q : ℂ[X]) (t : ℝ) :
    (t:ℂ)*transform (Pev (W^(a+1)*q)) t =
    I * transform (Pev (W^a*(C (-2*((a:ℂ)+1))*(X*q)+W*derivative q))) t := by
  have hd : derivative (W^(a+1)*q) = W^a*(C (-2*((a:ℂ)+1))*(X*q)+W*derivative q) := by
    rw [derivative_mul,derivative_pow,Nat.add_sub_cancel,pow_succ]
    have hw : derivative W = -2*X := by
      norm_num [W,derivative_pow]
      exact map_ofNat C 2
    rw [hw]
    push_cast
    simp only [map_mul,map_neg,map_add,map_one,map_ofNat]
    ring
  have h := trig_factor 0 t (W^(a+1)*q)
  rw [hd,noShift,noShift] at h
  simp [Pev,W] at h
  apply mul_left_cancel₀ I_ne_zero
  rw [←mul_assoc,←mul_assoc I I,I_mul_I,neg_one_mul]
  simpa [Pev,W] using h

theorem weightedMem (hq : low (r+1) q) (a : ℕ) :
    Member (a+r+1) (weight 0 (r+1+2*a) (transform (Pev (W^a*q)))) := by
  induction a generalizing r q with
  | zero =>
    simp only [zero_add,mul_zero,add_zero,pow_zero,one_mul]
    obtain ⟨p,b,hp,hb,h⟩ := wave_exists 0 hq
    rw [noShift] at h
    exact ⟨p,b,hp,hb,h.symm⟩
  | succ a ih =>
    rw [show a+1+r+1=a+(r+1)+1 by omega]
    have h := member_scale I (ih (stepLow hq a))
    convert h using 1
    funext t
    simp only [weight,ofReal_zero,sub_zero,Pi.smul_apply,smul_eq_mul]
    rw [show r+1+2*(a+1) = r+1+1+2*a+1 by omega,pow_succ,mul_assoc,recurWave]
    ring

theorem memberG (hm : a+r=m+1) (hs : s+r=2*m+2) (j : Fin r) :
    Member (m+1) (G a s j.val) := by
  cases r with
  | zero => exact Fin.elim0 j
  | succ r =>
    rw [show m+1=a+r+1 by omega,show s=r+1+2*a by omega]
    exact weightedMem (by rw [low,degree_X_pow];exact WithBot.coe_lt_coe.mpr j.isLt) a

def phi (m : ℕ) : Fn :=
  (2*I^m)⁻¹ • weight 0 (m+1) (transform (P m))

theorem phi_mem (m : ℕ) : Member (m+1) (phi m) := by
  obtain ⟨p,q,hp,hq,h⟩ := wave_exists 0 (low_leg m)
  rw [leg_zero] at h
  exact member_scale _ ⟨p,q,hp,hq,h.symm⟩

theorem phi_eval (m : ℕ) {x : ℝ} (hx : 0<x) :
    phi m x = (x:ℂ)^(m+1) * (CMP6.sph x m : ℂ) := by
  simp only [phi,Pi.smul_apply,weight,ofReal_zero,sub_zero,smul_eq_mul,trans_bessel _ hx]
  field_simp
  ring

theorem phi_low (m : ℕ) : vanish (2*m+1) 0 (phi m) := by
  have hv : vanish (2*m+1) 0 (weight 0 (m+1) (transform (P m))) := by
    rw [cancel_weight (t_smooth (contP _)),if_pos rfl,show 2*m+1-(m+1)=m by omega]
    exact pure_vanish _
  intro j hj
  rw [phi,d_scale (w_smooth _ _ (t_smooth (contP _))),hv _ hj,mul_zero]

theorem phi_ne (m : ℕ) : phi m ≠ 0 := by
  have ht := (first m).1.1
  have h : 0 < xi m / 2 := by positivity
  intro he
  have hz := congrFun he (xi m/2)
  rw [phi_eval m h,Pi.zero_apply] at hz
  exact (mul_ne_zero (pow_ne_zero _ (ofReal_ne_zero.mpr h.ne'))
    (ofReal_ne_zero.mpr (before m h (by linarith)).ne')) hz


theorem memberD (hf : Member n f) : Member n (deriv f) := by
  obtain ⟨p,q,hp,hq,rfl⟩ := hf
  let step (a : ℝ) (b : ℂ[X]) := C (I*a)*b + derivative b
  have hl (a : ℝ) (b : ℂ[X]) (hb : low n b) : low n (step a b) :=
    lt_of_le_of_lt (degree_add_le _ _) (max_lt (low_const hb _) (low_deriv (low_up hb)))
  have hh (a : ℝ) (b : ℂ[X]) (x : ℝ) :
      HasDerivAt (term a b) (term a (step a b) x) x := by
    have hd := (kernel_deriv a x).mul ((b.hasDerivAt (x:ℂ)).comp_ofReal)
    convert hd using 1
    simp only [term,step,Pev,eval_add,eval_mul,eval_C]
    ring
  refine ⟨_,_,hl 1 p hp,hl (-1) q hq,?_⟩
  funext x
  exact ((hh _ p x).add (hh _ q x)).deriv.symm

theorem iterD (hf : Member n f) (j : ℕ) : Member n (iteratedDeriv j f) := by
  induction j with
  | zero => exact hf
  | succ j ih => rw [iteratedDeriv_succ]; exact memberD ih

theorem stack (i j : ℕ) (f : Fn) :
    iteratedDeriv i (iteratedDeriv j f) = iteratedDeriv (i+j) f := by
  induction i with
  | zero => rw [iteratedDeriv_zero,zero_add]
  | succ i ih => rw [iteratedDeriv_succ,ih,Nat.succ_add,iteratedDeriv_succ]

theorem killed (hf : Member n f) (hv : vanish (2*n) 0 f) : f=0 := by
  obtain ⟨p,q,hp,hq,rfl⟩ := hf
  have hz := even_free n 0 (by norm_num : (0:ℝ)<1)
  obtain ⟨rfl,rfl⟩ := hz p q hp hq ⟨hv,fun j hj => by omega⟩
  exact zero_wave

theorem phi_high (m : ℕ) : iteratedDeriv (2*m+1) (phi m) 0 ≠ 0 := by
  intro he
  apply phi_ne m
  apply killed (phi_mem m)
  intro j hj
  by_cases h : j=2*m+1
  · exact h.symm ▸ he
  exact phi_low m _ (by omega)
end Osc
