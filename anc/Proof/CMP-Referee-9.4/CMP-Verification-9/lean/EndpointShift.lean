import FourierConclusion
open Complex CMP6 CMP6.Fourier intervalIntegral
noncomputable section
namespace CMP7
set_option maxHeartbeats 900000
variable {u : ℝ} {q : ℝ → ℂ}
def shift (u : ℝ) (q : ℝ → ℂ) (s : ℝ) := kernel u s*q s

theorem shift_cont (hq : Continuous q) (u : ℝ) : Continuous (shift u q) :=
  (kernel_cont u).mul hq
theorem shift_neg (u : ℝ) (q : ℝ → ℂ) : shift (-u) (shift u q)=q := by
  funext t
  simp only [shift,kernel,ofReal_neg,mul_neg,neg_mul,←mul_assoc,←Complex.exp_add,neg_add_cancel,
    Complex.exp_zero,one_mul]

theorem prim_shift (hq : Continuous q) (u t : ℝ) :
    primitive (shift u (advance u q)) t=kernel u t * primitive q t := by
  have hh (x : ℝ) : HasDerivAt (fun z => kernel u z * primitive q z)
      (shift u (advance u q) x) x := by
    convert (kernel_deriv u x).mul (prim_deriv hq x) using 1
    unfold shift advance
    ring
  rw [primitive,integral_deriv_eq_sub' _ (funext fun x => (hh x).deriv)
    (fun x _ => (hh x).differentiableAt) (shift_cont (advance_cont hq u) u).continuousOn]
  simp [primitive]

theorem right_zero (hq : Continuous q) (u : ℝ) (hz : moment 0 q=0) :
    moment 0 (shift u (advance u q))=0 := by
  have hh := prim_shift hq u 1
  have h0 : primitive q 1=0 := by simpa [primitive,moment,P] using hz
  rw [h0,mul_zero] at hh
  simpa [primitive,moment,P] using hh

theorem dual (hq : Continuous q) (u : ℝ) :
    advance (-u) (shift u (advance u q))=shift u q := by
  funext x
  rw [advance,prim_shift hq u x,ofReal_neg]
  unfold shift advance
  ring

def back (u : ℝ) (w : ℝ → ℂ) := shift (-u) (advance (-u) (shift u w))
theorem back_cont (hq : Continuous q) (u : ℝ) : Continuous (back u q) :=
  shift_cont (advance_cont (shift_cont hq u) _) _
theorem back_inv (hq : Continuous q) (u : ℝ) : advance u (back u q)=q := by
  have h := dual (shift_cont hq u) (-u)
  rw [neg_neg,shift_neg] at h
  exact h
theorem back_shift (u : ℝ) (q : ℝ → ℂ) :
    shift u (back u q)=advance (-u) (shift u q) := by
  simpa [back] using shift_neg (-u) (advance (-u) (shift u q))

theorem prim_low (hq : Continuous q) (hz : moment 0 q=0) :
    moment 1 q = -moment 0 (primitive q) := by
  have h1 : primitive q 1=0 := by simpa [primitive,moment,P] using hz
  have h := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a:=(-1:ℝ)) (b:=1)
    (u:=P 1) (u':=P 0) (v:=primitive q) (v':=q)
    (contP _).continuousOn (prim_cont hq).continuousOn
    (fun z _ => deriv_cast z) (fun z _ => prim_deriv hq z)
    ((contP _).intervalIntegrable _ _) (hq.intervalIntegrable _ _)
  have hl : primitive q (-1)=0 := by simp [primitive]
  change moment 1 q = _ - moment 0 (primitive q) at h
  rwa [h1,hl,mul_zero,mul_zero,sub_zero,zero_sub] at h

def Jet (n : ℕ) (q : ℝ → ℂ) := ∀ i < n, moment i q=0
theorem gain (hq : Continuous q) (hu : u ≠ 0) (hz : moment 0 q=0) {n : ℕ}
    (h : Jet n (advance u q)) : Jet (n+1) q := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => exact hz
    | succ i =>
      have he : moment i (advance u q)=moment i q+I*u*moment i (primitive q) :=
        expansion hq u (contP i)
      rw [h i (by omega),ih i (by omega) (by omega),zero_add] at he
      have hv := (mul_eq_zero.mp he.symm).resolve_left
        (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hu))
      cases i with
      | zero => rw [prim_low hq hz,hv,neg_zero]
      | succ i =>
        have hh := primitive_moment hq i
        rw [hv,mul_zero,ih i (by omega) (by omega),zero_sub] at hh
        exact neg_eq_zero.mp hh.symm
theorem lose (hq : Continuous q) (u : ℝ) {n : ℕ} (h : Jet (n+1) q) :
    Jet n (advance u q) :=
  fun i hi => truncate hq u i (fun j hj => h j (by omega)) i le_rfl

theorem move_right (hq : Continuous q) (hu : u ≠ 0) (hz : moment 0 q=0) {n : ℕ}
    (h : Jet n (shift u q)) : Jet (n+1) (shift u (advance u q)) := by
  apply gain (shift_cont (advance_cont hq u) u) (neg_ne_zero.mpr hu) (right_zero hq u hz)
  rw [dual hq];exact h
end CMP7
