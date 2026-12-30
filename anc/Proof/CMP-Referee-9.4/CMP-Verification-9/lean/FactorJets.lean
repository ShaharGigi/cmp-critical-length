import MixedGram
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
open Complex Polynomial CMP6.Fourier CMP7
open scoped ContDiff
noncomputable section
namespace CMP8
set_option maxHeartbeats 1200000

abbrev Fn := ℝ → ℂ
def vanish (n : ℕ) (t : ℝ) (f : Fn) := ∀ j < n, iteratedDeriv j f t = 0
def lin (a : ℝ) (f : Fn) (z : ℝ) := ((z:ℂ)-a)*f z
def weight (a : ℝ) (r : ℕ) (f : Fn) (z : ℝ) := ((z:ℂ)-a)^r*f z
def clearJet (r s : ℕ) (y : ℝ) (f : Fn) := weight 0 r (weight y s f)
variable {f g : Fn} {a t y : ℝ} {r s n : ℕ}

theorem ltInf (i : ℕ) : (i:WithTop ℕ∞) < ∞ := WithTop.coe_lt_coe.mpr (ENat.coe_lt_top _)

theorem t_smooth (h : Continuous f) : ContDiff ℝ ∞ (transform f) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro m _ x
  rw [funext (transform_jet h m)]
  exact (freq_step h m x).differentiableAt

theorem w_smooth (a : ℝ) (r : ℕ) (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (weight a r f) :=
  (((ofRealCLM.contDiff.sub contDiff_const).pow r).mul h)

theorem d_lin (a : ℝ) (h : ContDiff ℝ ∞ f) (n : ℕ) (t : ℝ) :
    iteratedDeriv (n+1) (lin a f) t =
      ((t:ℂ)-a)*iteratedDeriv (n+1) f t + (n+1:ℂ)*iteratedDeriv n f t := by
  induction n generalizing t with
  | zero =>
    have hx := h.differentiable (by simp) t
    unfold lin
    rw [iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_zero,
      (((deriv_cast t).sub_const (a:ℂ)).mul hx.hasDerivAt).deriv]
    simp [add_comm]
  | succ n ih =>
    rw [iteratedDeriv_succ (n:=n+1),funext ih]
    have h1 := (h.differentiable_iteratedDeriv (n+1) (ltInf _) t).hasDerivAt
    have h2 := (h.differentiable_iteratedDeriv n (ltInf _) t).hasDerivAt
    rw [((((deriv_cast t).sub_const (a:ℂ)).mul h1).add (h2.const_mul (n+1:ℂ))).deriv]
    simp only [←iteratedDeriv_succ,Nat.cast_succ]
    ring

theorem cancel_lin (h : ContDiff ℝ ∞ f) : vanish n t (lin a f) ↔
    vanish (if t=a then n-1 else n) t f := by
  by_cases he : t=a
  · subst t
    rw [if_pos rfl]
    constructor
    · intro H i hi
      have hh := H (i+1) (by omega)
      rw [d_lin _ h,sub_self,zero_mul,zero_add] at hh
      exact (mul_eq_zero.mp hh).resolve_left (by exact_mod_cast Nat.succ_ne_zero i)
    intro H j hj
    cases j with
    | zero => simp [lin]
    | succ j => rw [d_lin _ h,sub_self,zero_mul,H j (by omega),mul_zero,add_zero]
  rw [if_neg he]
  have hne : (t:ℂ)-a ≠ 0 := sub_ne_zero.mpr (ofReal_injective.ne he)
  constructor
  · intro H j hj
    induction j with
    | zero =>
      have hz := H 0 hj
      rw [iteratedDeriv_zero,lin] at hz
      exact (mul_eq_zero.mp hz).resolve_left hne
    | succ j ih =>
      have hz := H (j+1) hj
      rw [d_lin _ h,ih (by omega),mul_zero,add_zero] at hz
      exact (mul_eq_zero.mp hz).resolve_left hne
  intro H j hj
  cases j with
  | zero => simpa [lin] using congrArg (fun c => ((t:ℂ)-a)*c) (H 0 hj)
  | succ j => rw [d_lin _ h,H _ hj,H j (by omega),mul_zero,mul_zero,add_zero]

theorem cancel_weight (h : ContDiff ℝ ∞ f) : vanish n t (weight a r f) ↔
    vanish (if t=a then n-r else n) t f := by
  induction r generalizing n with
  | zero => simp [show weight a 0 f = f by funext z;simp [weight]]
  | succ r ih =>
    rw [show weight a (r+1) f=lin a (weight a r f) by funext z;simp [lin,weight,pow_succ',mul_assoc],
      cancel_lin (w_smooth a r h),ih]
    split
    · rw [Nat.sub_sub,Nat.add_comm 1]
    rfl

def both (r s : ℕ) (y : ℝ) (f : Fn) := vanish r 0 f ∧ vanish s y f

theorem cancel_clear (hy : y ≠ 0) (h : ContDiff ℝ ∞ f) (u v : ℕ) :
    both (r+u) (s+v) y (clearJet r s y f) ↔ both u v y f := by
  simp only [both,clearJet,cancel_weight (w_smooth y s h),cancel_weight h,if_true,
    if_neg hy,if_neg (Ne.symm hy),Nat.add_sub_cancel_left]

theorem has_base (hy : y ≠ 0) (h : ContDiff ℝ ∞ f) : both r s y (clearJet r s y f) :=
  (cancel_clear hy h 0 0).mpr ⟨by intro j hj;omega, by intro j hj;omega⟩
end CMP8
