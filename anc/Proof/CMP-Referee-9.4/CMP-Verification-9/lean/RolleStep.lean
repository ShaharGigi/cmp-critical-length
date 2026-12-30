import HermiteData
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
open Complex Polynomial CMP6.Fourier CMP7
open scoped ContDiff
noncomputable section
namespace CMP8
set_option maxHeartbeats 1200000

open Set
abbrev Sm (f : RF) := ContDiff ℝ ∞ f
def wr (h f : RF) : RF := deriv f * h - f * deriv h
variable {n : ℕ} {f g h : RF} {x y l b : ℝ}

theorem sm_d (hf : Sm f) : Sm (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
theorem hasd (hf : Sm f) (x : ℝ) : HasDerivAt f (deriv f x) x :=
  (hf.differentiable (by simp) x).hasDerivAt
theorem sm_wr (hh : Sm h) (hf : Sm f) : Sm (wr h f) :=
  ((sm_d hf).mul hh).sub (hf.mul (sm_d hh))
theorem d_minus (hf : Sm f) (hg : Sm g) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (f-g) x=iteratedDeriv n f x-iteratedDeriv n g x :=
  iteratedDeriv_sub (hf.of_le (ltInf n).le).contDiffAt (hg.of_le (ltInf n).le).contDiffAt
theorem d_comb (hf : Sm f) (hg : Sm g) (c : ℝ) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (f-c • g) x=iteratedDeriv n f x-c*iteratedDeriv n g x := by
  rw [d_minus hf (show Sm (c • g) from hg.const_smul c),iteratedDeriv_const_smul
    (hg.of_le (ltInf n).le).contDiffAt c,smul_eq_mul]

theorem leading (hf : Sm f) (hg : Sm g) (hz : jets n x f) :
    iteratedDeriv n (f*g) x=iteratedDeriv n f x*g x := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    have he : deriv (f*g)=deriv f*g+f*deriv g :=
      funext fun t => ((hasd hf t).mul (hasd hg t)).deriv
    have hd : jets n x (deriv f) :=
      fun j hj => by rw [←iteratedDeriv_succ'];exact hz (j+1) (by omega)
    have ha : Sm (deriv f*g) := (sm_d hf).mul hg
    have hb : Sm (f*deriv g) := hf.mul (sm_d hg)
    rw [iteratedDeriv_succ',he,iteratedDeriv_add (ha.of_le (ltInf n).le).contDiffAt
      (hb.of_le (ltInf n).le).contDiffAt,
      ih (sm_d hf) hg hd, ih hf (sm_d hg) (fun j hj => hz j (by omega)),
      hz n (by omega),zero_mul,add_zero,iteratedDeriv_succ']

theorem wr_lead (hh : Sm h) (hf : Sm f) (hz : jets (n+1) x f) :
    iteratedDeriv n (wr h f) x=iteratedDeriv (n+1) f x*h x := by
  have hd : jets n x (deriv f) :=
    fun j hj => by rw [←iteratedDeriv_succ'];exact hz (j+1) (by omega)
  rw [wr,d_minus (show Sm (deriv f*h) from (sm_d hf).mul hh)
    (show Sm (f*deriv h) from hf.mul (sm_d hh)),leading (sm_d hf) hh hd,
    leading hf (sm_d hh) (fun j hj => hz j (by omega)),hz n (by omega),zero_mul,sub_zero,iteratedDeriv_succ']

theorem wr_loss (hh : Sm h) (hf : Sm f) (hz : jets (n+1) x f) : jets n x (wr h f) := by
  intro j hj
  rw [wr_lead hh hf (fun i hi => hz i (by omega)),hz (j+1) (by omega),zero_mul]

theorem wr_gain (hh : Sm h) (hf : Sm f) (hn : h x ≠ 0) (h0 : f x=0) (hz : jets n x (wr h f)) :
    jets (n+1) x f := by
  intro j hj
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => exact h0
    | succ j =>
      have h1 := hz j (by omega)
      rw [wr_lead hh hf (fun i hi => ih i hi (by omega))] at h1
      exact (mul_eq_zero.mp h1).resolve_right hn

theorem wr_comb (_hh : Sm h) (hf : Sm f) (hg : Sm g) (c : ℝ) :
    wr h (f-c • g)=wr h f-c • wr h g := by
  funext t
  have he : deriv (f-c • g) t=deriv f t-c*deriv g t :=
    ((hasd hf t).sub ((hasd hg t).const_mul c)).deriv
  simp only [wr,Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,he]
  ring

theorem wr_adjust (hh : Sm h) (hf : Sm f) (c : ℝ) :
    wr h (f-c • h)=wr h f := by
  rw [wr_comb hh hf hh,show wr h h=0 by funext z;simp [wr,mul_comm],smul_zero,sub_zero]

theorem rolle (hh : Sm h) (hf : Sm f) (hn : ∀ t ∈ Icc x y, h t ≠ 0)
    (hxy : x<y) (hx : f x=0) (hy : f y=0) : ∃ t ∈ Ioo x y, wr h f t=0 := by
  have hd (t : ℝ) (ht : t ∈ Icc x y) : HasDerivAt (f/h) (wr h f t/(h t)^2) t :=
    (hasd hf t).div (hasd hh t) (hn t ht)
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_zero (f:=f/h) (f':=fun t => wr h f t/(h t)^2)
    hxy (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (by simp [hx,hy]) (fun t ht => hd t (Ioo_subset_Icc_self ht))
  exact ⟨t,ht,(div_eq_zero_iff.mp he).resolve_right
    (pow_ne_zero _ (hn t (Ioo_subset_Icc_self ht)))⟩
end CMP8
