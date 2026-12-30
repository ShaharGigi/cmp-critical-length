import SectionTheorem
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Roots
open Complex Polynomial MeasureTheory Filter Topology Set CMP6.Fourier
noncomputable section
namespace CMP7
set_option maxHeartbeats 1050000
attribute [local instance] Measure.Subtype.measureSpace

theorem cont_zero {w : ℝ → ℂ} (hw : Continuous w) (he : lift2 (cut w hw)=0) :
    ∀ s ∈ seg, w s=0 := by
  have ha : ⇑(cut w hw) =ᵐ[(volume : Measure ↥seg)] (0 : ↥seg → ℂ) := by
    have h : ⇑(lift2 (cut w hw)) =ᵐ[(volume : Measure ↥seg)] ⇑(cut w hw) :=
      ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) volume _
    rw [he] at h
    exact h.symm.trans (Lp.coeFn_zero ℂ 2 volume)
  have ht : w =ᵐ[(volume : Measure ℝ).restrict seg] (0 : ℝ → ℂ) := by
    rw [←MeasurableSet.map_coe_volume (show MeasurableSet seg from measurableSet_Icc)]
    exact (ae_map_iff (measurable_subtype_coe.aemeasurable)
      (isClosed_eq hw continuous_const).measurableSet).mpr ha
  exact fun _ h => Measure.eqOn_Icc_of_ae_eq volume (by norm_num : (-1:ℝ) ≠ 1) ht
    hw.continuousOn continuousOn_const h

def pol (n : ℕ) : ℂ[X] := match n with
  | 0 => 1
  | 1 => X
  | n+2 => C ((n+2:ℂ)⁻¹)*(C (2*(n:ℂ)+3)*X*pol (n+1)-C (n+1:ℂ)*pol n)
theorem eval_pol (n : ℕ) (s : ℝ) : (pol n).eval (s:ℂ)=P n s := by
  induction n using Nat.twoStepInduction with
  | zero => simp [P,pol]
  | one => simp [P,pol]
  | more n h0 h1 =>
    rw [pol,P]
    simp only [eval_mul,eval_sub,eval_X,eval_C,h0,h1]
    ring

theorem poly_zero (p : ℂ[X]) (h : ∀ s ∈ Ioo (-1:ℝ) 1, p.eval (s:ℂ)=0) : p=0 := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply ((Ioo_infinite (by norm_num : (-1:ℝ) < 1)).image ofReal_injective.injOn).mono
  rintro _ ⟨s,hs,rfl⟩
  exact (h s hs).trans (eval_zero).symm

-- Repeated differentiation lowers the unmodulated degree. The leading
-- term of the modulated polynomial is multiplied by the nonzero frequency.
theorem separate {u : ℝ} (hu : u ≠ 0) (p q : ℂ[X])
    (he : ∀ s ∈ Ioo (-1:ℝ) 1, p.eval (s:ℂ)+kernel u s*q.eval (s:ℂ)=0) :
    p=0 ∧ q=0 := by
  by_cases hp : p=0
  · refine ⟨hp,poly_zero q ?_⟩
    intro s hs
    have h := he s hs
    rw [hp,eval_zero,zero_add] at h
    exact (mul_eq_zero.mp h).resolve_left (exp_ne_zero _)
  let k := I*(u:ℂ)
  have hk : k ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hu)
  have hs (s : ℝ) (h : s ∈ Ioo (-1:ℝ) 1) :
      (derivative p).eval (s:ℂ)+kernel u s*(derivative q+C k*q).eval (s:ℂ)=0 := by
    have hd := ((p.hasDerivAt (s:ℂ)).comp_ofReal).add
      ((kernel_deriv u s).mul ((q.hasDerivAt (s:ℂ)).comp_ofReal))
    have h0 := (hd.congr_of_eventuallyEq (f₁:=fun _ => (0:ℂ))
      (Eventually.mono (show ∀ᶠ z in 𝓝 s, z ∈ Ioo (-1:ℝ) 1 from isOpen_Ioo.mem_nhds h) fun z hz => (he z hz).symm)).unique (hasDerivAt_const s 0)
    rw [eval_add,eval_mul,eval_C]
    unfold k
    linear_combination h0
  have hc := (separate hu (derivative p) (derivative q+C k*q) hs).2
  have hq : q=0 := by
    apply Classical.byContradiction;intro hn
    have ha := degree_derivative_lt hn
    rw [show derivative q= -(C k*q) from eq_neg_of_add_eq_zero_left hc,
      degree_neg,degree_C_mul hk] at ha
    exact (lt_irrefl _) ha
  refine ⟨poly_zero p ?_,hq⟩
  intro s h
  simpa [hq] using he s h
termination_by p.degree
decreasing_by exact degree_derivative_lt hp
end CMP7
