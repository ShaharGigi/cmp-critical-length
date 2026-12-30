import Imports
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.Compact
open scoped RealInnerProductSpace
noncomputable section
namespace CMP6
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
set_option maxHeartbeats 650000

-- On any closed invariant subspace where J acts nontrivially there is
-- a nonzero eigenvalue. Maximize the norm on the compact image closure.
theorem mode (J : H →L[ℝ] H) (hc : IsCompactOperator J)
    (sym : ∀ u v, ⟪J u,v⟫ = ⟪u,J v⟫)
    (K : Submodule ℝ H) (closed : IsClosed (K : Set H))
    (stable : ∀ u ∈ K, J u ∈ K) (w : H) (hw : w ∈ K) (hn : J w ≠ 0) :
    ∃ x ∈ K, x ≠ 0 ∧ ∃ r : ℝ, r ≠ 0 ∧ J x = r • x := by
  let D := (K : Set H) ∩ Metric.closedBall 0 1
  let C := closure (J '' D)
  have hC : IsCompact C :=
    (hc.isCompact_closure_image_closedBall 1).of_isClosed_subset isClosed_closure
      (closure_mono (Set.image_mono Set.inter_subset_right))
  have ne : C.Nonempty := ⟨J 0,subset_closure ⟨0,⟨K.zero_mem,by simp⟩,rfl⟩⟩
  obtain ⟨v,hv,hmax⟩ := hC.exists_isMaxOn ne continuous_norm.continuousOn
  have hK : v ∈ K := by
    apply closure_minimal (t := (K : Set H)) _ closed hv
    rintro _ ⟨u,h,rfl⟩
    exact stable u h.1
  have bd (u : H) (hu : u ∈ K) : ‖J u‖ ≤ ‖v‖*‖u‖ := by
    by_cases he : u=0
    · simp [he]
    have hp := norm_pos_iff.mpr he
    have hD : ‖u‖⁻¹ • u ∈ D := by
      refine ⟨K.smul_mem _ hu,?_⟩
      rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ hp.ne']
    have h1 : ‖J (‖u‖⁻¹ • u)‖ ≤ ‖v‖ := hmax (subset_closure ⟨_,hD,rfl⟩)
    rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hp,mul_comm] at h1
    exact h1
  have hp : 0 < ‖v‖ := by
    by_contra! hh
    exact not_le.mpr (norm_pos_iff.mpr hn) ((bd w hw).trans
      (mul_nonpos_of_nonpos_of_nonneg hh (norm_nonneg _)))
  have h2 : ⟪v,v⟫ ≤ ‖J v‖ := by
    apply closure_minimal (t := {y : H | ⟪y,v⟫ ≤ ‖J v‖}) _
      (isClosed_le (continuous_id.inner continuous_const) continuous_const) hv
    rintro _ ⟨u,h,rfl⟩
    have hi := h.2
    rw [Metric.mem_closedBall,dist_zero_right] at hi
    change ⟪J u,v⟫ ≤ _
    rw [sym]
    exact (real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hi)
  rw [real_inner_self_eq_norm_sq] at h2
  have he : ‖J v‖ = ‖v‖^2 := le_antisymm (by simpa [sq] using bd v hK) h2
  have h3 : J (J v) = ‖v‖^2 • v := by
    have hh := bd (J v) (stable v hK)
    rw [he] at hh
    have hu := pow_le_pow_left₀ (norm_nonneg _) hh 2
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    apply le_of_sq_le_sq _ (le_refl 0)
    rw [norm_sub_sq_real,real_inner_smul_right,sym,real_inner_self_eq_norm_sq,
      norm_smul,Real.norm_of_nonneg (sq_nonneg _),he]
    linarith
  by_cases hu : J v + ‖v‖ • v = 0
  · refine ⟨v,hK,norm_pos_iff.mp hp,-‖v‖,neg_ne_zero.mpr hp.ne',?_⟩
    rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hu
  refine ⟨_,K.add_mem (stable v hK) (K.smul_mem _ hK),hu,‖v‖,hp.ne',?_⟩
  rw [map_add,map_smul,h3,smul_add,smul_smul,←sq,add_comm]
end CMP6
