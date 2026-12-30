import ClearedColumns
open Complex Polynomial CMP6.Fourier CMP7
open scoped ContDiff
noncomputable section
namespace CMP8
set_option maxHeartbeats 1200000

open scoped ComplexInnerProductSpace
variable {r s u v : ℕ} {y : ℝ} {f : Fn}

theorem at_moments (hf : Continuous f) (h : vanish u y (transform f)) :
    Jet u (shift y f) := by
  have he : transform (shift y f) = fun x => transform f (x+y) := by
    funext x
    unfold transform
    congr 1;funext t
    simp only [shift,kernel,←mul_assoc,←exp_add,ofReal_add,mul_add,add_mul]
  intro j hj
  apply jet_moments (shift_cont hf _) j _ j le_rfl
  intro i hi
  rw [he,iteratedDeriv_comp_add_const]
  simp only [zero_add]
  exact h i (by omega)

theorem at_origin (hf : Continuous f) (h : vanish u 0 (transform f)) : Jet u f := by
  simpa [show shift 0 f=f by funext z;simp [shift,kernel]] using at_moments hf h

theorem col_ip (i : Idx r s) :
    lift2 (cut (col r s y i) (col_cont _))=family r s y i := by
  cases i <;> rfl

theorem dens_L2 (c : Idx r s → ℂ) :
    lift2 (cut (dens y c) (dens_cont c))=∑ i, c i • family r s y i := by
  have hw : cut (dens y c) (dens_cont c) =
      ∑ i, c i • cut (col r s y i) (col_cont _) := by
    apply ContinuousMap.ext
    intro t
    change dens y c t=_
    simp only [dens,Finset.sum_apply,Pi.smul_apply,ContinuousMap.sum_apply,ContinuousMap.smul_apply]
    rfl
  rw [hw,map_sum]
  simp_rw [map_smul,col_ip]

def Test (r s u v : ℕ) (y : ℝ) : Prop :=
  ∀ c : Idx r s → ℂ, Jet u (dens y c) → Jet v (shift y (dens y c)) → c=0

theorem gram_test (σ : Idx r s ≃ Idx u v)
    (hg : (gram (family r s y) (family u v y) σ).det ≠ 0) : Test r s u v y := by
  intro c h k
  have ho := section_orth (dens_cont c) h k
  rw [dens_L2,←family_span] at ho
  rw [←isUnit_iff_ne_zero,←Matrix.isUnit_iff_isUnit_det,←Matrix.mulVec_injective_iff_isUnit] at hg
  apply hg
  rw [Matrix.mulVec_zero]
  funext i
  have hz := (Submodule.mem_orthogonal _ _).mp ho (family u v y (σ i))
    (Submodule.subset_span (Set.mem_range_self _))
  simp only [inner_sum,inner_smul_right] at hz
  simpa only [Matrix.mulVec,dotProduct,gram,Matrix.of_apply,Pi.zero_apply,mul_comm] using hz

theorem test_apply (H : Test r s u v y) (hy : y ≠ 0) (c : Idx r s → ℂ)
    (h : both (r+u) (s+v) y (clearJet r s y (transform (dens y c)))) : c=0 := by
  obtain ⟨ha,hb⟩ := (cancel_clear hy (t_smooth (dens_cont c)) u v).mp h
  exact H c (at_origin (dens_cont _) ha) (at_moments (dens_cont _) hb)
end CMP8
