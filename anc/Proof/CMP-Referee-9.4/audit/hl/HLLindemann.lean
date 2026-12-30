import HLTrace
import Mathlib.Analysis.Complex.Polynomial.Basic

open Polynomial Complex IntermediateField
noncomputable section
namespace HL
set_option maxHeartbeats 1500000

/-- The Hermite–Lindemann theorem over the integers. -/
theorem transcendental_exp {a : ℂ} (ha : a ≠ 0) (halg : IsAlgebraic ℤ a) :
    Transcendental ℤ (Complex.exp a) := by
  let E := IntermediateField.adjoin ℚ ({a} : Set ℂ)
  have ha' := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mp halg).isIntegral
  letI : FiniteDimensional ℚ E := IntermediateField.adjoin.finiteDimensional ha'
  let K := IntermediateField.normalClosure ℚ E ℂ
  have hK : IsNormalClosure ℚ E K :=
    Algebra.IsAlgebraic.isNormalClosure_normalClosure (fun _ => IsAlgClosed.splits_codomain _)
  letI : Normal ℚ K := hK.normal
  letI : IsGalois ℚ K := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  have hmem : a ∈ K :=
    IntermediateField.le_normalClosure E (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton a))
  exact galois_case (K:=K) ⟨a,hmem⟩ (fun h => ha (congrArg Subtype.val h))

end HL
