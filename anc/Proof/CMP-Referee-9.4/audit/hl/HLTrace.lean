import HLOrbit
import HLPolynomial
import HLBound
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot

/-! Use the field trace after clearing the denominators of an auxiliary polynomial. -/
open Finset Polynomial Complex
noncomputable section
namespace HL
set_option maxHeartbeats 1500000
variable {ι K : Type*} [Fintype ι] [Field K] [CharZero K] [Algebra ℚ K]
  [FiniteDimensional ℚ K] [IsGalois ℚ K] [Algebra K ℂ]

omit [FiniteDimensional ℚ K] [IsGalois ℚ K] [Algebra K ℂ] [CharZero K] in
theorem ae (σ : K ≃ₐ[ℚ] K) (x : K) (g : ℤ[X]) :
    aeval (σ x) g = σ (aeval x g) :=
  aeval_algHom_apply (σ.restrictScalars ℤ) _ _

theorem integral_sum (v : ι → K) (c : ι → ℤ) (k : ℤ)
    (hk : ∀ i, IsIntegral ℤ (k • v i)) (g : ℤ[X]) (t : ℕ) (ht : g.natDegree ≤ t) :
    ∃ z : ℤ, (k:ℂ)^t * ∑ j : (K ≃ₐ[ℚ] K) × ι,
      (c j.2:ℂ) * aeval (algebraMap K ℂ (j.1 (v j.2))) g = z := by
  let u := (k:K)^t * ∑ i, (c i:K) * aeval (v i) g
  have hi : IsIntegral ℤ u := by
    dsimp [u]
    rw [mul_sum]
    refine IsIntegral.sum _ (fun i _ => ?_)
    rw [mul_left_comm,←zsmul_eq_mul]
    exact (clear_power g t ht _ _ (hk i)).smul _
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace (L:=ℚ) hi)
  have e := trace_eq_sum_automorphisms (K:=ℚ) u
  rw [←hz] at e
  have E := congrArg (algebraMap K ℂ) e
  refine ⟨z, ?_⟩
  rw [Fintype.sum_prod_type,mul_sum]
  simp only [u,map_mul,map_pow,map_intCast,map_sum,algebraMap_int_eq] at E
  simp only [aeval_algebraMap_apply,ae,map_mul,map_pow,map_intCast,map_sum]
  simpa using E.symm

theorem galois_case (x : K) (hx : x ≠ 0) :
    Transcendental ℤ (exp (algebraMap K ℂ x)) := by
  intro ha
  obtain ⟨s,v,c,b,hb,hv,e⟩ := relation x hx ha
  obtain ⟨P,hp,hr⟩ := common v hv
  have hP : P ≠ 0 := by rintro rfl; simp at hp
  let w : ℤ := (Fintype.card (K ≃ₐ[ℚ] K):ℤ)*b
  have hw : w ≠ 0 := mul_ne_zero (by exact Int.ofNat_ne_zero.mpr Fintype.card_pos.ne') hb
  let y := fun j : (K ≃ₐ[ℚ] K) × s => algebraMap K ℂ (j.1 (v j.2))
  refine contradiction P hp y (fun j => c j.2) w P.leadingCoeff hw
    (leadingCoeff_ne_zero.mpr hP) ?_ ?_ (integral_sum v c _
      (fun i => isIntegral_leadingCoeff_smul _ _ (hr i)))
  · intro j
    rw [mem_aroots',Polynomial.map_ne_zero_iff (show Function.Injective (algebraMap ℤ ℂ)
      from Int.cast_injective)]
    refine ⟨hP,?_⟩
    dsimp [y]
    rw [aeval_algebraMap_apply,ae,hr,map_zero,map_zero]
  have hh := Finset.sum_congr (s₁:=univ) rfl (fun σ _ => e σ)
  rw [Fintype.sum_prod_type]
  simpa only [w,y,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Int.cast_mul,Int.cast_natCast,
    sum_const_zero,mul_zero] using hh

end HL
