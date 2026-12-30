import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Algebra.Group.UniqueProds.VectorSpace
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart
import Mathlib.Tactic.Ring
/-! Formal exponent sums and their simultaneous vanishing on the Galois orbit. -/
open Finset Polynomial Complex
noncomputable section
namespace HL
set_option maxHeartbeats 1000000
variable {K : Type*} [Field K] [CharZero K] [Algebra ℚ K] [Algebra K ℂ]

def liftE (σ : K ≃ₐ[ℚ] K) : AddMonoidAlgebra ℤ K →ₐ[ℤ] ℂ :=
  AddMonoidAlgebra.lift ℤ K ℂ (expMonoidHom.comp
    (((algebraMap K ℂ).comp σ.toRingEquiv.toRingHom).toAddMonoidHom.toMultiplicative))

def formal (q : ℤ[X]) (x : K) : AddMonoidAlgebra ℤ K :=
  ∑ i ∈ q.support, AddMonoidAlgebra.single (i • x) (q.coeff i)

omit [Algebra ℚ K] [Algebra K ℂ] in
theorem formal_ne {q : ℤ[X]} (hq : q ≠ 0) {x : K} (hx : x ≠ 0) :
    formal q x ≠ 0 := by
  classical
  obtain ⟨i,hi⟩ := support_nonempty.mpr hq
  intro he
  have h := congrArg (fun v : AddMonoidAlgebra ℤ K => v (i • x)) he
  change (∑ j ∈ q.support, Finsupp.single (j • x) (q.coeff j)) (i • x) = 0 at h
  rw [Finsupp.finset_sum_apply,Finset.sum_eq_single_of_mem i hi] at h
  · exact (mem_support_iff.mp hi) (by simpa using h)
  intro j _ hj
  rw [Finsupp.single_apply,if_neg]
  simp only [nsmul_eq_mul,mul_left_inj' hx,Nat.cast_inj];exact hj

theorem spec (σ : K ≃ₐ[ℚ] K) (q : ℤ[X]) (x : K) :
    liftE σ (formal q x) = aeval (exp (algebraMap K ℂ (σ x))) q := by
  rw [formal,map_sum,aeval_def,eval₂_eq_sum,Polynomial.sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [liftE,AddMonoidAlgebra.lift_single,MonoidHom.comp_apply]
  change _ • exp (algebraMap K ℂ (σ (i • x))) = _
  rw [map_nsmul,map_nsmul,nsmul_eq_mul,exp_nat_mul,Algebra.smul_def]

theorem joint [Fintype (K ≃ₐ[ℚ] K)] (x : K) (hx : x ≠ 0)
    (ha : IsAlgebraic ℤ (exp (algebraMap K ℂ x))) :
    ∃ f : AddMonoidAlgebra ℤ K, f ≠ 0 ∧ ∀ σ : K ≃ₐ[ℚ] K, liftE σ f = 0 := by
  obtain ⟨q,hq,he⟩ := ha
  refine ⟨∏ τ : K ≃ₐ[ℚ] K, formal q (τ x),
    prod_ne_zero_iff.mpr (fun τ _ => formal_ne hq ((map_ne_zero_iff τ τ.injective).mpr hx)),?_⟩
  intro σ
  rw [map_prod]
  exact prod_eq_zero (mem_univ σ.symm) (by rw [spec,σ.apply_symm_apply,he])


theorem relation [Fintype (K ≃ₐ[ℚ] K)] (x : K) (hx : x ≠ 0)
    (ha : IsAlgebraic ℤ (exp (algebraMap K ℂ x))) :
    ∃ (s : Finset K) (v : s → K) (c : s → ℤ) (b : ℤ), b ≠ 0 ∧
      (∀ i, v i ≠ 0) ∧ ∀ σ : K ≃ₐ[ℚ] K,
        (b:ℂ) + ∑ i, (c i:ℂ) * exp (algebraMap K ℂ (σ (v i))) = 0 := by
  classical
  obtain ⟨f,hf,h⟩ := joint x hx ha
  obtain ⟨y,hy⟩ := Finsupp.support_nonempty_iff.mpr hf
  refine ⟨f.support.erase y, fun i => i.val-y, fun i => f i, f y, Finsupp.mem_support_iff.mp hy,
    fun i => sub_ne_zero.mpr (ne_of_mem_erase i.prop), fun σ => ?_⟩
  have e : ∑ t ∈ f.support, (f t:ℂ) * exp (algebraMap K ℂ (σ t)) = 0 := by
    have ee := h σ
    rw [liftE, AddMonoidAlgebra.lift_apply',Finsupp.sum] at ee
    exact ee
  rw [←add_sum_erase _ _ hy] at e
  rw [← sum_coe_sort] at e
  simp_rw [map_sub,exp_sub,←mul_div_assoc]
  rw [← Finset.sum_div,eq_neg_of_add_eq_zero_right e]
  have hn := exp_ne_zero (algebraMap K ℂ (σ y))
  field_simp
end HL
