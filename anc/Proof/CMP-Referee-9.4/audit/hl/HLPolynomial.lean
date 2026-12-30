import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart

open Finset Polynomial Complex
noncomputable section
namespace HL

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]

theorem clean {x : K} (hx : x ≠ 0) (p : ℤ[X]) (hp : p ≠ 0) (he : aeval x p = 0) :
    ∃ q : ℤ[X], q.eval 0 ≠ 0 ∧ aeval x q = 0 := by
  by_cases h : p.eval 0 = 0
  · obtain ⟨q,hq⟩ := X_dvd_iff.mpr (show p.coeff 0 = 0 by rwa [coeff_zero_eq_eval_zero])
    have h0 : q ≠ 0 := fun he => hp (by rw [hq,he,mul_zero])
    have hd : q.natDegree < p.natDegree := by
      rw [hq,natDegree_mul X_ne_zero h0,natDegree_X]; omega
    rw [hq,map_mul,aeval_X] at he
    exact clean hx q h0 ((mul_eq_zero.mp he).resolve_left hx)
  exact ⟨p,h,he⟩
termination_by p.natDegree

theorem common [Algebra ℚ K] [FiniteDimensional ℚ K] (v : ι → K) (hv : ∀ i, v i ≠ 0) :
    ∃ P : ℤ[X], P.eval 0 ≠ 0 ∧ ∀ i, aeval (v i) P = 0 := by
  have he (i : ι) : ∃ p : ℤ[X], p.eval 0 ≠ 0 ∧ aeval (v i) p = 0 := by
    obtain ⟨p,hp,h⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (Algebra.IsAlgebraic.isAlgebraic (R:=ℚ) (v i)))
    exact clean (hv i) p hp h
  choose p h0 h using he
  refine ⟨∏ i, p i, ?_, ?_⟩
  · rw [eval_prod]
    exact prod_ne_zero_iff.mpr (fun i _ => h0 i)
  intro i
  rw [map_prod]
  exact prod_eq_zero (mem_univ i) (h i)

theorem clear_power (g : ℤ[X]) (t : ℕ) (ht : g.natDegree ≤ t)
    (x : K) (k : ℤ) (hi : IsIntegral ℤ (k • x)) :
    IsIntegral ℤ ((k:K)^t * aeval x g) := by
  rw [aeval_eq_sum_range,mul_sum]
  refine IsIntegral.sum _ (fun i h => ?_)
  have hle : i ≤ t := (Nat.le_of_lt_succ (mem_range.mp h)).trans ht
  have hterm := ((hi.pow i).smul (g.coeff i)).smul (k^(t-i))
  simpa only [zsmul_eq_mul,Int.cast_pow,mul_pow,←mul_assoc,
    mul_right_comm _ (g.coeff i:K) ((k:K)^i),←pow_add,Nat.sub_add_cancel hle] using hterm

end HL
