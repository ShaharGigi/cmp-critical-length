import Inertia
open scoped RealInnerProductSpace
open Finset
noncomputable section
namespace CMP
set_option maxHeartbeats 1200000
variable {I J : Type} [Fintype I]

-- Each column is one cardinal polynomial sampled on the remaining positive poles.
theorem row_estimate (f M z : I → ℝ) (hf : ∀ i, |f i| ≤ M i) :
    (∑ i, f i * z i)^2 ≤ (∑ i, M i)^2 * (∑ i, (z i)^2) := by
  let Z := ∑ i, (z i)^2
  have hz : 0 ≤ Z := sum_nonneg fun _ _ => sq_nonneg _
  have bound (i : I) : |z i| ≤ Real.sqrt Z := by
    rw [←Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (single_le_sum (f := fun i => (z i)^2)
      (fun j _ => sq_nonneg _) (mem_univ i))
  have h : |∑ i, f i * z i| ≤ (∑ i, M i) * Real.sqrt Z := by
    apply (abs_sum_le_sum_abs _ _).trans
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    rw [abs_mul]
    exact mul_le_mul (hf _) (bound i) (abs_nonneg _) ((abs_nonneg _).trans (hf _))
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,mul_pow,Real.sq_sqrt hz] at hh
  exact hh

-- Countably many positive masses, including the infinitely many negative
-- Bessel roots. We normalize by a common lower bound on negative weights.
theorem leakage (mu : J → ℝ) (hmu : ∀ j, 0 ≤ mu j) (hs : Summable mu)
    (A : J → I → ℝ) (M z : I → ℝ)
    (hA : ∀ j i, |A j i| ≤ M i)
    (loss : (∑' j, mu j)*(∑ i, M i)^2 < 1) (hz : z ≠ 0) :
    (∑' j, mu j*(∑ i, A j i * z i)^2) < ∑ i, (z i)^2 := by
  let D := ∑ i, (z i)^2
  let C := (∑ i, M i)^2 * D
  have hd : 0 < D := by
    obtain ⟨i,hi⟩ : ∃ i, z i ≠ 0 := by
      by_contra! h
      exact hz (funext h)
    exact sum_pos' (fun i _ => sq_nonneg _) ⟨i,mem_univ i,sq_pos_of_ne_zero hi⟩
  have le (j : J) : mu j*(∑ i, A j i * z i)^2 ≤ mu j*C :=
    mul_le_mul_of_nonneg_left (row_estimate (A j) M z (hA j)) (hmu j)
  have top := hs.mul_right C
  have low := Summable.of_nonneg_of_le (fun j => mul_nonneg (hmu j) (sq_nonneg _)) le top
  apply lt_of_le_of_lt (low.tsum_le_tsum le top)
  rw [tsum_mul_right]
  change (∑' j, mu j)*((∑ i, M i)^2*D) < D
  rw [←mul_assoc]
  exact mul_lt_of_lt_one_left hd loss

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

-- Assemble the infinite signed quadrature estimate and the odd power.
theorem positive_tail (L U : H →ₗ[ℝ] H) (P : H →ₗ[ℝ] (I → ℝ)) (W : (I → ℝ) →ₗ[ℝ] H)
    (sym : ∀ u v, ⟪L u,v⟫ = ⟪u,L v⟫)
    (inv : ∀ u, L (U u)=u) (inj : Function.Injective L)
    (pos : ∀ v, P v = 0 → v ≠ 0 → 0 < ⟪L v,v⟫)
    (e f : H) (hf : f ≠ 0) (b : ℕ)
    (tail : ∀ j < b, ⟪(L^j) e,f⟫=0)
    (spanW : ∀ z, ∃ c : Fin b → ℝ, W z = ∑ i, c i • ((U^(i.val+2)) e))
    (mu : J → ℝ) (hmu : ∀ j, 0 ≤ mu j) (hs : Summable mu)
    (A : J → I → ℝ) (M : I → ℝ) (hA : ∀ j i, |A j i| ≤ M i)
    (loss : (∑' j, mu j)*(∑ i, M i)^2 < 1)
    (weight : ℝ) (hw : 0 < weight)
    (repr : ∀ z, ⟪L (W z),W z⟫ ≤ weight*((∑' j, mu j*(∑ i, A j i * z i)^2) -
          ∑ i, (z i)^2)) :
    0 < ⟪(L^(2*b+1)) f,f⟫ := by
  apply SplitTest.green_positive L U P W sym inv inj pos _ e f hf b tail spanW
  intro z hz
  exact lt_of_le_of_lt (repr z) (mul_neg_of_pos_of_neg hw
    (sub_neg.mpr (leakage mu hmu hs A M z hA loss hz)))

end CMP
