import PolySpan
import Compression
import Sections
open Finset Audit
open scoped RealInnerProductSpace
noncomputable section
namespace CMP6
set_option maxHeartbeats 1200000
variable {a b p : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {I : Type}

def wt (x : ℝ) (t : Roots a) := D a/(t:ℝ)^2 * s x t^3
theorem weight_eq (x : ℝ) (t : Roots a) :
    wt x t=D a*(t:ℝ)/(t-x)^3 := by
  rw [wt,pole_eq,div_pow,div_mul_div_comm]
  have ht := t.property.1
  by_cases h : (t:ℝ)-x=0
  · simp [h]
  field_simp
  ring

-- The hypotheses refer only to enumerated real roots and numerical inequalities.
structure Layout (N : Nodes b p) (a : ℕ) (x : ℝ) (I : Type) where
  regular : Regular a x
  enum : (Fin (p+1) ⊕ (Fin (l b) ⊕ I)) ≃ Roots a
  neg : ∀ i, s x (enum (.inl i)) = pole N.X (N.y i)
  cancel : ∀ j, s x (enum (.inr (.inl j))) = z N j
  support : ∀ i, survives N (s x (enum (.inr (.inr i))))
  unit : ℝ
  positive : 0 < unit
  lower : ∀ i, wt x (enum (.inl i)) ≤ -unit
  forward : ℕ → ℝ
  nonneg : ∀ j, 0 ≤ forward j
  bound : ∀ j, forward j ≤ a₃ b/((l b:ℝ)+j)^3+a₂ b/((l b:ℝ)+j)^2
  splitMass : (∑' i : I, wt x (enum (.inr (.inr i)))/unit) ≤ (∑' j, forward j)+mirror b

variable {N : Nodes b p} {x : ℝ}
namespace Layout
variable (Z : Layout N a x I)

def μ (i : I) := wt x (Z.enum (.inr (.inr i)))/Z.unit
def negW (i : Fin (p+1)) := -wt x (Z.enum (.inl i))/Z.unit
def point (i : I) := s x (Z.enum (.inr (.inr i)))

theorem low (i : Fin (p+1)) : 1 ≤ Z.negW i := by
  rw [negW,le_div_iff₀ Z.positive]
  linarith [Z.lower i]
theorem nonnegative (i : I) : 0 ≤ Z.μ i := by
  have h := (Z.support i).1
  unfold μ wt
  have he : 0 < s x (Z.enum (.inr (.inr i))) := by linarith
  have hp := dp a
  have hu := Z.positive
  positivity

def project (A : Jacobi a H) : H →ₗ[ℝ] (Fin (p+1) → ℝ) :=
  LinearMap.pi fun i => (innerSL ℝ (A.V (Z.enum (.inl i)))).toLinearMap

variable [CompleteSpace H] (A : Jacobi a H)
theorem positive_rest (hc : IsCompactOperator A.J) (v : H) (hv : Z.project A v = 0)
    (hne : v ≠ 0) : 0 < ⟪A.L x v,v⟫ := by
  have hp (t : Roots a) (ht : ⟪A.V t,v⟫ ≠ 0) : 0 < lam x t := by
    suffices hh : 0 < s x t by exact inv_pos.mp hh
    obtain ⟨i,rfl⟩ := Z.enum.surjective t
    rcases i with j|j
    · exact (ht (congrFun hv j)).elim
    rcases j with j|j
    · rw [Z.cancel,z]
      have ht' := N.tp j j.isLt
      have hx := N.x0
      positivity
    linarith [(Z.support j).1]
  obtain ⟨t,ht⟩ : ∃ t, ⟪A.V t,v⟫ ≠ 0 := by
    by_contra! hz
    have h := (A.parseval hc v v).tsum_eq
    simp only [hz,mul_zero,tsum_zero] at h
    exact hne (inner_self_eq_zero.mp h.symm)
  have h := A.spectral_power hc x 1 v
  simp only [pow_one] at h
  refine hasSum_lt (i:=t) ?_ ?_ hasSum_zero h
  · intro j
    change 0 ≤ lam x j * ⟪A.V j,v⟫^2
    by_cases hj : ⟪A.V j,v⟫=0
    · simp [hj]
    exact mul_nonneg (hp j hj).le (sq_nonneg _)
  exact mul_pos (hp t ht) (sq_pos_of_ne_zero ht)

theorem summable (hc : IsCompactOperator A.J) (U : H →ₗ[ℝ] H)
    (hu : ∀ v, A.L x (U v)=v) : Summable Z.μ := by
  have h := (A.signed hc Z.regular U hu (fun _ : Fin 1 => 1)).summable
  have hs : Summable (wt x : Roots a → ℝ) := by simpa [Jacobi.eval,wt] using h
  have hi : Function.Injective (fun i : I => Z.enum (.inr (.inr i))) :=
    fun _ _ he => Sum.inr.inj (Sum.inr.inj (Z.enum.injective he))
  exact (hs.comp_injective hi).div_const _

-- Rearrange an absolutely summable family, retaining all three blocks.
theorem signed_blocks (hc : IsCompactOperator A.J) (U : H →ₗ[ℝ] H)
    (hu : ∀ v, A.L x (U v)=v) (c : Fin b → ℝ) (r : Fin (p+1) → ℝ)
    (he : ∀ y, Jacobi.eval c y = ∑ i : Fin (p+1), Q N i y*r i) :
    ⟪A.L x (A.combo U c),A.combo U c⟫ =
      Z.unit*((∑' j, Z.μ j*(∑ i : Fin (p+1), Q N i (Z.point j)*r i)^2) -
       ∑ j : Fin (p+1), Z.negW j*(∑ i : Fin (p+1), Q N i (pole N.X (N.y j))*r i)^2) := by
  let F := fun t : Roots a => wt x t * Jacobi.eval c (s x t)^2
  have h : HasSum (F ∘ Z.enum) ⟪A.L x (A.combo U c),A.combo U c⟫ :=
    Z.enum.hasSum_iff.mpr (A.signed hc Z.regular U hu c)
  have hi : Summable ((F ∘ Z.enum) ∘ Sum.inr) := h.summable.comp_injective Sum.inr_injective
  erw [←h.tsum_eq,Summable.tsum_sum (h.summable.comp_injective Sum.inl_injective) hi,
    Summable.tsum_sum (hi.comp_injective Sum.inl_injective) (hi.comp_injective Sum.inr_injective),
    tsum_fintype,tsum_fintype]
  have hz : ∀ j : Fin (l b), F (Z.enum (.inr (.inl j))) = 0 := by
    intro j
    unfold F
    rw [Z.cancel,he]
    simp [Audit.cancelled N _ j j.isLt]
  simp only [Function.comp_apply,hz,sum_const_zero,zero_add]
  rw [mul_sub,sub_eq_add_neg,add_comm,←tsum_mul_left,mul_sum,←sum_neg_distrib]
  have hp := Z.positive
  congr 1
  swap
  · apply sum_congr rfl
    intro j _
    unfold F negW
    rw [Z.neg,he]
    field_simp
  apply tsum_congr
  intro j
  unfold F μ point
  rw [he]
  field_simp
end Layout
end CMP6
