import SeriesLoss
import Location
open CMP6 CMP7 CMP8 Real Finset
open scoped RealInnerProductSpace
noncomputable section
namespace CMP9
set_option maxHeartbeats 1800000
variable {a b p i j X Y : ℕ} {x : ℝ}

def proj (p : ℕ) (A : Jacobi a SeqSpace) : SeqSpace →ₗ[ℝ] (Fin (p+1) → ℝ) :=
  LinearMap.pi fun i => (innerSL ℝ (A.V (posRoot a i))).toLinearMap

theorem enum_eq (a b p : ℕ) (k : ℕ ⊕ ℕ) :
    (blocks a b p) (.inr (.inr k))=tailRoot a b p k := by cases k <;> rfl

namespace Frame
variable (F : Frame a b p X Y x)
include F

theorem rest (A : Jacobi a SeqSpace) (hc : IsCompactOperator A.J)
    (v : SeqSpace) (hv : proj p A v = 0) (hne : v ≠ 0) :
    0 < ⟪A.L (x/10000) v,v⟫ := by
  have hp (t : Roots a) (ht : ⟪A.V t,v⟫ ≠ 0) : 0 < lam (x/10000) t := by
    suffices hh : 0 < s (x/10000) t by exact inv_pos.mp hh
    obtain ⟨i,rfl⟩ := (blocks a b p).surjective t
    rcases i with j|j
    · exact (ht (congrFun hv j)).elim
    rcases j with j|j
    · change 0 < s (x/10000) (posRoot a (p+1+j))
      rw [F.s_pos]
      exact F.above _
    rw [enum_eq]
    change 0 < point a b p x j
    linarith [(F.support j).1]
  obtain ⟨t,ht⟩ : ∃ t, ⟪A.V t,v⟫ ≠ 0 := by
    by_contra! hz
    have h := (A.parseval hc v v).tsum_eq
    simp only [hz,mul_zero,tsum_zero] at h
    exact hne (inner_self_eq_zero.mp h.symm)
  have h := A.spectral_power hc (x/10000) 1 v
  simp only [pow_one] at h
  refine hasSum_lt (i:=t) ?_ ?_ hasSum_zero h
  · intro j
    change 0 ≤ lam (x/10000) j * ⟪A.V j,v⟫^2
    by_cases hj : ⟪A.V j,v⟫=0
    · simp [hj]
    exact mul_nonneg (hp j hj).le (sq_nonneg _)
  exact mul_pos (hp t ht) (sq_pos_of_ne_zero ht)

theorem signed_bound (A : Jacobi a SeqSpace) (hc : IsCompactOperator A.J)
    (U : SeqSpace →ₗ[ℝ] SeqSpace) (hu : ∀ v, A.L (x/10000) (U v)=v)
    (c : Fin b → ℝ) (z : Fin (p+1) → ℝ)
    (he : ∀ y, Jacobi.eval c y = ∑ i : Fin (p+1), Q a b p X x i y*z i) :
    ⟪A.L (x/10000) (A.combo U c),A.combo U c⟫ ≤
      weight a X*((∑' j, μ a b p X x j*(∑ i : Fin (p+1), Q a b p X x i (point a b p x j)*z i)^2) -
       ∑ j : Fin (p+1), (z j)^2) := by
  let V := blocks a b p
  let f := fun t : Roots a => wt (x/10000) t * Jacobi.eval c (s (x/10000) t)^2
  have h : HasSum (f ∘ V) ⟪A.L (x/10000) (A.combo U c),A.combo U c⟫ :=
    V.hasSum_iff.mpr (A.signed hc F.regular U hu c)
  have ht : Summable ((f ∘ V) ∘ Sum.inr) := h.summable.comp_injective Sum.inr_injective
  erw [←h.tsum_eq,Summable.tsum_sum (h.summable.comp_injective Sum.inl_injective) ht,
    Summable.tsum_sum (ht.comp_injective Sum.inl_injective) (ht.comp_injective Sum.inr_injective),
    tsum_fintype,tsum_fintype]
  have hz : ∀ j : Fin (Audit.l b), f (V (.inr (.inl j))) = 0 := by
    intro j
    change f (posRoot a (p+1+j))=0
    unfold f
    rw [F.s_pos,he]
    simp [canceled j.isLt]
  simp only [Function.comp_apply,hz,sum_const_zero,zero_add]
  rw [mul_sub,sub_eq_add_neg,add_comm,←tsum_mul_left,mul_sum,←sum_neg_distrib]
  apply add_le_add
  swap
  · apply sum_le_sum
    intro j _
    change f (posRoot a j) ≤ _
    unfold f
    rw [F.s_neg (by omega),he,F.interpolation,←neg_mul]
    exact mul_le_mul_of_nonneg_right (F.neg_weight (by omega)) (sq_nonneg _)
  apply le_of_eq
  apply tsum_congr
  intro j
  unfold V f μ point
  rw [enum_eq,he]
  have hp := F.weight_pos
  field_simp

theorem tail (hcheck : block a b X Y p=true) : TailPositive a b (x/10000) := by
  intro A hc f hne hf
  have h := A.invertible hc (x/10000) F.regular
  let U := (LinearEquiv.ofBijective (A.L (x/10000)) h).symm.toLinearMap
  have hu (v : SeqSpace) : A.L (x/10000) (U v) = v :=
    (LinearEquiv.ofBijective (A.L (x/10000)) h).apply_symm_apply v
  choose c he using (fun i : Fin (p+1) =>
    Poly.coefficients (show 0 < b by have := F.big;omega) (F.polynomial i))
  have hn (j) : 0 ≤ μ a b p X x j := by
    cases j with
    | inl j => exact (F.forward_est j).1
    | inr j => exact (F.backward_est j).1
  refine CMP.positive_tail (A.L (x/10000)) U (proj p A) (lift A U c) (A.symmetric _)
    hu h.1 (F.rest A hc) (A.e 0) f hne b (tail_jets A f hf _) (fun z => ⟨mix c z,rfl⟩)
    (μ a b p X x) hn F.sum_est.1
    (fun j i => Q a b p X x i (point a b p x j)) (fun i => (column a b X Y p i).val)
    (fun j i => F.column_bound (by omega) (F.support j)) (F.leakage hcheck)
    (weight a X) F.weight_pos ?_
  intro z
  apply F.signed_bound A hc U hu (mix c z) z
  intro y
  rw [mix_eval]
  exact sum_congr rfl (fun i _ => by rw [he])
end Frame
end CMP9
