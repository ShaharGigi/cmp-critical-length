import Imports
/- Core finite steps of Theorem 7.5. The analytic inputs to each result are given explicitly. -/
open Finset Set
noncomputable section
namespace Audit75
variable {I J : Type} [Fintype I] [Fintype J]

-- The difference of two Gram matrices is diagonal in the pole basis.
theorem diagonal_balance [DecidableEq J] (B C : J → J → ℝ) (D : J → ℝ)
    (r : J → ℂ) (ho : ∀ j k, j ≠ k → B j k = C j k)
    (hd : ∀ j, B j j = C j j - D j) :
    (∑ j, ∑ k, B j k * (r j * star (r k)).re) =
    (∑ j, ∑ k, C j k * (r j * star (r k)).re) -
    ∑ j, D j * ‖r j‖^2 := by
  rw [← Finset.sum_sub_distrib]
  refine sum_congr rfl (fun j _ => ?_)
  have h : ∀ k, B j k * (r j * star (r k)).re =
      C j k * (r j * star (r k)).re - if j=k then D j * ‖r j‖^2 else 0 := by
    intro k
    by_cases e : j = k
    · subst k
      rw [hd, if_pos rfl, sub_mul]
      simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow]
    · rw [ho j k e, if_neg e, sub_zero]
  simp_rw [h]
  rw [sum_sub_distrib]
  simp

-- Off-diagonal rational identity, with no appeal to a limiting argument.
theorem offdiag (t z w : ℝ) (ht : t ≠ z) (hu : t ≠ w) (hw : z ≠ w) :
    (1/(t-z) - 1/(t-w))/(z-w) = 1/(t-z) * (1/(t-w)) := by
  field_simp [sub_ne_zero.mpr ht,sub_ne_zero.mpr hu,sub_ne_zero.mpr hw]
  ring

-- N = norm(H)^2, T = norm(tH)^2, B = <F,H>, A = norm(F)^2.
theorem centered (x β : I → ℝ) (z A B T N : ℝ)
    (hn : ∀ i, x i ≠ z)
    (ha : A = ∑ i, β i) (hb : B = ∑ i, β i / (x i - z))
    (ht : T = A + 2*z*B + z^2*N) :
    (1-z^2)*((∑ i, β i / (x i-z)^2)-N) =
    (∑ i, β i * (1-(x i)^2) / (x i-z)^2) + T-N := by
  have h : (1-z^2)*(∑ i, β i / (x i-z)^2) =
      (∑ i, β i*(1-(x i)^2)/(x i-z)^2)+A+2*z*B := by
    rw [ha,hb,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl (fun i _ => ?_)
    field_simp [sub_ne_zero.mpr (hn i)]
    ring
  rw [mul_sub,h,ht]
  ring

theorem centered_defect (x β : I → ℝ) (z A B T N : ℝ)
    (hn : ∀ i, x i ≠ z) (hx : ∀ i, (x i)^2 ≤ 1)
    (hz : z^2 < 1) (hp : ∀ i, 0 ≤ β i)
    (ha : A = ∑ i, β i) (hb : B = ∑ i, β i / (x i - z))
    (ht : T = A + 2*z*B + z^2*N)
    (hA : 0 < A) (htri : A ≤ 2*(T+N)) (hm : 11*N < 9*T) :
    A/20 < (∑ i, β i / (x i-z)^2)-N := by
  have h := centered x β z A B T N hn ha hb ht
  have e : 0 ≤ ∑ i, β i * (1-(x i)^2) / (x i-z)^2 :=
    sum_nonneg fun i _ => div_nonneg (mul_nonneg (hp i) (sub_nonneg.mpr (hx i))) (sq_nonneg _)
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1-z^2 by linarith)
  rw [h]
  nlinarith [mul_nonneg (sq_nonneg z) hA.le]

-- A singleton datum repels a zero weight along the continuation.
theorem singleton_weight [DecidableEq I] (β : I → ℝ) (D r : J → ℝ) (E : ℝ) (i : I)
    (he : 0 < E) (hD : ∀ j, 0 ≤ D j)
    (h : E = (∑ k, β k * (if i = k then 1 else 0)) - ∑ j, D j * (r j)^2) :
    0 < β i := by
  simp at h
  have hsum : 0 ≤ ∑ j, D j * (r j)^2 :=
    sum_nonneg fun j _ => mul_nonneg (hD j) (sq_nonneg _)
  linarith

-- The parameter is c' = exp(t), ensuring continuity away from zero bandwidth.
theorem propagate (b : I → ℝ → ℝ) (a c : ℝ) (hac : a ≤ c)
    (hc : ∀ i, Continuous (b i)) (ha : ∀ i, 0 < b i a)
    (hstep : ∀ t ∈ Icc a c, (∀ i, 0 ≤ b i t) → ∀ i, 0 < b i t) :
    ∀ i, 0 < b i c := by
  let U := ⋂ i, {t | 0 < b i t}
  let V := ⋃ i, {t | b i t < 0}
  have hU : IsOpen U := isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (hc i)
  have hV : IsOpen V := isOpen_iUnion fun i => isOpen_lt (hc i) continuous_const
  have hd : Disjoint U V := by
    rw [Set.disjoint_left]
    intro t ht hv
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hv
    exact (not_lt.mpr (le_of_lt (show 0 < b i t from Set.mem_iInter.mp ht i))) (show b i t < 0 from hi)
  have he : Set.Icc a c ⊆ U ∪ V := by
    intro t ht
    by_cases h : ∀ i, 0 ≤ b i t
    · exact Or.inl (Set.mem_iInter.mpr (hstep t ht h))
    · push_neg at h
      obtain ⟨i,hi⟩ := h
      exact Or.inr (Set.mem_iUnion.mpr ⟨i,hi⟩)
  rcases isPreconnected_Icc.subset_or_subset hU hV hd he with h|h
  · exact Set.mem_iInter.mp (h (Set.right_mem_Icc.mpr hac))
  · exact False.elim (Set.disjoint_left.mp hd (Set.mem_iInter.mpr ha) (h (Set.left_mem_Icc.mpr hac)))

theorem phase_budget (β : I → ℝ) (D : J → ℝ) (y : I → ℂ) (r : J → ℂ) (E : ℝ)
    (hb : ∀ i, 0 < β i) (hD : ∀ j, 0 < D j) (hy : ∀ i, ‖y i‖ ≤ 1)
    (h : E = (∑ i, β i * ‖y i‖^2) - ∑ j, D j * ‖r j‖^2) :
    E ≤ ∑ i, β i ∧ (E = ∑ i, β i → (∀ j, r j = 0) ∧ ∀ i, ‖y i‖ = 1) := by
  have hy' (i : I) : 0 ≤ β i * (1-‖y i‖^2) :=
    mul_nonneg (hb i).le (by nlinarith [hy i, norm_nonneg (y i)])
  have hr' (j : J) : 0 ≤ D j * ‖r j‖^2 := mul_nonneg (hD j).le (sq_nonneg _)
  have h1 := Finset.sum_nonneg (s := univ) (fun i _ => hy' i)
  have h2 := Finset.sum_nonneg (s := univ) (fun j _ => hr' j)
  have h3 : ∑ i, β i * (1-‖y i‖^2) = (∑ i, β i) - ∑ i, β i * ‖y i‖^2 := by
    simp [mul_sub,Finset.sum_sub_distrib]
  constructor
  · linarith
  intro he
  constructor
  · intro j
    have hj := (sum_eq_zero_iff_of_nonneg (s := univ) (fun j _ => hr' j)).mp
      (by linarith) j (mem_univ j)
    simpa [(hD j).ne'] using hj
  · intro i
    have hi := (sum_eq_zero_iff_of_nonneg (s := univ) (fun i _ => hy' i)).mp
      (by linarith) i (mem_univ i)
    have hz := (mul_eq_zero.mp hi).resolve_left (hb i).ne'
    nlinarith [norm_nonneg (y i)]
end Audit75
