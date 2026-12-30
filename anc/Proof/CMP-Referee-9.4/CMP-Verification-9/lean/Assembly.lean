import Cardinal
import Mass
open scoped RealInnerProductSpace
open Finset CMP
noncomputable section
namespace Audit
set_option maxHeartbeats 1600000
variable {b p : ℕ}

theorem fits (N : Nodes b p) : p+l b+degree b p = b-1 := by
  have := plen N
  have := (all_loss b N.big).1
  unfold degree
  omega

theorem cancelled (N : Nodes b p) (i j : ℕ) (hj : j < l b) :
    Q N i (z N j) = 0 := by
  have ha : plus N i (z N j) = 0 := by
    apply prod_eq_zero (mem_range.mpr hj)
    simp
  rw [Q,ha,mul_zero,zero_mul]

theorem different (N : Nodes b p) (i j : ℕ) (hi : i ≤ p) (hj : j ≤ p) (hne : i ≠ j) :
    Q N i (pole N.X (N.y j)) = 0 := by
  have hv : ∃ r < p, omitAt i r = j := by
    by_cases h1 : j < i
    · exact ⟨j,by omega,if_pos h1⟩
    exact ⟨j-1,by omega,by unfold omitAt;split <;> omega⟩
  obtain ⟨r,hr,he⟩ := hv
  have ha : minus N i (pole N.X (N.y j)) = 0 := by
    apply prod_eq_zero (mem_range.mpr hr)
    simp [he]
  rw [Q,ha,zero_mul,zero_mul]

theorem same (N : Nodes b p) (i : ℕ) (hi : i ≤ p) : Q N i (pole N.X (N.y i)) = 1 := by
  have hx := N.x0
  have hy := N.yp i hi
  have h1 : pole N.X (N.y i) < 0 := by
    rw [pole,sub_neg,one_lt_div hy]
    linarith [N.top i hi,mul_le_mul_of_nonneg_right (sigbounds b).2 hx.le]
  have ha : minus N i (pole N.X (N.y i)) = 1 := by
    apply prod_eq_one
    intro r hr
    have hr' := mem_range.mp hr
    have hh : omitAt i r ≤ p ∧ i ≠ omitAt i r := by unfold omitAt;split <;> omega
    apply div_self
    have ht := N.yp (omitAt i r) hh.1
    intro he
    have he' : N.X/N.y i=N.X/N.y (omitAt i r) := by unfold pole at he;linarith
    have he'' := mul_left_cancel₀ hx.ne' ((div_eq_div_iff hy.ne' ht.ne').mp he')
    rcases lt_or_gt_of_ne hh.2 with hj|hj
    · linarith [N.spacing i _ hj hh.1,show (i:ℝ) < omitAt i r by exact_mod_cast hj]
    linarith [N.spacing _ i hj hi,show (omitAt i r:ℝ) < i by exact_mod_cast hj]
  have hb : plus N i (pole N.X (N.y i)) = 1 := by
    apply prod_eq_one
    intro j hj
    have ht := N.tp j (mem_range.mp hj)
    apply div_self
    unfold z
    linarith [show 0 < N.X/N.t j by positivity]
  have hg := Gp N.big
  have hw : 1 ≤ χ N.X (G b) (pole N.X (N.y i)) := by
    unfold χ
    apply le_add_of_nonneg_right
    exact div_nonneg (by linarith) (by positivity)
  have hc := (growth _ _ hw le_rfl (degree b p)).1
  rw [Q,ha,hb,div_self (by linarith),one_mul,one_mul]

theorem cardinal (N : Nodes b p) (c : Fin (p+1) → ℝ) (j : Fin (p+1)) :
    (∑ i : Fin (p+1), Q N i (pole N.X (N.y j))*c i) = c j := by
  rw [sum_eq_single j]
  · rw [same N _ (by omega),one_mul]
  · intro i _ hij
    rw [different N _ _ (by omega) (by omega) (by omega),zero_mul]
  simp

variable {J H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

-- A signed spectral model, with no scalar budget, interpolation inequality
-- or numerical cutoff supplied as a hypothesis.
theorem assembled (N : Nodes b p) (L U : H →ₗ[ℝ] H)
    (P : H →ₗ[ℝ] (Fin (p+1) → ℝ)) (W : (Fin (p+1) → ℝ) →ₗ[ℝ] H)
    (sym : ∀ u v, ⟪L u,v⟫ = ⟪u,L v⟫)
    (inv : ∀ u, L (U u)=u) (inj : Function.Injective L)
    (pos : ∀ v, P v = 0 → v ≠ 0 → 0 < ⟪L v,v⟫)
    (e f : H) (hf : f ≠ 0)
    (tail : ∀ j < b, ⟪(L^j) e,f⟫=0)
    (spanW : ∀ c, ∃ a : Fin b → ℝ, W c = ∑ i, a i • ((U^(i.val+2)) e))
    (s mu : J → ℝ) (hs : ∀ j, survives N (s j))
    (hmu : ∀ j, 0 ≤ mu j) (sum : Summable mu)
    (fwd : ℕ → ℝ) (hfwd : ∀ j, 0 ≤ fwd j)
    (cap : ∀ j, fwd j ≤ a₃ b/((l b:ℝ)+j)^3+a₂ b/((l b:ℝ)+j)^2)
    (splitMass : (∑' j, mu j) ≤ (∑' j, fwd j)+mirror b)
    (weight : ℝ) (hw : 0 < weight)
    (negW : Fin (p+1) → ℝ) (hw' : ∀ j, 1 ≤ negW j)
    (repr : ∀ c, ⟪L (W c),W c⟫ =
      weight*((∑' j, mu j*(∑ i : Fin (p+1), Q N i (s j)*c i)^2) -
       ∑ j : Fin (p+1), negW j*(∑ i : Fin (p+1), Q N i (pole N.X (N.y j))*c i)^2)) :
    0 < ⟪(L^(2*b+1)) f,f⟫ := by
  have ht := T_pos b
  have env : (∑ i : Fin (p+1), M b p i)*T b ≤ A b*B b*F (d b) (n b) := by
    rw [Fin.sum_univ_eq_sum_range]
    exact envelope N
  have hm (i : Fin (p+1)) : 0 ≤ M b p i := by
    have he := (N.yp i (by omega)).le.trans (yn N i (by omega))
    have ha := A_pos b
    have hc := B_pos b
    unfold M term;positivity
  have hu := splitMass.trans (mass b N.big fwd hfwd cap (mirror b) le_rfl).2
  apply from_budget L U P W sym inv inj pos e f hf b tail spanW mu hmu sum
    (fun j i => Q N i (s j)) (fun i => M b p i)
    (fun j i => Q_bound N _ (by omega) _ (hs j)) hm _ _ _ _ _ ht hu env
    (all_budget b N.big) weight hw
  intro c
  rw [repr]
  apply mul_le_mul_of_nonneg_left _ hw.le
  apply sub_le_sub le_rfl
  apply sum_le_sum
  intro j _
  rw [cardinal]
  exact le_mul_of_one_le_left (sq_nonneg _) (hw' j)
end Audit
