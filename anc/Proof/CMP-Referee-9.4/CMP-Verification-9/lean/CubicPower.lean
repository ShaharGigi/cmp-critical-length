import CubicSquare
import RootBlocks
open Real CMP6
open scoped RealInnerProductSpace
noncomputable section
namespace CMP7
set_option maxHeartbeats 900000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {a : ℕ} (A : Jacobi a H) (hc : IsCompactOperator A.J)

theorem unique_negative (t : Roots a) (ht : t ≠ posRoot a 0) :
    0 < lam (xi (a+1)) t := by
  have hx : 0 < xi (a+1) := root_pos _ _
  rw [lam,sub_pos]
  rcases lt_or_gt_of_ne t.property.1 with h|h
  · exact (div_neg_of_pos_of_neg hx h).trans zero_lt_one
  obtain ⟨i,hi⟩ := covers a t h t.property.2
  have h1 : 1 ≤ i := by
    by_contra! he
    rw [show i=0 by omega] at hi
    exact ht (Subtype.ext hi.symm)
  rw [div_lt_one h,←hi]
  exact (bracket a).2.trans_le ((root_mono _).monotone h1)

include hc in
theorem cubic_rest (v : H) (hv : ⟪A.V (posRoot a 0),v⟫=0) (hne : v ≠ 0) :
    0 < ⟪A.L (xi (a+1)) v,v⟫ := by
  have hp (t : Roots a) (ht : ⟪A.V t,v⟫ ≠ 0) : 0 < lam (xi (a+1)) t :=
    unique_negative _ fun he => ht (he.symm ▸ hv)
  obtain ⟨t,ht⟩ : ∃ t, ⟪A.V t,v⟫ ≠ 0 := by
    by_contra! hz
    have h := (A.parseval hc v v).tsum_eq
    simp only [hz,mul_zero,tsum_zero] at h
    exact hne (inner_self_eq_zero.mp h.symm)
  have h := A.spectral_power hc (xi (a+1)) 1 v
  simp only [pow_one] at h
  refine hasSum_lt (i:=t) ?_ ?_ hasSum_zero h
  · intro j
    change 0 ≤ lam (xi (a+1)) j * ⟪A.V j,v⟫^2
    by_cases hj : ⟪A.V j,v⟫=0
    · simp [hj]
    exact mul_nonneg (hp j hj).le (sq_nonneg _)
  exact mul_pos (hp t ht) (sq_pos_of_ne_zero ht)

include hc in
theorem cubic_at (ha : 1 ≤ a) (f : H) (hne : f ≠ 0) (hf : ⟪A.e 0,f⟫=0) :
    0 < ⟪(A.L (xi (a+1))^3) f,f⟫ := by
  let x := xi (a+1)
  have hx : 0 < x := root_pos _ _
  have hz : sph x (a+1)=0 := root_zero _ _
  have hi := A.invertible hc x (regular_cubic a)
  obtain ⟨p,hp⟩ := hi.2 (wave A.e a x)
  have hn : ⟪A.L x p,p⟫ < 0 := by
    rw [cubic_value A hx hz hp,flux_at hz]
    have hu : U a x ≠ 0 := mul_ne_zero hx.ne' (no_adj hx hz)
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by exact_mod_cast (show 0 < a from ha)))
      (sq_pos_of_ne_zero hu)
  let proj : H →ₗ[ℝ] ℝ := (innerSL ℝ (A.V (posRoot a 0))).toLinearMap
  let col : ℝ →ₗ[ℝ] H := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight p
  have hpos : 0 < ⟪A.L x (A.L x f),A.L x f⟫ := by
    apply SplitTest.positive_complement (A.L x) proj col (A.symmetric x)
      (cubic_rest A hc) _ _ (fun he => hne (hi.1 (he.trans (map_zero _).symm)))
    · intro z
      change ⟪A.L x (z • p),A.L x f⟫=0
      rw [map_smul,real_inner_smul_left,hp,←A.symmetric,A.forced,real_inner_smul_left,hf,mul_zero,mul_zero]
    intro z hz'
    change ⟪A.L x (z • p),z • p⟫<0
    rw [map_smul,real_inner_smul_left,real_inner_smul_right,←mul_assoc,←sq]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hz') hn
  rw [pow_succ',pow_two,Module.End.mul_apply,Module.End.mul_apply,A.symmetric]
  exact hpos

include hc in
theorem cubic_power (ha : 1 ≤ a) {u : ℝ} (hu : 0 < u) (hl : u ≤ xi (a+1))
    (f : H) (hne : f ≠ 0) (hf : ⟪A.e 0,f⟫=0) : 0 < ⟪(A.L u^3) f,f⟫ :=
  A.transfer hc hu hl 3 ⟨1,rfl⟩ f (cubic_at A hc ha f hne hf)
end CMP7
