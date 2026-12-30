import Width
/- A compact family of sampling configurations cannot approach the contact radius.
   The compact design space includes collisions. No continuity of err is assumed. -/
open Filter Topology Set
noncomputable section
namespace Audit76
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem survivor {I J : Type} [Fintype I] [Fintype J]
    (x : I → ℝ) (y : J → ℝ) (hx : Function.Injective x)
    (hn : Fintype.card J < Fintype.card I) :
    ∃ i, (∏ j, (x i - y j)) ≠ 0 := by
  by_contra! h
  have h' : ∀ i, ∃ j, x i = y j := by
    intro i
    by_contra! h0
    exact (Finset.prod_ne_zero_iff.mpr (fun j _ => sub_ne_zero.mpr (h0 j))) (h i)
  choose f hf using h'
  have hi : Function.Injective f := by
    intro i j hq
    exact hx ((hf i).trans ((congrArg y hq).trans (hf j).symm))
  exact (not_lt.mpr (Fintype.card_le_of_injective f hi)) hn

theorem strict_gap {I D : Type} [TopologicalSpace D] [FirstCountableTopology D]
    [CompactSpace D] (X : I → H →L[ℝ] ℝ) (V : Submodule ℝ H)
    (a : ℝ) (ha : 0 < a)
    (sphere : IsCompact {g : H | g ∈ V ∧ ‖g‖ = 1})
    (cube : ∀ f ∈ V, (∀ i, |X i f| ≤ a) → ‖f‖ ≤ 1)
    (cardinal : ∀ i : I, ∃ h ∈ V, X i h = 1 ∧ ∀ j, j ≠ i → X j h = 0)
    (W : I → D → H) (hc : ∀ i, Continuous (W i))
    (sep : ∀ d, ∃ i j, X i (W i d) ≠ 0 ∧ X j (W i d) = 0)
    (err : D → ℝ)
    (null : ∀ d, ∃ g ∈ V, ‖g‖ = 1 ∧ ∀ i j (t : ℝ),
      |X j (g + t • W i d)| ≤ err d * ‖g + t • W i d‖) :
    ∃ b, a < b ∧ ∀ d, b ≤ err d := by
  by_contra! bad
  obtain ⟨u,_,hu,htu⟩ := exists_seq_strictAnti_tendsto a
  choose d hd using fun n => bad (u n) (hu n)
  choose g hv hn he using fun n => null (d n)
  let v : ℕ → D × H := fun n => (d n,g n)
  obtain ⟨p,hp,k,hk,hvlim⟩ :=
    (isCompact_univ.prod sphere).tendsto_subseq
      (x := v) (fun n => ⟨mem_univ _, hv n, hn n⟩)
  have dl : Tendsto (d ∘ k) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hvlim
  have gl : Tendsto (g ∘ k) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hvlim
  have pl : ∀ i j (t : ℝ), |X j (p.2 + t • W i p.1)| ≤ a * ‖p.2 + t • W i p.1‖ := by
    intro i j t
    have hL := gl.add (((hc i).tendsto _ |>.comp dl).const_smul t)
    apply le_of_tendsto_of_tendsto' (((X j).continuous.tendsto _ |>.comp hL).abs)
      ((htu.comp hk.tendsto_atTop).mul hL.norm)
    intro n
    exact (he (k n) i j t).trans
      (mul_le_mul_of_nonneg_right (hd (k n)).le (norm_nonneg _))
  obtain ⟨i,j,h1,h2⟩ := sep p.1
  have pg : ‖p.2‖ = 1 := hp.2.2
  have hbound (l : I) : |X l p.2| ≤ a := by simpa [pg] using pl i l 0
  have hit := cube_contact (fun l => (X l).toLinearMap) V a cube cardinal p.2 hp.2.1 pg hbound
  exact separating_witness p.2 (W i p.1) (X i).toLinearMap (X j).toLinearMap a
    pg (hit i) (hit j) ha (pl i i) (pl i j) h1 h2
end Audit76
