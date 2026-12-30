import Quant
open scoped RealInnerProductSpace
open Module
noncomputable section
namespace Next76
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {I J : Type} [Fintype J]

-- No sample-space hypothesis. Y is any n-dimensional linear information.
theorem information_kernel (V : Submodule ℝ H) [FiniteDimensional ℝ V]
    (X : I → H →ₗ[ℝ] ℝ) (Y : H →ₗ[ℝ] (J → ℝ))
    (rank : finrank ℝ V = Fintype.card J + 1)
    (a : ℝ) (ha : 0 < a)
    (cube : ∀ f ∈ V, (∀ i, |X i f| ≤ a) → ‖f‖ ≤ 1)
    (card : ∀ i, ∃ v ∈ V, X i v = 1 ∧ ∀ j, j ≠ i → X j v = 0)
    (uniq : ∀ f ∈ V, (∀ i, X i f = 0) → f = 0)
    (err : ∀ j, ∀ f, Y f = 0 → |X j f| ≤ a * ‖f‖) :
    ∃ g ∈ V, ‖g‖ = 1 ∧ (∀ i, |X i g| = a) ∧
      Function.Surjective Y ∧
      ∀ h, Y h = 0 ↔ ∀ i, X i h = X i g * ⟪g,h⟫ := by
  obtain ⟨g,gv,gn,gy,hit,hf⟩ := optimal_normal V X Y (by omega) a ha cube card err
  let B := Y.comp V.subtype
  let u : V := ⟨g,gv⟩
  have ne : u ≠ 0 := by
    intro h
    have he : g = 0 := congrArg (fun w : V => (w : H)) h
    simp [he] at gn
  have dir (v : H) (hv : v ∈ V)
      (he : ∀ i, X i v = X i g * ⟪g,v⟫) : ⟪g,v⟫ • g = v := by
    apply sub_eq_zero.mp
    apply uniq _ (V.sub_mem (V.smul_mem _ gv) hv)
    intro i
    rw [map_sub,map_smul,smul_eq_mul,he i]
    ring
  have sub : LinearMap.ker B ≤ Submodule.span ℝ ({u} : Set V) := by
    intro v hv
    exact Submodule.mem_span_singleton.mpr
      ⟨⟪g,(v:H)⟫,Subtype.ext (dir v v.property (hf v hv))⟩
  have hd := Submodule.finrank_mono sub
  rw [finrank_span_singleton ne] at hd
  have surj : Function.Surjective B := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    have h := B.finrank_range_add_finrank_ker
    have hh := Submodule.finrank_le (LinearMap.range B)
    rw [finrank_pi] at hh ⊢
    omega
  refine ⟨g,gv,gn,hit,?_,?_⟩
  · intro y
    obtain ⟨v,hv⟩ := surj y
    exact ⟨v,hv⟩
  · intro h
    refine ⟨hf h,?_⟩
    intro hc
    obtain ⟨v,hv⟩ := surj (Y h)
    change Y (v:H) = Y h at hv
    have hw := hf (h-v) (by rw [map_sub,hv,sub_self])
    have hv' : ∀ i, X i v = X i g * ⟪g,(v:H)⟫ := by
      intro i
      have he := hw i
      rw [map_sub,inner_sub_right,hc i] at he
      linarith
    rw [←hv,←dir v v.property hv',map_smul,gy,smul_zero]

-- Necessary algebra at the three orthogonal contacts, c = pi.
theorem boundary_three (x r k₀ k₁ k₂ : ℝ) (hx : x^2 ≠ 1)
    (h₀ : k₀ = -r*x/(1+x)) (h₁ : k₁ = r) (h₂ : k₂ = r*x/(1-x)) :
    (3*(k₀^2+k₁^2+k₂^2)-(k₀-k₁+k₂)^2)*(1-x^2)^2 =
      2*r^2*(1+3*x^2) := by
  have a : 1+x ≠ 0 := by intro he;apply hx; nlinarith [congrArg (fun z : ℝ => z^2) he]
  have b : 1-x ≠ 0 := by intro he;apply hx; nlinarith [congrArg (fun z : ℝ => z^2) he]
  rw [h₀,h₁,h₂]
  field_simp
  ring
end Next76
