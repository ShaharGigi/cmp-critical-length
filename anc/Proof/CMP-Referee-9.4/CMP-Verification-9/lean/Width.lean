import Imports
/- Hilbert space proof fragments for the uniform width and the strict sampling gap. -/
open scoped RealInnerProductSpace
open Finset
noncomputable section
namespace Audit76
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

-- A point in the contact span on the unit sphere cannot be in an open edge
-- of the sampled cube. Both one-coordinate perturbations cannot stay in the ball.
theorem no_chord (g h : H) (hg : ‖g‖ = 1) (hh : h ≠ 0)
    (hp : ‖g+h‖ ≤ 1) (hm : ‖g-h‖ ≤ 1) : False := by
  have p : ‖g+h‖^2 ≤ 1 := by nlinarith [norm_nonneg (g+h)]
  have m : ‖g-h‖^2 ≤ 1 := by nlinarith [norm_nonneg (g-h)]
  rw [norm_add_sq_real,hg] at p
  rw [norm_sub_sq_real,hg] at m
  nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hh)]

theorem cube_contact {I : Type} (X : I → H →ₗ[ℝ] ℝ) (V : Submodule ℝ H)
    (a : ℝ) (cube : ∀ f ∈ V, (∀ i, |X i f| ≤ a) → ‖f‖ ≤ 1)
    (cardinal : ∀ i : I, ∃ h ∈ V, X i h = 1 ∧ ∀ j, j ≠ i → X j h = 0)
    (g : H) (hv : g ∈ V) (hg : ‖g‖ = 1) (hb : ∀ i, |X i g| ≤ a) (i : I) :
    |X i g| = a := by
  by_contra h
  have hlt := lt_of_le_of_ne (hb i) h
  obtain ⟨v, hV, hi, hj⟩ := cardinal i
  let d := a - |X i g|
  have hd : 0 < d := sub_pos.mpr hlt
  have hh : d • v ≠ 0 := by
    intro he
    have hu := congrArg (X i) he
    simp [hi,hd.ne'] at hu
  have step (j : I) : |X j g| + |X j (d • v)| ≤ a := by
    by_cases he : j = i
    · subst j
      simp [hi,abs_of_pos hd]
      unfold d
      linarith
    · simpa [hj j he] using hb j
  apply no_chord g (d • v) hg hh
  · apply cube _ (V.add_mem hv (V.smul_mem d hV))
    intro j
    rw [map_add]
    exact (abs_add_le _ _).trans (step j)
  · apply cube _ (V.sub_mem hv (V.smul_mem d hV))
    intro j
    rw [map_sub]
    exact (abs_sub _ _).trans (step j)

-- If g attains the bound for evaluation, then every residual in the same
-- subspace must evaluate as its scalar component along g.
theorem contact_rigidity (g h : H) (E : H →ₗ[ℝ] ℝ) (a : ℝ)
    (hg : ‖g‖ = 1) (hs : |E g| = a) (ha : 0 < a)
    (hlim : ∀ t : ℝ, |E (g+t • h)| ≤ a * ‖g+t • h‖) :
    E h = E g * ⟪g,h⟫ := by
  let b := E g * E h - a^2 * ⟪g,h⟫
  let C := a^2 * ‖h‖^2
  have hc : 0 ≤ C := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have he : E g ^ 2 = a^2 := by rw [← hs, sq_abs]
  have quad (t : ℝ) : 2*t*b ≤ t^2*C := by
    have u := hlim t
    have v := pow_le_pow_left₀ (abs_nonneg _) u 2
    rw [sq_abs,map_add,map_smul,smul_eq_mul,mul_pow,norm_add_sq_real,hg,
        real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at v
    unfold b C
    nlinarith [sq_nonneg (t * E h)]
  have hb : b = 0 := by
    by_contra h0
    have w := quad (b/(1+C))
    have hden : 0 < 1+C := by linarith
    let t := b / (1+C)
    have htb : t*(1+C) = b := div_mul_cancel₀ _ hden.ne'
    have ht : t ≠ 0 := div_ne_zero h0 hden.ne'
    change 2*t*b ≤ t^2*C at w
    have hq := congrArg (fun u : ℝ => 2*t*u) htb
    dsimp at hq
    nlinarith [sq_pos_of_ne_zero ht,mul_nonneg (sq_nonneg t) hc]
  have hn : E g ≠ 0 := abs_pos.mp (hs ▸ ha : 0 < |E g|)
  apply mul_left_cancel₀ hn
  unfold b at hb
  rw [← mul_assoc,← pow_two,he]
  linarith

-- A function in the limiting measurement nullspace that separates two
-- contacts rules out equality, even when several sites coalesce.
theorem separating_witness (g h : H) (E F : H →ₗ[ℝ] ℝ) (a : ℝ)
    (hg : ‖g‖ = 1) (he : |E g| = a) (hf : |F g| = a) (ha : 0 < a)
    (e : ∀ t : ℝ, |E (g+t • h)| ≤ a * ‖g+t • h‖)
    (f : ∀ t : ℝ, |F (g+t • h)| ≤ a * ‖g+t • h‖)
    (sep : E h ≠ 0) (zero : F h = 0) : False := by
  have h1 := contact_rigidity g h E a hg he ha e
  have h2 := contact_rigidity g h F a hg hf ha f
  have hn : F g ≠ 0 := abs_pos.mp (hf ▸ ha : 0 < |F g|)
  have hz := (mul_eq_zero.mp (h2.symm.trans zero)).resolve_left hn
  rw [hz,mul_zero] at h1
  exact sep h1

-- Pythagoras for the rank-n approximant, with the correct normalization.
theorem projection_error (R F : H) (A y : ℝ) (hA : 0 < A) (hF : ‖F‖^2 = A)
    (ho : ⟪R,F⟫ = 0) :
    A * ‖R + (y/A) • F‖^2 = A * ‖R‖^2 + y^2 := by
  rw [norm_add_sq_real, real_inner_smul_right,ho,norm_smul,Real.norm_eq_abs,mul_pow,
    sq_abs,hF]
  field_simp
  ring

theorem slack (u : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    u/2 ≤ 1 - Real.exp (-u) := by
  rw [Real.exp_neg]
  have h := Real.add_one_le_exp u
  have h1 : 0 < u+1 := by linarith
  have v := one_div_le_one_div_of_le h1 h
  rw [one_div,one_div] at v
  have w : (u+1)⁻¹ ≤ 1 - u/2 := by
    rw [inv_le_iff_one_le_mul₀ h1]
    nlinarith
  linarith

theorem uniform_bound (R F : H) (A y n d C : ℝ)
    (hA : 0 < A) (hF : ‖F‖^2 = A) (ho : ⟪R,F⟫ = 0)
    (hn : 0 ≤ n) (hmesh : n*d^2/8 ≤ 1) (hC : 16*C ≤ n)
    (hR : A * ‖R‖^2 ≤ C*d^2) (hy : y^2 ≤ Real.exp (-(n*d^2/8))) :
    ‖R + (y/A) • F‖^2 ≤ 1/A := by
  rw [le_div_iff₀ hA,mul_comm,projection_error R F A y hA hF ho]
  have h := slack (n*d^2/8) (by positivity) hmesh
  nlinarith [mul_le_mul_of_nonneg_right hC (sq_nonneg d)]
end Audit76
