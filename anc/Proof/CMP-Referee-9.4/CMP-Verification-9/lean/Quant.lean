import Gap
/- A quantitative form of the gap, with the rank argument included. -/
open scoped RealInnerProductSpace
noncomputable section
namespace Next76
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {I J : Type}

theorem rank_null (V : Submodule ℝ H) [FiniteDimensional ℝ V] [Fintype J]
    (Y : H →ₗ[ℝ] (J → ℝ)) (rank : Fintype.card J < Module.finrank ℝ V) :
    ∃ g ∈ V, ‖g‖ = 1 ∧ Y g = 0 := by
  have h : LinearMap.ker (Y.comp V.subtype) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by rw [Module.finrank_pi]; exact rank)
  obtain ⟨f,hf,h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have hn : (f : H) ≠ 0 := fun he => h0 (Subtype.ext he)
  have hz : Y f = 0 := hf
  refine ⟨‖(f:H)‖⁻¹ • (f:H), V.smul_mem _ f.property, ?_, ?_⟩
  · rw [norm_smul,Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)
  · rw [map_smul,hz,smul_zero]

-- Take the better endpoint of the chord through g parallel to the i-th cardinal.
theorem contact_cost (V : Submodule ℝ H) (X : I → H →ₗ[ℝ] ℝ)
    (a e : ℝ) (ha : 0 < a) (he : 0 < e)
    (cube : ∀ f ∈ V, (∀ i, |X i f| ≤ a) → ‖f‖ ≤ 1)
    (card : ∀ i, ∃ v ∈ V, X i v = 1 ∧ 1 ≤ ‖v‖ ∧ ∀ j, j ≠ i → X j v = 0)
    (g : H) (gv : g ∈ V) (gn : ‖g‖ = 1) (b : ∀ i, |X i g| ≤ e) (i : I) :
    1 + (e^2 - (X i g)^2) ≤ (e/a)^2 := by
  obtain ⟨v,hv,hi,hn,hj⟩ := card i
  have chord (t : ℝ) (ht : |X i g + t| ≤ e) :
      1 + 2*t*⟪g,v⟫ + t^2 ≤ (e/a)^2 := by
    have h : ‖(a/e) • (g+t • v)‖ ≤ 1 := by
      apply cube _ (V.smul_mem _ (V.add_mem gv (V.smul_mem _ hv)))
      intro j
      rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos (div_pos ha he)]
      have hj' : |X j (g + t • v)| ≤ e := by
        rw [map_add,map_smul,smul_eq_mul]
        by_cases heq : j = i
        · subst j; simpa [hi] using ht
        · simpa [hj j heq] using b j
      exact (mul_le_mul_of_nonneg_left hj' (by positivity : 0 ≤ a/e)).trans_eq
        (div_mul_cancel₀ a he.ne')
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos ha he),div_mul_eq_mul_div,
      div_le_iff₀ he,one_mul,mul_comm] at h
    have h2 := pow_le_pow_left₀ (norm_nonneg _) ((le_div_iff₀ ha).mpr h) 2
    rw [norm_add_sq_real,gn,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
        mul_pow,sq_abs] at h2
    nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ ‖v‖^2 by nlinarith) (sq_nonneg t)]
  rcases abs_le.mp (b i) with ⟨hl,hr⟩
  rcases le_total (X i g) ⟪g,v⟫ with h|h
  · have u := chord (e-X i g) (by rw [add_sub_cancel,abs_of_pos he])
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr h)]
  · have u := chord (-e-X i g) (by rw [add_sub_cancel,abs_neg,abs_of_pos he])
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h)]

theorem two_bessel (X : H →ₗ[ℝ] ℝ) (N : Submodule ℝ H) (e : ℝ)
    (g u : H) (gn : ‖g‖ = 1) (un : ‖u‖ ≤ 1) (gu : ⟪g,u⟫ = 0)
    (gv : g ∈ N) (uv : u ∈ N)
    (err : ∀ f ∈ N, |X f| ≤ e * ‖f‖) :
    (X g)^2 + (X u)^2 ≤ e^2 := by
  let f := (X g) • g + (X u) • u
  have h : X f = (X g)^2 + (X u)^2 := by simp [f,pow_two]
  have hn : ‖f‖^2 ≤ X f := by
    rw [h]; unfold f
    rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,gu,
        norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,
        sq_abs,sq_abs,gn]
    nlinarith [mul_le_mul_of_nonneg_left (show ‖u‖^2 ≤ 1 by nlinarith [norm_nonneg u])
      (sq_nonneg (X u))]
  have u1 := pow_le_pow_left₀ (abs_nonneg _) (err f
    (N.add_mem (N.smul_mem _ gv) (N.smul_mem _ uv))) 2
  rw [sq_abs,mul_pow] at u1
  rw [← h]
  nlinarith [mul_le_mul_of_nonneg_left hn (sq_nonneg e),sq_nonneg e]

theorem witness_bound (N : Submodule ℝ H) (X : I → H →ₗ[ℝ] ℝ)
    (e D : ℝ) (g h : H) (gn : ‖g‖ = 1) (hn : ‖h‖ = 1)
    (gv : g ∈ N) (hv : h ∈ N)
    (err : ∀ j, ∀ f ∈ N, |X j f| ≤ e * ‖f‖)
    (cost : ∀ j, e^2 - (X j g)^2 ≤ D)
    (i j : I) (hz : X j h = 0) : (X i h)^2 ≤ 4*D := by
  let z := ⟪g,h⟫
  let u := h - z • g
  have uv : u ∈ N := N.sub_mem hv (N.smul_mem z gv)
  have un : ‖u‖^2 = 1 - z^2 := by
    unfold u
    rw [norm_sub_sq_real,hn,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
      mul_pow,sq_abs,gn,real_inner_comm g h]; unfold z; ring
  have gu : ⟪g,u⟫ = 0 := by simp [u,inner_sub_right,real_inner_smul_right,
                                      real_inner_self_eq_norm_sq,gn,z]
  have bu := two_bessel (X i) N e g u gn (by nlinarith [sq_nonneg z]) gu gv uv (err i)
  have hm := pow_le_pow_left₀ (abs_nonneg _) (err j (g-z • h)
    (N.sub_mem gv (N.smul_mem z hv))) 2
  rw [sq_abs,map_sub,map_smul,hz,smul_zero,sub_zero,mul_pow,norm_sub_sq_real,
    gn,real_inner_smul_right,norm_smul,hn,Real.norm_eq_abs,mul_pow,sq_abs] at hm
  change (X j g)^2 ≤ e^2 * (1^2 - 2 * (z * z) + z^2 * 1^2) at hm
  have h1 : (z*X i g)^2 ≤ D := by
    rw [mul_pow]
    have he : (X i g)^2 ≤ e^2 := by nlinarith [sq_nonneg (X i u)]
    nlinarith [cost j, mul_le_mul_of_nonneg_left he (sq_nonneg z)]
  have h2 : (X i u)^2 ≤ D := by linarith [cost i]
  have hd : X i h = X i u + z * X i g := by simp [u]
  rw [hd]
  nlinarith [sq_nonneg (X i u - z * X i g)]

theorem sample_gap [Fintype J] (V : Submodule ℝ H) [FiniteDimensional ℝ V]
    (X : I → H →ₗ[ℝ] ℝ) (Y : H →ₗ[ℝ] (J → ℝ))
    (rank : Fintype.card J < Module.finrank ℝ V)
    (a e : ℝ) (ha : 0 < a)
    (cube : ∀ f ∈ V, (∀ i, |X i f| ≤ a) → ‖f‖ ≤ 1)
    (card : ∀ i, ∃ v ∈ V, X i v = 1 ∧ 1 ≤ ‖v‖ ∧ ∀ j, j ≠ i → X j v = 0)
    (err : ∀ j, ∀ f, Y f = 0 → |X j f| ≤ e * ‖f‖)
    (h : H) (hn : ‖h‖ = 1) (hy : Y h = 0) (i j : I)
    (hpos : 0 < |X i h|) (hz : X j h = 0) :
    1 + (X i h)^2 / 4 ≤ (e/a)^2 := by
  obtain ⟨g,gv,gn,gy⟩ := rank_null V Y rank
  have he : 0 < e := by simpa [hn] using hpos.trans_le (err i h hy)
  have b (k : I) : |X k g| ≤ e := by simpa [gn] using err k g gy
  have cost (k : I) : e^2 - (X k g)^2 ≤ (e/a)^2-1 := by
    linarith [contact_cost V X a e ha he cube card g gv gn b k]
  have w := witness_bound (LinearMap.ker Y) X e ((e/a)^2-1) g h gn hn
    gy hy (fun k f hf => err k f hf) cost i j hz
  linarith

-- The rank n lower bound for arbitrary information and uniqueness at equality.
theorem optimal_normal [Fintype J] (V : Submodule ℝ H) [FiniteDimensional ℝ V]
    (X : I → H →ₗ[ℝ] ℝ) (Y : H →ₗ[ℝ] (J → ℝ))
    (rank : Fintype.card J < Module.finrank ℝ V)
    (a : ℝ) (ha : 0 < a)
    (cube : ∀ f ∈ V, (∀ i, |X i f| ≤ a) → ‖f‖ ≤ 1)
    (card : ∀ i, ∃ v ∈ V, X i v = 1 ∧ ∀ j, j ≠ i → X j v = 0)
    (err : ∀ j, ∀ f, Y f = 0 → |X j f| ≤ a * ‖f‖) :
    ∃ g ∈ V, ‖g‖ = 1 ∧ Y g = 0 ∧ (∀ i, |X i g| = a) ∧
      ∀ h, Y h = 0 → ∀ i, X i h = X i g * ⟪g,h⟫ := by
  obtain ⟨g,gv,gn,gy⟩ := rank_null V Y rank
  have b (k : I) : |X k g| ≤ a := by simpa [gn] using err k g gy
  have contact := Audit76.cube_contact X V a cube card g gv gn b
  refine ⟨g,gv,gn,gy,contact,?_⟩
  intro h hy i
  apply Audit76.contact_rigidity g h (X i) a gn (contact i) ha
  intro t
  apply err i
  simp [gy,hy]
end Next76
