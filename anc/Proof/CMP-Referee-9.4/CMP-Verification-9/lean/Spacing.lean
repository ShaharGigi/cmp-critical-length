import Quant
open Finset
noncomputable section
namespace Next76
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {I J : Type} [Fintype I] [Fintype J]

theorem missing (x : I → ℝ) (y : J → ℝ) (d : ℝ) (hd : 0 < d)
    (sep : ∀ i k, i ≠ k → 2*d ≤ |x i - x k|)
    (count : Fintype.card J < Fintype.card I) :
    ∃ i, d^Fintype.card J ≤ |∏ j, (x i - y j)| := by
  have hit : ∃ i, ∀ j, d ≤ |x i-y j| := by
    by_contra! h
    choose f hf using h
    have inj : Function.Injective f := by
      intro i k he
      by_contra hn
      have h1 := hf i
      rw [he] at h1
      have hs := abs_sub_le (x i) (y (f k)) (x k)
      rw [abs_sub_comm (y (f k))] at hs
      linarith [sep i k hn,hf k]
    exact (not_lt.mpr (Fintype.card_le_of_injective f inj)) count
  obtain ⟨i,hi⟩ := hit
  refine ⟨i,?_⟩
  rw [Finset.abs_prod]
  simpa using (Finset.prod_le_prod (s:=univ) (f:=fun _ : J => d)
    (g:=fun j => |x i-y j|) (fun _ _ => hd.le) (fun j _ => hi j))

-- X and Y are contact and sample maps.  W i is the polynomial witness at i.
theorem spaced_gap [Nontrivial I] (V : Submodule ℝ H) [FiniteDimensional ℝ V]
    (X : I → H →ₗ[ℝ] ℝ) (Y : H →ₗ[ℝ] (J → ℝ))
    (x : I → ℝ) (y : J → ℝ) (d L : ℝ) (hd : 0 < d) (hL : 0 < L)
    (sep : ∀ i k, i ≠ k → 2*d ≤ |x i - x k|)
    (count : Fintype.card J < Fintype.card I)
    (dim : Module.finrank ℝ V = Fintype.card I)
    (a e : ℝ) (ha : 0 < a)
    (cube : ∀ f ∈ V, (∀ i, |X i f| ≤ a) → ‖f‖ ≤ 1)
    (card : ∀ i, ∃ v ∈ V, X i v = 1 ∧ 1 ≤ ‖v‖ ∧ ∀ j, j ≠ i → X j v = 0)
    (err : ∀ j, ∀ f, Y f = 0 → |X j f| ≤ e * ‖f‖)
    (W : I → H) (bound : ∀ i, ‖W i‖ ≤ L) (kill : ∀ i, Y (W i) = 0)
    (diag : ∀ i, X i (W i) = ∏ j, (x i-y j))
    (off : ∀ i j, j ≠ i → X j (W i) = 0) :
    1 + (d^Fintype.card J/L)^2 / 4 ≤ (e/a)^2 ∧ a < e := by
  obtain ⟨i,hi⟩ := missing x y d hd sep count
  rw [←diag i] at hi
  have hp : 0 < d^Fintype.card J := by positivity
  have hw : W i ≠ 0 := by
    intro hz
    rw [hz,map_zero,abs_zero] at hi
    linarith
  obtain ⟨j,hj⟩ := exists_ne i
  let h := ‖W i‖⁻¹ • W i
  have hh := norm_pos_iff.mpr hw
  have hn : ‖h‖ = 1 := by
    simp only [h,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hh),
      inv_mul_cancel₀ hh.ne']
  have hy : Y h = 0 := by simp [h,kill]
  have h0 : X j h = 0 := by simp [h,off i j hj]
  have lb : d^Fintype.card J/L ≤ |X i h| := by
    unfold h
    rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hh),←div_eq_inv_mul]
    exact (div_le_div_of_nonneg_right hi hL.le).trans (div_le_div_of_nonneg_left (abs_nonneg _) hh (bound i))
  have hv := (div_pos hp hL).trans_le lb
  have hg := sample_gap V X Y (by rwa [dim]) a e ha cube card err h hn hy i j hv h0
  have hm := pow_le_pow_left₀ (div_pos hp hL).le lb 2
  refine ⟨by linarith [sq_abs (X i h)],?_⟩
  have he : 0 < e := by simpa [hn] using hv.trans_le (err i h hy)
  apply lt_of_not_ge; intro hle
  have h1 := (div_le_one ha).mpr hle
  nlinarith [div_pos he ha,sq_pos_of_ne_zero (abs_pos.mp hv)]
end Next76
