import FiniteCS
open Finset
noncomputable section
namespace FiniteCS
set_option maxHeartbeats 800000
variable {ι : Type} [Fintype ι]

/-- The revised integer loss test implies the real loss test. The mass numerator
can be a sum of two individually rounded numerators. -/
theorem rounded_loss (m k : ℕ) (n : ι → ℕ) (s : ℝ) (u : ι → ℝ)
    (hk : 0 < k) (hm : s ≤ (m:ℝ)/k)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ (n i:ℝ)/k)
    (h : m * (∑ i, n i ^ 2) < k^3) :
    s * (∑ i, (u i)^2) < 1 := by
  have kp : (0:ℝ)<k := by exact_mod_cast hk
  have hsum : (∑ i, u i ^ 2) ≤ (∑ i, (n i:ℝ)^2)/(k:ℝ)^2 := by
    rw [sum_div]
    apply sum_le_sum
    intro i _
    rw [← div_pow]
    exact pow_le_pow_left₀ (hu i).1 (hu i).2 _
  refine lt_of_le_of_lt (mul_le_mul hm hsum (sum_nonneg (fun _ _ => sq_nonneg _))
    (by positivity)) ?_
  rw [div_mul_div_comm, div_lt_iff₀ (by positivity), one_mul, ← pow_succ']
  exact_mod_cast h

/-- The first screen gives a strict ratio at an interior point even when the
test at the upper scaled endpoint is an equality. -/
theorem relative_screen {L X t z k : ℝ} (hk : 1 < k) (hx : z < X)
    (ht : L < t) (hs : k*(X-L) ≤ X) : k*(z-t)<z := by
  nlinarith [mul_pos (sub_pos.mpr hk) (sub_pos.mpr hx),
    mul_pos (lt_trans zero_lt_one hk) (sub_pos.mpr ht)]

/-- Scalar form of the potential comparison in scaled coordinates. -/
theorem frequency {H G V t u : ℝ} (hh : 0 < H) (ht : 0 < t)
    (le : t ≤ V) (hu : 0 ≤ u)
    (hs : H^2 * V^2 ≤ G^2 * V^2 + H^2*u) :
    1-u/t^2 ≤ (G/H)^2 := by
  have bound : (H^2-G^2)*t^2 ≤ H^2*u := by
    rcases le_total (H^2) (G^2) with h|h
    · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
        (sq_nonneg t)).trans (by positivity)
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le le 2)
      (sub_nonneg.mpr h)).trans (by linarith)
  rw [div_pow]
  field_simp
  rw [div_le_div_iff₀ (sq_pos_of_pos ht) (sq_pos_of_pos hh)]
  linarith

/-- Power comparison for transfer with the same self-adjoint operator. -/
theorem odd_compare (a b : ℝ) (h : a ≤ b) (j : ℕ) :
    a^(2*j+1) ≤ b^(2*j+1) := by
  exact (show Odd (2*j+1) from ⟨j,rfl⟩).strictMono_pow.monotone h

#print axioms rounded_loss
#print axioms relative_screen
#print axioms frequency
#print axioms odd_compare
end FiniteCS
