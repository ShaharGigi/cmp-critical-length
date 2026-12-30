import Assembly
open Real
noncomputable section
namespace Audit
set_option maxHeartbeats 1400000
variable {b p : ℕ}

-- Convert the strict variational comparisons of the first two roots to
-- all three dimensionless inequalities used by the interpolation proof.
theorem root_bounds (m b : ℕ) (hm : 161 ≤ m) (hb : 2 ≤ b) (hmb : 2*b ≤ m)
    (x t : ℝ) (hx : 0 < x) (ht : t < x)
    (hc : x < 531/500*((m:ℝ)+3/2))
    (hr : ((m:ℝ)-b+3/2)/(m+3/2:ℝ) < t/x) :
    0 < x-t ∧ x-t < π*g b ∧ x-t < sig b*x ∧
      x-t < sig b * (4*((m:ℝ)-b)+6) := by
  have hm' : (161:ℝ) ≤ m := by exact_mod_cast hm
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hmb' : 2*(b:ℝ) ≤ m := by exact_mod_cast hmb
  have hp : (0:ℝ) < m+3/2 := by positivity
  rw [div_lt_div_iff₀ hp hx] at hr
  have hd : x-t < 531/500*b := by
    apply lt_of_mul_lt_mul_right _ hp.le
    linarith [mul_lt_mul_of_pos_right hc (show (0:ℝ) < b by positivity)]
  have hu : (b:ℝ) ≤ sig b*(m+3/2:ℝ) ∧ 531/500*b ≤ sig b*(4*((m:ℝ)-b)+6) := by
    unfold sig
    split
    · rename_i hh
      have hh' : (b:ℝ) ≤ 10 := by exact_mod_cast hh
      constructor <;> linarith
    constructor <;> linarith
  refine ⟨sub_pos.mpr ht,?_,?_,hd.trans_le hu.2⟩
  · rw [g_eq]
    linarith [mul_lt_mul_of_pos_right pi_gt_d2 (show 0 < (b:ℝ) by positivity)]
  apply lt_of_mul_lt_mul_right _ hp.le
  linarith [mul_le_mul_of_nonneg_right hu.1 hx.le]

def scaled (hb : 2 ≤ b) (x : ℝ) (hx : 0 < x) (D t : ℕ → ℝ)
    (hd : ∀ i ≤ p, 0 < D i) (h0 : D 0 ≤ π*g b) (hs : D 0 ≤ sig b*x)
    (sep : ∀ i j, i < j → j ≤ p → ((j:ℝ)-i)*π ≤ R b*(D i-D j))
    (ht : ∀ j < l b, 0 < t j) (ht' : ∀ j < l b, π*j ≤ t j) : Nodes b p where
  big := hb
  X := x*R b/π
  x0 := div_pos (mul_pos hx (rp _)) pi_pos
  y i := D i*R b/π
  t i := t i*R b/π
  yp i hi := div_pos (mul_pos (hd i hi) (rp _)) pi_pos
  top i hi := by
    have hr := rp b
    have hd' : D i ≤ D 0 := by
      by_cases hh : i=0
      · rw [hh]
      have hu := sep 0 i (by omega) hi
      rw [Nat.cast_zero,sub_zero] at hu
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
        (le_trans (by positivity : (0:ℝ) ≤ i*π) hu) hr)
    rw [←mul_div_assoc,div_le_div_iff_of_pos_right pi_pos]
    linarith [mul_le_mul_of_nonneg_right (hd'.trans hs) hr.le]
  spacing i j hij hj := by
    rw [←sub_div,le_div_iff₀ pi_pos]
    linarith [sep i j hij hj]
  first := by
    rw [d_eq,div_le_iff₀ pi_pos]
    linarith [mul_le_mul_of_nonneg_right h0 (rp b).le]
  tp j hj := div_pos (mul_pos (ht j hj) (rp _)) pi_pos
  sep j hj := by
    rw [le_div_iff₀ pi_pos]
    linarith [mul_le_mul_of_nonneg_right (ht' j hj) (rp b).le]

theorem mirror_bound (b : ℕ) (x D t c z : ℝ)
    (hd : 0 < D) (ht : 0 < t) (hc : 0 < c) (he : t = x-D)
    (hg : D ≤ 22*g b/7) (hs : D ≤ sig b*x) (hc' : D ≤ sig b*c)
    (hz : z ≤ 1/c) : z*(D^3/t) ≤ mirror b := by
  have hv := sigbounds b
  have hm := hv.1
  have hu : 0 < 1-sig b := by linarith [hv.2]
  have hw : D/t ≤ sig b/(1-sig b) := by rw [div_le_div_iff₀ ht hu,he];linarith
  have hf : D/c ≤ sig b/(1-sig b) := by
    rw [div_le_div_iff₀ hc hu]
    linarith [mul_nonneg hd.le hm]
  calc
    _ ≤ 1/c*(D^3/t) := mul_le_mul_of_nonneg_right hz (by positivity)
    _ = D*((D/t)*(D/c)) := by field_simp;ring
    _ ≤ _ := by
      rw [mirror,sq]
      exact mul_le_mul hg (mul_le_mul hw hf (by positivity) (by positivity)) (by positivity)
        (hd.le.trans hg)
end Audit
