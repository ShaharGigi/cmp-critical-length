import Narrow
noncomputable section
namespace SplitTest
set_option maxHeartbeats 1500000

theorem ten_ratio :
    ((1+(115:ℝ)/(2*10991))/(1-5/(49:ℝ)^2))^2 ≤ 1+148/10000 := by norm_num

-- j is the decreasing order divided by k. The sequence v need only be
-- evaluated through the last requested stage n, where b=n+1.
theorem ten_steps (n : ℕ) (hn : n ≤ 9) (x : ℝ) (j v : ℕ → ℝ)
    (hx : x ≤ 1+148/10000) (start : 1 ≤ v 0)
    (order : ∀ i < n, 1 ≤ j i)
    (rec : ∀ i < n, v (i+1) = j i - x/(j i + v i)) :
    45816/1000000 ≤ v n := by
  have step (i : ℕ) (hi : i < n) (r s : ℝ) (hr : 0 < r)
      (hs : s ≤ (r-148/10000)/(1+r)) (hv : r ≤ v i) : s ≤ v (i+1) := by
    rw [rec i hi]
    exact hs.trans (backward _ _ _ _ _ (order i hi) hr hv (by norm_num) hx)
  have e0 : 1000000/1000000 ≤ v 0 := by norm_num; exact start
  by_cases z0 : n = 0
  · rw [z0];exact le_trans (by norm_num) e0
  have e1 : 492600/1000000 ≤ v 1 :=
    step 0 (by omega) (1000000/1000000) _ (by norm_num) (by norm_num) e0
  by_cases z1 : n = 1
  · rw [z1];exact le_trans (by norm_num) e1
  have e2 : 320112/1000000 ≤ v 2 :=
    step 1 (by omega) (492600/1000000) _ (by norm_num) (by norm_num) e1
  by_cases z2 : n = 2
  · rw [z2];exact le_trans (by norm_num) e2
  have e3 : 231277/1000000 ≤ v 3 :=
    step 2 (by omega) (320112/1000000) _ (by norm_num) (by norm_num) e2
  by_cases z3 : n = 3
  · rw [z3];exact le_trans (by norm_num) e3
  have e4 : 175815/1000000 ≤ v 4 :=
    step 3 (by omega) (231277/1000000) _ (by norm_num) (by norm_num) e3
  by_cases z4 : n = 4
  · rw [z4];exact le_trans (by norm_num) e4
  have e5 : 136939/1000000 ≤ v 5 :=
    step 4 (by omega) (175815/1000000) _ (by norm_num) (by norm_num) e4
  by_cases z5 : n = 5
  · rw [z5];exact le_trans (by norm_num) e5
  have e6 : 107427/1000000 ≤ v 6 :=
    step 5 (by omega) (136939/1000000) _ (by norm_num) (by norm_num) e5
  by_cases z6 : n = 6
  · rw [z6];exact le_trans (by norm_num) e6
  have e7 : 83641/1000000 ≤ v 7 :=
    step 6 (by omega) (107427/1000000) _ (by norm_num) (by norm_num) e6
  by_cases z7 : n = 7
  · rw [z7];exact le_trans (by norm_num) e7
  have e8 : 63527/1000000 ≤ v 8 :=
    step 7 (by omega) (83641/1000000) _ (by norm_num) (by norm_num) e7
  by_cases z8 : n = 8
  · rw [z8];exact le_trans (by norm_num) e8
  have e9 : 45816/1000000 ≤ v 9 :=
    step 8 (by omega) (63527/1000000) _ (by norm_num) (by norm_num) e8

  rw [show n=9 by omega]; exact e9

theorem ten_end (k d : ℝ) (hk : 10991 ≤ k) (hd : 45816/1000000 ≤ d/k) :
    1 ≤ d ∧ k^2 < d^2*(d-1) := by
  have hp : 0 < k := by linarith
  have h := (le_div_iff₀ hp).mp hd
  have hg : 500 ≤ d := by linarith
  have hs := pow_le_pow_left₀ (by positivity) h 2
  have ht := mul_le_mul_of_nonneg_left (show 499 ≤ d-1 by linarith) (sq_nonneg d)
  constructor
  · linarith
  · nlinarith [show 0 < k^2 by positivity]

end SplitTest
