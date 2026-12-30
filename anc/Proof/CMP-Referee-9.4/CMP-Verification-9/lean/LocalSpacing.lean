import IntervalTest
open CMP6 CMP7 CMP8 Real Finset
open scoped RealInnerProductSpace
noncomputable section
namespace CMP9
set_option maxHeartbeats 1800000
variable {a b p i j X Y : ℕ} {x : ℝ}

theorem gpos : (0:ℝ)<g := by norm_num [g]
theorem gpile : (g:ℝ) ≤ 10000*π := by norm_num [g];linarith [pi_gt_d4]
theorem gapPos : (0:ℝ)<gap a X := by unfold gap;split <;> first | exact gpos | norm_num
theorem gapOK : speed a X (gap a X)=true := by
  unfold gap;split
  · assumption
  simp [speed]

theorem speed_bound {q : ℕ} (hq : (0:ℝ)<q) (h : speed a X q=true)
    {t : ℝ} (hp : 0<t) (ht : 10000*t ≤ X) : pot a t ≤ ((g:ℝ)/q)^2 := by
  simp only [speed,decide_eq_true_eq] at h
  have hs : (q:ℝ)^2*X^2 ≤ (g:ℝ)^2*X^2+(q:ℝ)^2*a*((a:ℝ)+1)*10000^2 := by exact_mod_cast h
  have hv : ((q:ℝ)^2-g^2)*(10000*t)^2 ≤ (q:ℝ)^2*a*((a:ℝ)+1)*10000^2 := by
    rcases le_total ((q:ℝ)^2) (g^2) with hl|hl
    · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl) (sq_nonneg _)).trans (by positivity)
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht 2)
      (sub_nonneg.mpr hl)).trans (by linarith)
  rw [pot,sub_le_comm,le_div_iff₀ (by positivity),div_pow]
  field_simp
  rw [div_le_iff₀ (by positivity)]
  linarith

def T (a i : ℕ) := 10000*root a i
theorem pi_space (a i j : ℕ) (h : i ≤ j) : ((j:ℝ)-i)*g ≤ T a j-T a i := by
  have hi := mul_le_mul_of_nonneg_left gpile (sub_nonneg.mpr (show (i:ℝ)≤j by exact_mod_cast h))
  unfold T
  linarith [pi_gap a i j h]

theorem uniform_space (h : i ≤ j) (hl : T a j ≤ X) :
    ((j:ℝ)-i)*gap a X ≤ T a j-T a i := by
  have hq : (0:ℝ)<gap a X := gapPos
  have H := all_gap a i j h (g/gap a X) (div_pos gpos hq)
    (fun t ht he => speed_bound hq gapOK ht (by unfold T at hl;linarith))
  rw [div_mul_eq_mul_div,le_div_iff₀ hq] at H
  have ht := sub_nonneg.mpr ((root_mono a).monotone h)
  unfold T
  have hp := mul_le_mul_of_nonneg_left gpile (mul_nonneg
    (sub_nonneg.mpr (show (i:ℝ) ≤ j by exact_mod_cast h)) hq.le)
  exact le_of_mul_le_mul_left (by linarith only [hp,H] : (g:ℝ)*_ ≤ (g:ℝ)*_) gpos

theorem grid_bound (ha : 2 ≤ a) (hu : a ≤ 152) (hc : gridOK a=true)
    (hi : i ≤ 40) : (lower a i:ℝ) ≤ T a i := by
  simp only [gridOK,Bool.and_eq_true,decide_eq_true_eq] at hc
  induction i with
  | zero => rw [hc.1.2];exact (bracket10000 _ ha (by omega)).1.le
  | succ i ih =>
    have hh := from_runs hc.2 (Nat.zero_le i) (by omega)
    simp only [stepOK,Bool.and_eq_true,decide_eq_true_eq] at hh
    by_contra! he
    have hp : (0:ℝ) < ↑(lower a (i+1)-lower a i) := by exact_mod_cast Nat.sub_pos_of_lt hh.1
    have hr := step_gap a i (g/↑(lower a (i+1)-lower a i)) (div_pos gpos hp)
      (fun t ht => speed_bound hp hh.2 ((root_pos a i).trans ht.1)
        (by unfold T at he;linarith [ht.2]))
    rw [div_mul_eq_mul_div,le_div_iff₀ hp] at hr
    have h1 := mul_le_mul_of_nonneg_right gpile hp.le
    rw [Nat.cast_sub hh.1.le] at hr h1
    have h2 := mul_lt_mul_of_pos_left
      (show T a (i+1)-T a i < (lower a (i+1):ℝ)-lower a i by linarith [ih (by omega)]) gpos
    unfold T at h2
    linarith only [hr,h1,h2]

theorem fromScan (h : verify a b=true) (hc : gridOK a=true) (ha : 2 ≤ a) (hu : a ≤ 152)
    (hp : T a p < hi (a+b)) : block a b (hi (a+b)) (lo (a+b)) p=true := by
  have hn (k : ℕ) : bound a (hi (a+b)) k ≤ k := by
    induction k with
    | zero => simp [bound]
    | succ k ih => rw [bound];split <;> omega
  simp only [verify,Bool.and_eq_true] at h
  have H := h.2
  change scan a b (hi (a+b)) (lo (a+b)) (bound a (hi (a+b)) 21)=true at H
  have hn' := hn 21
  generalize bound a (hi (a+b)) 21 = n at H hn'
  have lt (he : hi (a+b) ≤ lower a n) : p < n := by
    by_contra! hnp
    have h1 : (hi (a+b):ℝ) ≤ lower a n := by exact_mod_cast he
    have h2 := grid_bound ha hu hc (show n ≤40 by omega)
    unfold T at hp h2
    linarith [((root_mono a).monotone hnp)]
  cases n with
  | zero => simp only [scan,decide_eq_true_eq] at H;have := lt H;omega
  | succ n =>
    simp only [scan,Bool.and_eq_true,decide_eq_true_eq] at H
    exact from_runs H.2 (Nat.zero_le _) (by simpa using lt H.1)
end CMP9
