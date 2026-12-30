import SturmComparison
open Real Set CMP6
noncomputable section
namespace CMP7
set_option maxHeartbeats 900000
variable {n : ℕ} {x y : ℝ}
theorem gap (hx : 0 < x) (hxy : x < y) (h0 : sph x n=0) (h1 : sph y n=0)
    (hn : ∀ t ∈ Ioo x y, sph t n ≠ 0)
    (r : ℝ) (hr : 0 < r) (hpot : ∀ t ∈ Ioo x y, pot n t ≤ r^2) :
    π ≤ r*(y-x) := by
  by_contra! hh
  let c := (π-r*(x+y))/2
  have gp (t : ℝ) (ht : t ∈ Icc x y) : 0 < sin (r*t+c) := by
    unfold c
    exact sin_pos_of_pos_of_lt_pi (by nlinarith [ht.1]) (by nlinarith [ht.2])
  have sol : Sol x y (U n) (V n) (pot n) := u_sol n hx
  have nz (t : ℝ) (ht : t ∈ Ioo x y) : U n t ≠ 0 :=
    mul_ne_zero (hx.trans ht.1).ne' (hn t ht)
  have a : U n x=0 := by simp [U,h0]
  have b : U n y=0 := by simp [U,h1]
  rcases orient isPreconnected_Ioo (nonempty_Ioo.mpr hxy)
    (sol.cont.mono Ioo_subset_Icc_self) nz with h|h
  · exact comparison hxy sol (sine_sol r c) a b h gp hpot
  exact comparison hxy sol.neg (sine_sol r c) (by simp [a]) (by simp [b])
    (fun z hz => neg_pos.mpr (h z hz)) gp hpot

theorem far_zero (n : ℕ) (b : ℝ) : ∃ t : ℝ, b < t ∧ 0 < t ∧ sph t n=0 := by
  let x := max b (2*((n:ℝ)+1))+1
  let y := x+2*π
  have xb : b < x := by unfold x;linarith [le_max_left b (2*((n:ℝ)+1))]
  have xn : 2*((n:ℝ)+1) < x := by unfold x;linarith [le_max_right b (2*((n:ℝ)+1))]
  have hx : 0 < x := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hxy : x < y := by unfold y;linarith [pi_pos]
  by_contra! h
  have sol : Sol x y (U n) (V n) (pot n) := u_sol n hx
  have hu (t : ℝ) (ht : t ∈ Icc x y) : U n t ≠ 0 :=
    mul_ne_zero (hx.trans_le ht.1).ne' (h t (xb.trans_le ht.1) (hx.trans_le ht.1))
  have hp (t : ℝ) (ht : t ∈ Ioo x y) : (1/2:ℝ)^2 ≤ pot n t := by
    have h2 := pow_le_pow_left₀ (show 0 ≤ 2*((n:ℝ)+1) by positivity) (xn.trans ht.1).le 2
    have ht0 := hx.trans ht.1
    rw [pot,le_sub_comm,div_le_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  let c := -x/2
  have h0 : sin (1/2*x+c)=0 := by unfold c;ring_nf;exact sin_zero
  have h1 : sin (1/2*y+c)=0 := by unfold y c;ring_nf;exact sin_pi
  have hf (t : ℝ) (ht : t ∈ Ioo x y) : 0 < sin (1/2*t+c) := by
    unfold c
    change x < t ∧ t < x+2*π at ht
    rw [show 1/2*t + -x/2=(t-x)/2 by ring]
    exact sin_pos_of_pos_of_lt_pi (div_pos (sub_pos.mpr ht.1) (by norm_num)) ((div_lt_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by linarith only [ht.2]))
  rcases orient isPreconnected_Icc (nonempty_Icc.mpr hxy.le) sol.cont hu with h|h
  · exact comparison hxy (sine_sol (1/2) c) sol h0 h1 hf h hp
  exact comparison hxy (sine_sol (1/2) c) sol.neg h0 h1 hf
    (fun t ht => neg_pos.mpr (h t ht)) hp
end CMP7
