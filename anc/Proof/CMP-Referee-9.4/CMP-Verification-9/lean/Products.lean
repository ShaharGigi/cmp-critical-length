import Cheb
open Finset CMP Real
noncomputable section
namespace Audit
set_option maxHeartbeats 1700000
variable {b p : ℕ}

-- X=x R/π, y_i=D_i R/π, t_j=Δ_j R/π.
def G (b : ℕ) := R b * l b
structure Nodes (b p : ℕ) where
  big : 2 ≤ b
  X : ℝ
  x0 : 0 < X
  y : ℕ → ℝ
  t : ℕ → ℝ
  yp : ∀ i ≤ p, 0 < y i
  top : ∀ i ≤ p, y i ≤ sig b*X
  spacing : ∀ i j, i < j → j ≤ p → (j:ℝ)-i ≤ y i-y j
  first : y 0 ≤ d b
  tp : ∀ j < l b, 0 < t j
  sep : ∀ j < l b, R b*j ≤ t j

theorem rp (b : ℕ) : 0 < R b := by unfold R v; split_ifs <;> norm_num
theorem gp (hb : 2 ≤ b) : 0 < g b := by rw [g_eq];positivity
theorem Gp (hb : 2 ≤ b) : 0 < G b := by
  have hl : 0 < l b := by unfold l;omega
  exact mul_pos (rp b) (by positivity)
theorem sigbounds (b : ℕ) : 0 ≤ sig b ∧ sig b ≤ 1/2 := by unfold sig;split <;> norm_num
theorem yn (N : Nodes b p) (i : ℕ) (hi : i ≤ p) : N.y i ≤ d b-i := by
  by_cases hj : i=0
  · simpa [hj] using N.first
  have hh := N.spacing 0 i (by omega) hi
  rw [Nat.cast_zero] at hh
  linarith [N.first]

theorem plen (N : Nodes b p) : p ≤ n b := by
  have hp : (p:ℝ) ≤ d b := by linarith [yn N p le_rfl,N.yp p le_rfl]
  rw [d,le_div_iff₀ (by norm_num)] at hp
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 5000)).mpr
  exact_mod_cast hp

theorem relative (N : Nodes b p) (i : ℕ) (hi : i ≤ p) :
    N.y i / G b ≤ 17/15 := by
  have hr := rp b
  rw [div_le_iff₀ (Gp N.big),G]
  have hu : g b ≤ 17/15*l b := by rw [g_eq];linarith [lmin b]
  have hd := yn N i hi
  rw [d_eq] at hd
  linarith [mul_le_mul_of_nonneg_right hu hr.le,show (0:ℝ) ≤ i by positivity]

theorem negOne (N : Nodes b p) (i j : ℕ) (hi : i ≤ p) (hj : j ≤ p) (hne : i ≠ j)
    (s : ℝ) (hs : 1/3 ≤ s) (hs' : s ≤ 1+N.X/G b) :
    |(s-pole N.X (N.y j))/(pole N.X (N.y i)-pole N.X (N.y j))| ≤
      (d b-i) / |(i:ℝ)-j| * bf b j := by
  have h0 := N.yp i hi
  have h1 := N.yp j hj
  have hx := N.x0
  have hg := Gp N.big
  have h2 : 0 < |(i:ℝ)-j| := abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hne))
  have h3 : |(i:ℝ)-j| ≤ |N.y i-N.y j| := by
    rcases lt_or_gt_of_ne hne with he|he
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (show (i:ℝ) ≤ j by exact_mod_cast he.le))]
      exact (N.spacing i j he hj).trans (le_abs_self _)
    rw [abs_of_nonneg (sub_nonneg.mpr (show (j:ℝ) ≤ i by exact_mod_cast he.le)),abs_sub_comm]
    exact (N.spacing j i he hi).trans (le_abs_self _)
  have hne' := sub_ne_zero.mp (abs_pos.mp (h2.trans_le h3))
  have h4 : 0 ≤ 1+(s-1)*N.y j/N.X := by
    have hy : N.y j ≤ N.X := by
      linarith [N.top j hj,mul_le_mul_of_nonneg_right (sigbounds b).2 hx.le]
    rw [←sub_le_iff_le_add',le_div_iff₀ hx]
    linarith [mul_nonneg (by linarith : 0 ≤ s) h1.le]
  have h5 : 1+(s-1)*N.y j/N.X ≤ bf b j := by
    unfold bf
    apply add_le_add le_rfl
    calc
      _ ≤ (N.X/G b)*N.y j/N.X :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) h1.le) hx.le
      _ = N.y j/G b := by field_simp;ring
      _ ≤ _ := div_le_div_of_nonneg_right (yn N j hj) hg.le
  unfold pole
  rw [negative_cross _ _ _ _ hx h0 h1 hne',abs_div,abs_mul,abs_of_pos h0,abs_of_nonneg h4,
    mul_div_right_comm]
  exact mul_le_mul (div_le_div₀ (h0.le.trans (yn N i hi)) (yn N i hi) h2 h3) h5 h4
    (div_nonneg (h0.le.trans (yn N i hi)) h2.le)

def z (N : Nodes b p) (j : ℕ) := 1+N.X/N.t j
theorem posOne (N : Nodes b p) (i j : ℕ) (hi : i ≤ p) (hj : j < l b)
    (s : ℝ) (hs : 1/3 ≤ s) (hz : s ≤ z N j) :
    |(z N j-s)/(z N j-pole N.X (N.y i))| ≤ af b j := by
  have hx := N.x0
  have hd := N.yp i hi
  have ht := N.tp j hj
  have hg := gp N.big
  have hr := rp b
  have hu : 0 < z N j-pole N.X (N.y i) := by
    unfold pole z
    linarith [show 0 < N.X/N.y i by positivity, show 0 < N.X/N.t j by positivity]
  rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hz) hu.le)]
  unfold z pole
  rw [positive_cross _ _ _ _ hx hd ht]
  have hv : (j:ℝ)/g b ≤ N.t j/N.y i := by
    rw [div_le_div_iff₀ hg hd]
    have hu' := yn N i hi
    rw [d_eq] at hu'
    have hh : N.y i ≤ g b*R b := by linarith [show (0:ℝ) ≤ i by positivity]
    linarith [mul_le_mul_of_nonneg_left hh (show (0:ℝ) ≤ j by positivity),
      mul_le_mul_of_nonneg_right (N.sep j hj) hg.le]
  calc
    _ ≤ (1+2*sig b/3*(N.t j/N.y i))/(1+N.t j/N.y i) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply add_le_add le_rfl
      rw [←mul_div_assoc,div_le_div_iff₀ hx hd]
      have hw : (1-s)*N.y i ≤ 2/3*(sig b*N.X) :=
        mul_le_mul (by linarith) (N.top i hi) hd.le (by norm_num)
      linarith [mul_le_mul_of_nonneg_right hw ht.le]
    _ ≤ _ := by
      refine (positive_factor _ _ _ (by linarith [(sigbounds b).2] : 2*sig b/3 ≤ 1)
        (by positivity) hv).trans_eq ?_
      unfold af
      field_simp
      ring
end Audit
