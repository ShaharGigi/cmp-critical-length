import AllLoss
import Factors
open Real Finset
noncomputable section
namespace Audit
set_option maxHeartbeats 1100000

def C (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => x
  | n+2 => 2*x*C x (n+1)-C x n

theorem trig (θ : ℝ) (n : ℕ) : C (cos θ) n = cos (n*θ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [C]
  | one => simp [C]
  | more n ih jh =>
    rw [C,ih,jh]
    rw [two_mul_cos_mul_cos]
    push_cast
    rw [show θ-((n:ℝ)+1)*θ = -(n*θ) by ring, cos_neg,
      show θ+((n:ℝ)+1)*θ = ((n:ℝ)+2)*θ by ring]
    ring

theorem unit (x : ℝ) (hl : -1 ≤ x) (hu : x ≤ 1) (n : ℕ) : |C x n| ≤ 1 := by
  rw [←cos_arccos hl hu,trig]
  exact abs_cos_le_one _

theorem growth (x y : ℝ) (hy : 1 ≤ y) (hx : y ≤ x) (n : ℕ) :
    1 ≤ C y n ∧ C y n ≤ C y (n+1) ∧ C y n ≤ C x n ∧
    C x n - C y n ≤ C x (n+1)-C y (n+1) := by
  induction n with
  | zero => simp [C];constructor <;> linarith
  | succ n ih =>
    obtain ⟨h1,h2,h3,h4⟩ := ih
    have h5 : C y (n+1) ≤ C x (n+1) := by linarith
    refine ⟨h1.trans h2, ?_,h5, ?_⟩
    · rw [C]
      nlinarith [mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ C y (n+1) by linarith)]
    rw [C,C]
    linarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ C x (n+1) by linarith),
      mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr h5)]

theorem hyp (r : ℝ) (hr : 0 < r) (n : ℕ) :
    C ((r+r⁻¹)/2) n = (r^n+(r⁻¹)^n)/2 := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [C]
  | one => simp [C]
  | more n ih jh =>
    rw [C,ih,jh]
    simp only [pow_succ]
    generalize r^n = a
    generalize r⁻¹^n = b
    field_simp
    ring

theorem outside (b n : ℕ) (hn : h b ≤ n) (z : ℝ) (hz : (rho b+(rho b)⁻¹)/2 ≤ z) :
    T b ≤ C z n := by
  have hr : 1 ≤ rho b := by unfold rho;split <;> norm_num
  have hr' : 0 < rho b := zero_lt_one.trans_le hr
  have hy : 1 ≤ (rho b+(rho b)⁻¹)/2 := by
    unfold rho;split <;> norm_num
  have ht := growth z _ hy hz n
  apply le_trans _ ht.2.2.1
  apply max_le ht.1
  rw [hyp _ hr']
  linarith [pow_le_pow_right₀ hr hn, show 0 ≤ ((rho b)⁻¹)^n by positivity]

def χ (X G s : ℝ) := 1+2*(1/3-s)/(2/3+X/G)
def pole (X y : ℝ) := 1-X/y

theorem suppress (b n : ℕ) (hn : h b ≤ n) (X G y s : ℝ)
    (hx : 0 < X) (hg : 0 < G) (hy : 0 < y) (hσ : y ≤ sig b*X)
    (hl : y/G ≤ 17/15) (hs : 1/3 ≤ s) (hs' : s ≤ 1+X/G) :
    |C (χ X G s) n / C (χ X G (pole X y)) n| ≤ 1/T b := by
  have hw : (rho b+(rho b)⁻¹)/2 ≤ χ X G (pole X y) := by
    have hh : χ X G (pole X y) = 1+2*((X-y)/y+1/3)/(2/3+X/G) := by
      unfold χ pole
      rw [sub_div,div_self hy.ne'];ring
    rw [hh]
    unfold rho
    unfold sig at hσ
    split
    · rename_i h1
      rw [if_pos h1] at hσ
      refine le_trans (by norm_num : _ ≤ (85/36:ℝ)) (CMP.exterior_small X y G hx hy hg (by linarith) hl)
    · rename_i h1
      rw [if_neg h1] at hσ
      refine le_trans (by norm_num : _ ≤ (53/28:ℝ)) (CMP.exterior X y G hx hy hg (by linarith) hl)
  have ho := outside b n hn _ hw
  have ht := T_pos b
  have hd : 0 < 2/3+X/G := by positivity
  have h1 : -1 ≤ χ X G s := by
    rw [χ,←sub_le_iff_le_add',le_div_iff₀ hd];linarith
  have h2 : χ X G s ≤ 1 := by
    rw [χ,add_le_iff_nonpos_right,div_nonpos_iff]
    exact Or.inr ⟨by linarith,hd.le⟩
  rw [abs_div,abs_of_pos (ht.trans_le ho)]
  exact div_le_div₀ zero_le_one (unit _ h1 h2 n) ht ho
end Audit
