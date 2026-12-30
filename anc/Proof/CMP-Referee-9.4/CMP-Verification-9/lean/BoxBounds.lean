import PoleFrame
open CMP6 CMP7 CMP8 Real Finset
open scoped RealInnerProductSpace
noncomputable section
namespace CMP9
set_option maxHeartbeats 1800000
variable {a b p i j X Y : ℕ} {x : ℝ}

def Fr.val (v : Fr) := (v.n:ℝ)/v.d
theorem Fr.nonneg (v : Fr) : 0 ≤ v.val := by unfold val;positivity
theorem Fr.map_mul (u v : Fr) : (u.mul v).val=u.val*v.val := by
  simp only [mul,val,Nat.cast_mul,div_mul_div_comm]
theorem Kpos : (0:ℝ)<K := by norm_num [K]
theorem Fr.upper (u : Fr) : u.val ≤ (u.cap:ℝ)/K := by
  by_cases h : u.d=0
  · rw [val,h,Nat.cast_zero,div_zero];positivity
  have hd : (0:ℝ)<u.d := by exact_mod_cast Nat.pos_of_ne_zero h
  rw [val,div_le_div_iff₀ hd Kpos]
  exact_mod_cast (Nat.lt_mul_div_succ (u.n*K) (Nat.pos_of_ne_zero h) |>.le).trans_eq (mul_comm _ _)
theorem eval_many (f : ℕ → Fr) (k : ℕ) :
    (many f k).val = ∏ i ∈ range k, (f i).val := by
  induction k with
  | zero => simp [many,Fr.val]
  | succ k ih => rw [many,Fr.map_mul,prod_range_succ,ih]
theorem eval_sum (f : ℕ → ℕ) (k : ℕ) :
    (addUp f k:ℝ) = ∑ i ∈ range k, (f i:ℝ) := by
  induction k with
  | zero => simp [addUp]
  | succ k ih => rw [addUp,Nat.cast_add,sum_range_succ,ih]

def neg (a : ℕ) (x : ℝ) (i : ℕ) := 1-x/d a x i
def pos (a p : ℕ) (x : ℝ) (j : ℕ) := 1+x/e a p x j
def Survives (a b p X : ℕ) (x s : ℝ) :=
  1/3 ≤ s ∧ s ≤ 1+x/cut a b X p ∧ ∀ j < Audit.l b, s ≤ pos a p x j

namespace Frame
variable (F : Frame a b p X Y x)
include F

theorem below (hi : i ≤ p) : neg a x i < 0 := by
  rw [neg,sub_neg,one_lt_div (F.dist hi)]
  linarith [F.size hi,F.radius hi,F.range.1,F.xp]
theorem above (j : ℕ) : 0 < pos a p x j := by
  have := F.xp
  have := F.ep j
  unfold pos;positivity

theorem diff (hi : i ≤ p) (hj : j ≤ p) (hne : i ≠ j) :
    0 < (↑((i-j)+(j-i)):ℝ)*(gap a X) ∧
    (↑((i-j)+(j-i)):ℝ)*(gap a X) ≤ |d a x i-d a x j| := by
  constructor
  · exact mul_pos (by exact_mod_cast (show 0<(i-j)+(j-i) by omega)) gapPos
  rcases lt_or_gt_of_ne hne with lt|lt
  · rw [Nat.sub_eq_zero_of_le lt.le,zero_add,Nat.cast_sub lt.le]
    exact (F.sep lt.le hj).trans (le_abs_self _)
  rw [Nat.sub_eq_zero_of_le lt.le,add_zero,Nat.cast_sub lt.le,abs_sub_comm]
  exact (F.sep lt.le hi).trans (le_abs_self _)

theorem neg_ne (hi : i ≤ p) (hj : j ≤ p) (hne : i ≠ j) :
    neg a x i ≠ neg a x j := by
  have H := F.diff hi hj hne
  have h0 := sub_ne_zero.mp (abs_pos.mp (H.1.trans_le H.2))
  intro he
  unfold neg at he
  have h2 : x/d a x i=x/d a x j := by linarith
  exact h0 ((mul_left_cancel₀ F.xp.ne' ((div_eq_div_iff (F.dist hi).ne' (F.dist hj).ne').mp h2)).symm)

theorem negative_box (hi : i ≤ p) (hj : j ≤ p) (hne : i ≠ j) {s : ℝ}
    (hs : Survives a b p X x s) :
    |(s-neg a x j)/(neg a x i-neg a x j)| ≤ (nf a X (cut a b X p) i j).val := by
  have hx := F.xp
  have hd := F.dist hi
  have he := F.dist hj
  have hc := F.cp
  have H := F.diff hi hj hne
  have h0 := sub_ne_zero.mp (abs_pos.mp (H.1.trans_le H.2))
  have h4 : 0 ≤ 1+(s-1)*d a x j/x := by
    rw [←sub_le_iff_le_add',le_div_iff₀ hx]
    linarith [F.size hj,F.radius hj,F.range.1,mul_nonneg (show 0 ≤ s by linarith [hs.1]) he.le]
  have h5 : 1+(s-1)*d a x j/x ≤ 1+r a X j/(cut a b X p:ℝ) := by
    apply add_le_add le_rfl
    calc
      _ ≤ (x/cut a b X p)*d a x j/x :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [hs.2.1]) he.le) hx.le
      _ = d a x j/cut a b X p := by field_simp;ring
      _ ≤ _ := div_le_div_of_nonneg_right (F.radius hj) hc.le
  unfold neg
  rw [CMP.negative_cross _ _ _ _ hx hd he h0,abs_div,abs_mul,abs_of_pos hd,abs_of_nonneg h4,
    mul_div_right_comm]
  apply (mul_le_mul (div_le_div₀ (F.rp hi).le (F.radius hi) H.1 H.2) h5 h4
    (div_nonneg (F.rp hi).le H.1.le)).trans
  rw [nf,Fr.val];simp only [Nat.cast_mul, Nat.cast_add]
  rw [←Nat.cast_add (i-j) (j-i)]
  rw [show (1:ℝ)+(r a X j:ℝ)/cut a b X p=((cut a b X p:ℝ)+r a X j)/cut a b X p by field_simp]
  rw [div_mul_div_comm,mul_comm (↑((i-j)+(j-i)):ℝ)]
end Frame
end CMP9
