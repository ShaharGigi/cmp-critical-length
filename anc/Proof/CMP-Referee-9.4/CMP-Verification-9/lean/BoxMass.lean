import BoxBounds
open CMP6 CMP7 CMP8 Real Finset
open scoped RealInnerProductSpace
noncomputable section
namespace CMP9
set_option maxHeartbeats 1800000
variable {a b p i j X Y : ℕ} {x : ℝ}

def Z (a X : ℕ) : ℝ := ((X:ℝ)-lo a)^3/lo a
def weight (a X : ℕ) : ℝ := D a*10000^2/Z a X
def forward (a b p : ℕ) (j : ℕ) := posRoot a (p+1+(Audit.l b+j))
def backward (a j : ℕ) := reflect (posRoot a j)
def tailRoot (a b p : ℕ) : ℕ ⊕ ℕ → Roots a := Sum.elim (forward a b p) (backward a)
def μ (a b p X : ℕ) (x : ℝ) (j : ℕ ⊕ ℕ) :=
  wt (x/10000) (tailRoot a b p j) / weight a X

theorem scaled_wt (t : Roots a) :
    wt (x/10000) t = D a*10000^2*((10000*(t:ℝ))/(10000*(t:ℝ)-x)^3) := by
  rw [weight_eq,show (t:ℝ)-x/10000=(10000*(t:ℝ)-x)/10000 by ring]
  rw [div_pow,div_div_eq_mul_div]
  ring

def env (A B c : ℝ) := A*(1/c^3+1/(2*g*c^2))+B*(1/c^2+1/(g*c))
theorem series {A B c : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0<c) (f : ℕ → ℝ)
    (hp : ∀ j, 0 ≤ f j ∧ f j ≤ A/(c+g*j)^3+B/(c+g*j)^2) :
    Summable f ∧ (∑' j, f j) ≤ env A B c := by
  have hg := gpos
  have eq : env A B c = Audit.potential (A/g^3) (B/g^2) (c/g) := by
    unfold env Audit.potential
    field_simp
    ring
  rw [eq]
  apply Audit.series _ _ _ (by positivity) (by positivity) (by positivity) _ (fun j => (hp j).1)
  intro j
  apply (hp j).2.trans
  rw [show c/(g:ℝ)+j=(c+g*j)/g by field_simp;ring]
  rw [div_pow,div_pow,div_div_div_cancel_right₀ (by positivity),div_div_div_cancel_right₀ (by positivity)]

theorem cost_cap {c : ℕ} (hc : (0:ℝ)<c) (ht : (0:ℝ)<lo a) (hl : lo a ≤ X) :
    env (Z a X*X) (Z a X) c + env 0 (Z a X) (Back a Y) ≤
      (massCap X Y (lo a) c:ℝ)/K := by
  rw [massCap,Nat.cast_add,add_div]
  apply add_le_add
  · apply le_trans _ (Fr.upper _)
    rw [Fr.val]
    push_cast [Nat.cast_sub hl]
    have hg := gpos
    unfold env Z
    apply le_of_eq
    field_simp
    ring
  · apply le_trans _ (Fr.upper _)
    rw [Fr.val,Back]
    push_cast [Nat.cast_sub hl]
    have hg := gpos
    unfold env Z
    apply le_of_eq
    field_simp
    ring

namespace Frame
variable (F : Frame a b p X Y x)
include F

theorem tlt : (lo a:ℝ) < X :=
  (F.base.trans ((ordered a).monotone (Nat.zero_le p))).trans_lt (F.before.trans_le F.range.2)
theorem zp : 0 < Z a X := div_pos (pow_pos (sub_pos.mpr F.tlt) _) F.tp
theorem weight_pos : 0<weight a X := div_pos (mul_pos (dp _) (by norm_num)) F.zp

theorem neg_weight (hi : i ≤ p) :
    wt (x/10000) (posRoot a i) ≤ -weight a X := by
  have hh := F.dist hi
  have ht := F.base.trans ((ordered a).monotone (Nat.zero_le i))
  have hd := sub_pos.mpr F.tlt
  have he : d a x i ≤ (X:ℝ)-lo a := sub_le_sub F.range.2 ht
  rw [scaled_wt]
  change D a*10000^2*(T a i/(T a i-x)^3) ≤ _
  rw [show T a i-x= -d a x i by unfold d;ring,show (-d a x i)^3= -(d a x i)^3 by ring,
    div_neg,mul_neg,neg_le_neg_iff,weight,div_eq_mul_inv,Z,inv_div]
  exact mul_le_mul_of_nonneg_left (div_le_div₀ (F.tp.le.trans ht) ht
    (pow_pos hh _) (pow_le_pow_left₀ hh.le he _)) (mul_nonneg (dp _).le (by norm_num))

omit F in
theorem normalized (t : Roots a) :
    wt (x/10000) t/weight a X = Z a X*((10000*(t:ℝ))/(10000*(t:ℝ)-x)^3) := by
  have hp := dp a
  rw [scaled_wt,weight,div_div_eq_mul_div,mul_comm (Z a X)]
  generalize 10000*(t:ℝ)/(10000*(t:ℝ)-x)^3 = v
  field_simp;ring
end Frame
end CMP9
