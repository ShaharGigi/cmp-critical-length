import LocalSpacing
open CMP6 CMP7 CMP8 Real Finset
open scoped RealInnerProductSpace
noncomputable section
namespace CMP9
set_option maxHeartbeats 1800000
variable {a b p i j X Y : ℕ} {x : ℝ}

def d (a : ℕ) (x : ℝ) (i : ℕ) := x-T a i
def e (a p : ℕ) (x : ℝ) (j : ℕ) := T a (p+1+j)-x
def cut (a b X p : ℕ) := w a X p (Audit.l b)
def Back (a Y : ℕ) := lo a+Y
structure Frame (a b p X Y : ℕ) (x : ℝ) : Prop where
  big : 2 ≤ b
  dim : p+1+Audit.l b ≤ b
  cnt : p+1+Audit.l b ≤ 40
  low : ∀ i, i ≤ 40 → (lower a i:ℝ) ≤ T a i
  inc : ∀ i, i ≤ 40 → lo a ≤ lower a i
  eq : lower a 0=lo a
  tp : 0 < (lo a:ℝ)
  yp : 0 < (Y:ℝ)
  small : 2*((X:ℝ)-lo a) ≤ Y
  range : (Y:ℝ) ≤ x ∧ x ≤ X
  before : T a p < x
  after : x < T a (p+1)

theorem ordered (a : ℕ) : StrictMono (T a) :=
  fun _ _ h => mul_lt_mul_of_pos_left (root_mono a h) (by norm_num)
theorem gPi (a i j : ℕ) (h : i ≤ j) : ((j:ℝ)-i)*g ≤ T a j-T a i := pi_space _ _ _ h
namespace Frame
variable (F : Frame a b p X Y x)
include F

theorem xp : 0<x := F.yp.trans_le F.range.1
theorem Xp : 0<(X:ℝ) := F.xp.trans_le F.range.2
theorem base : (lo a:ℝ) ≤ T a 0 := F.eq ▸ F.low 0 (by decide)
theorem dist (hi : i ≤ p) : 0 < d a x i := sub_pos.mpr (((ordered a).monotone hi).trans_lt F.before)
theorem radius (hi : i ≤ p) : d a x i ≤ r a X i := by
  have hl := F.low i (by have := F.cnt;omega)
  rw [r,Nat.cast_sub (by exact_mod_cast hl.trans ((((ordered a).monotone hi).trans F.before.le).trans F.range.2))]
  exact sub_le_sub F.range.2 hl
theorem rp (hi : i ≤ p) : 0<(r a X i:ℝ) := (F.dist hi).trans_le (F.radius hi)
theorem size (hi : i ≤ p) : 2*(r a X i:ℝ) ≤ Y := by
  have hl := F.low i (by have := F.cnt;omega)
  have hr := F.inc i (by have := F.cnt;omega)
  rw [r,Nat.cast_sub (by exact_mod_cast hl.trans ((((ordered a).monotone hi).trans F.before.le).trans F.range.2))]
  linarith [F.small,show (lo a:ℝ) ≤ lower a i by exact_mod_cast hr]
theorem sep (hij : i ≤ j) (hj : j ≤ p) :
    ((j:ℝ)-i)*gap a X ≤ d a x i-d a x j := by
  have h := uniform_space hij ((((ordered a).monotone hj).trans F.before.le).trans F.range.2)
  unfold d;linarith
theorem ep (j : ℕ) : 0 < e a p x j :=
  sub_pos.mpr (F.after.trans_le ((ordered a).monotone (Nat.le_add_right _ _)))
theorem wp (hj : j ≤ Audit.l b) : (w a X p j:ℝ) ≤ e a p x j := by
  rw [w,Nat.cast_max]
  apply max_le
  · have h := pi_space a (p+1) (p+1+j) (by omega)
    push_cast at h ⊢
    unfold e;linarith [F.after]
  by_cases he : X ≤ lower a (p+1+j)
  · rw [Nat.cast_sub he]
    exact sub_le_sub (F.low _ (by have := F.cnt;omega)) F.range.2
  rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero]
  exact (F.ep _).le
theorem cp : (0:ℝ)<cut a b X p := by
  have hk : 0<Audit.l b := by have := F.big;unfold Audit.l;omega
  unfold cut w
  exact_mod_cast lt_of_lt_of_le (Nat.mul_pos (show 0<g by decide) hk) (le_max_left _ (lower a (p+1+Audit.l b)-X))
theorem fw (j : ℕ) :
    (cut a b X p:ℝ)+g*j ≤ T a (p+1+(Audit.l b+j))-x := by
  have h := pi_space a (p+1+Audit.l b) (p+1+(Audit.l b+j)) (by omega)
  have h1 := F.wp (le_refl (Audit.l b))
  unfold e at h1
  unfold cut;push_cast at h;linarith
theorem bw (j : ℕ) : (Back a Y:ℝ)+g*j ≤ T a j+x := by
  rw [Back,Nat.cast_add]
  have h := pi_space a 0 j (by omega)
  rw [Nat.cast_zero] at h
  linarith [F.base,F.range.1]
end Frame
end CMP9
