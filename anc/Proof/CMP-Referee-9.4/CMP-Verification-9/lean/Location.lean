import BoxMass
open CMP6 CMP7 CMP8 Real Finset
open scoped RealInnerProductSpace
noncomputable section
namespace CMP9
set_option maxHeartbeats 1800000
variable {a b p i j X Y : ℕ} {x : ℝ}

def point (a b p : ℕ) (x : ℝ) (j : ℕ ⊕ ℕ) := s (x/10000) (tailRoot a b p j)
namespace Frame
variable (F : Frame a b p X Y x)
include F

theorem s_neg (hi : i ≤ p) : s (x/10000) (posRoot a i) = neg a x i := by
  rw [pole_eq,neg,d,T]
  change root a i/(root a i-x/10000)=_
  have hh := F.dist hi
  unfold d T at hh
  have h1 : root a i-x/10000 ≠ 0 := by linarith
  rw [div_eq_iff h1]
  field_simp
  ring

theorem s_pos (j : ℕ) : s (x/10000) (posRoot a (p+1+j))=pos a p x j := by
  rw [pole_eq,pos,e,T]
  change root a (p+1+j)/(root a (p+1+j)-x/10000)=_
  have hh := F.ep j
  unfold e T at hh
  have h1 : root a (p+1+j)-x/10000 ≠ 0 := by linarith
  rw [div_eq_iff h1]
  field_simp
  ring

theorem support (k : ℕ ⊕ ℕ) : Survives a b p X x (point a b p x k) := by
  have hx := F.xp
  have hc := F.cp
  rcases k with j|j
  · change Survives a b p X x (s (x/10000) (posRoot a (p+1+(Audit.l b+j))))
    rw [F.s_pos]
    have ht := F.ep (Audit.l b+j)
    have h : (cut a b X p:ℝ) ≤ e a p x (Audit.l b+j) :=
      (le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ g*j)).trans (F.fw j)
    refine ⟨?_,add_le_add le_rfl (div_le_div_of_nonneg_left hx.le hc h),?_⟩
    · unfold pos
      linarith [div_pos hx ht]
    intro i hi
    exact add_le_add le_rfl (div_le_div_of_nonneg_left hx.le (F.ep i)
      (sub_le_sub ((ordered a).monotone (by omega)) le_rfl))
  change Survives a b p X x (s (x/10000) (backward a j))
  rw [pole_eq]
  change Survives a b p X x ((-root a j)/(-root a j-x/10000))
  have ht : x ≤ 2*T a j := by
    linarith [F.base,F.small,F.range.1,F.range.2,(ordered a).monotone (Nat.zero_le j)]
  unfold T at ht
  have hn : -root a j-x/10000 < 0 := by linarith [root_pos a j]
  have hu : (-root a j)/(-root a j-x/10000) ≤ 1 := by rw [div_le_iff_of_neg hn];linarith
  refine ⟨(le_div_iff_of_neg hn).mpr (by linarith),hu.trans (le_add_of_nonneg_right (by positivity)),?_⟩
  intro i _
  exact hu.trans (le_add_of_nonneg_right (div_nonneg hx.le (F.ep i).le))

theorem regular : Regular a (x/10000) := by
  intro t he
  have h : s (x/10000) t = 0 := by rw [pole_eq,he,sub_self,div_zero]
  obtain ⟨k,rfl⟩ := (blocks a b p).surjective t
  rcases k with i|h1
  · change s (x/10000) (posRoot a i)=0 at h
    rw [F.s_neg (by omega)] at h
    exact (F.below (i:=i) (by omega)).ne h
  rcases h1 with j|k
  · change s (x/10000) (posRoot a (p+1+j))=0 at h
    rw [F.s_pos] at h
    exact (F.above j).ne' h
  have heq : (blocks a b p) (.inr (.inr k))=tailRoot a b p k := by cases k <;> rfl
  rw [heq] at h
  change point a b p x k = 0 at h
  linarith [(F.support k).1]
end Frame
end CMP9
