import RootBlocks
import TrialVector
import Factors
open Real Set CMP6 Audit
noncomputable section
namespace CMP7
set_option maxHeartbeats 1400000
variable {a b m : ℕ} {x : ℝ}

theorem frequency (hm : 161 ≤ m) (hs : a+b=m) (hab : b ≤ a)
    (hx : 0 < x) (hu : x ≤ cap m) : pot a x ≤ R b^2 := by
  have hm' : (161:ℝ) ≤ m := by exact_mod_cast hm
  have hmb : (a:ℝ)+b=m := by exact_mod_cast hs
  have hba : (b:ℝ) ≤ a := by exact_mod_cast hab
  unfold pot R Audit.v
  split
  · rename_i h
    have h' : (b:ℝ) ≤ 30 := by exact_mod_cast h
    push_cast
    exact CMP.oscillation_small _ _ _ hm' (by linarith) hx hu
  split
  · rename_i h
    have h' : (b:ℝ) ≤ 62 := by exact_mod_cast h
    push_cast
    exact CMP.oscillation_mid _ _ _ hm' (by linarith) hx hu
  push_cast
  exact CMP.oscillation _ _ _ hm' (by linarith) hx hu

-- Selecting a regular test point slightly above the pure root removes
-- any need for a transcendence theorem or a common-zero assumption.
theorem choose_test (hm : 161 ≤ m) (ham : a < m) :
    ∃ x, xi m < x ∧ x < cap m ∧ Regular a x ∧ D a/D m < xi a/x := by
  have h0 : 0 < xi m := root_pos _ _
  have hn : 0 < D a/D m := div_pos (dp _) (dp _)
  have hupper : xi m < xi a/(D a/D m) := by
    rw [lt_div_iff₀ hn,mul_comm]
    exact (lt_div_iff₀ h0).mp (ratio ham)
  obtain ⟨x,hx,hy,hr⟩ := regular_above a h0 (lt_min (trial_bound m hm) hupper)
  obtain ⟨ht,hl⟩ := lt_min_iff.mp hy
  refine ⟨x,hx,ht,hr,?_⟩
  rw [lt_div_iff₀ (h0.trans hx),mul_comm]
  exact (lt_div_iff₀ hn).mp hl

theorem geometry (hm : 161 ≤ m) (hb : 2 ≤ b) (hs : a+b=m) (hab : b ≤ a) :
    ∃ x, xi m < x ∧ x < cap m ∧ ∃ p, Nonempty (Geometry a b p x) := by
  have ham : a < m := by omega
  obtain ⟨x,hx,hu,hr,hd⟩ := choose_test hm ham
  have ht := (xi_mono ham).trans hx
  have hx' : 0 < x := (root_pos _ _).trans ht
  obtain ⟨p,hp,hp'⟩ := between_roots a x ht hr
  have he : (m:ℝ)-b=a := by
    have h : (a:ℝ)+b=m := by exact_mod_cast hs
    linarith
  have hD : ((m:ℝ)-b+3/2)/(m+3/2:ℝ) < xi a/x := by
    rw [he,show ((a:ℝ)+3/2)/(m+3/2:ℝ)=D a/D m by
      unfold D;rw [div_eq_div_iff (by positivity) (by positivity)];ring]
    exact hd
  obtain ⟨_,hg,hrel,hdim⟩ := root_bounds m b hm hb (by omega) x (xi a) hx' ht hu hD
  rw [he,show 4*(a:ℝ)+6=2*D a by unfold D;ring] at hdim
  refine ⟨x,hx,hu,p,⟨{
    big := hb
    positive := hx'
    enum := blocks a b p
    dist := fun i => x-root a i
    delta := fun j => root a (p+1+j)-x
    low := ?_
    high := ?_
    lower := ?_
    upper := ?_
    len := sub_lt_self x (root_pos a 0)
    gap := hg.le
    rel := hrel.le
    dim := hdim.le
    spacing := ?_
    dp0 := ?_
    spacing' := ?_
    after := ?_
    ordered := ?_
    before := ?_ }⟩⟩
  · intro i
    change root a i=x-(x-root a i);ring
  · intro j
    change root a (p+1+j.val)=x+(root a (p+1+j.val)-x);ring
  · intro i hi
    exact sub_pos.mpr (((root_mono a).monotone hi).trans_lt hp)
  · intro i _
    exact sub_le_sub_left ((root_mono a).monotone (Nat.zero_le i)) x
  · intro i j hij hj
    have hi := all_gap a i j hij.le (R b) (rp _) (fun t ht' htj =>
      frequency hm hs hab ht' (htj.trans_le (((root_mono a).monotone hj).trans (hp.trans hu).le)).le)
    linarith
  · intro i _
    exact sub_pos.mpr (hp'.trans_le ((root_mono a).monotone (Nat.le_add_right _ _)))
  · intro i _
    have hi := pi_gap a (p+1) (p+1+i) (by omega)
    push_cast at hi
    linarith
  · intro j
    change π*((l b:ℝ)+j) ≤ root a (p+1+(l b+j))-x
    have hi := pi_gap a (p+1) (p+1+(l b+j)) (by omega)
    push_cast at hi
    linarith
  · intro j i hi
    change root a (p+1+i)-x ≤ root a (p+1+(l b+j))-x
    exact sub_le_sub ((root_mono a).monotone (by omega)) le_rfl
  · intro j
    change -root a j ≤ -(x-(x-root a 0))
    rw [sub_sub_cancel]
    exact neg_le_neg ((root_mono a).monotone (Nat.zero_le j))
end CMP7
