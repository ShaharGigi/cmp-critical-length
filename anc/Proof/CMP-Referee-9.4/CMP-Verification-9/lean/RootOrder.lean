import RootGaps
import Geometry
open Real Set Filter Topology CMP6
noncomputable section
namespace CMP7
set_option maxHeartbeats 700000
-- The spectral sum ensures only finitely many nonzero roots below any positive cutoff.
theorem local_fin (n : ℕ) (c : ℝ) (hc : 0 < c) :
    {t : ℝ | 0 < t ∧ sph t n=0 ∧ t ≤ c}.Finite := by
  have hm := (root_rule n).summable.tendsto_cofinite_zero
  have h := eventually_cofinite.mp (hm.eventually (gt_mem_nhds (show 0 < D n/c^2 from
    div_pos (dp _) (by positivity))))
  apply (h.image Subtype.val).subset
  rintro t ⟨ht,h0,hl⟩
  refine ⟨⟨t,ht.ne',h0⟩,?_,rfl⟩
  exact not_lt.mpr (div_le_div_of_nonneg_left (dp _).le (pow_pos ht 2)
    (pow_le_pow_left₀ ht.le hl 2))

theorem next_ex (n : ℕ) (x : ℝ) :
    ∃ z, IsLeast {t : ℝ | x < t ∧ 0 < t ∧ sph t n=0} z := by
  obtain ⟨c,hc,hp,hz⟩ := far_zero n x
  have hf := (local_fin n c hp).inter_of_right (Ioi x)
  obtain ⟨t,ht,hl⟩ := hf.isCompact.exists_isLeast ⟨c,hc,hp,hz,le_rfl⟩
  refine ⟨t,⟨ht.1,ht.2.1,ht.2.2.1⟩,?_⟩
  rintro y ⟨h1,h2,h3⟩
  rcases le_total y c with h|h
  · exact hl ⟨h1,h2,h3,h⟩
  exact ht.2.2.2.trans h

def nextRoot (n : ℕ) (x : ℝ) : ℝ := (next_ex n x).choose
def root (n : ℕ) : ℕ → ℝ
  | 0 => nextRoot n 0
  | i+1 => nextRoot n (root n i)
abbrev xi (n : ℕ) := root n 0
theorem first (n : ℕ) : IsLeast {t : ℝ | 0 < t ∧ sph t n=0} (xi n) := by
  have h := (next_ex n 0).choose_spec
  exact ⟨h.1.2,fun _ ht => h.2 ⟨ht.1,ht⟩⟩
theorem succRoot (n i : ℕ) :
    IsLeast {t : ℝ | root n i < t ∧ 0 < t ∧ sph t n=0} (root n (i+1)) :=
  (next_ex n (root n i)).choose_spec
theorem root_mono (n : ℕ) : StrictMono (root n) :=
  strictMono_nat_of_lt_succ fun i => (succRoot n i).1.1
theorem root_pos (n i : ℕ) : 0 < root n i :=
  (first n).1.1.trans_le ((root_mono n).monotone (Nat.zero_le _))
theorem root_zero (n i : ℕ) : sph (root n i) n=0 := by
  cases i with
  | zero => exact (first n).1.2
  | succ i => exact (succRoot n i).1.2.2

theorem step_gap (n i : ℕ) (r : ℝ) (hr : 0 < r)
    (hpot : ∀ t ∈ Ioo (root n i) (root n (i+1)), pot n t ≤ r^2) :
    π ≤ r*(root n (i+1)-root n i) := by
  apply gap (root_pos n i) (root_mono n (Nat.lt_succ_self _)) (root_zero _ _) (root_zero _ _) _ r hr hpot
  intro t ht h0
  exact (not_le.mpr ht.2) ((succRoot n i).2 ⟨ht.1,(root_pos n i).trans ht.1,h0⟩)

theorem all_gap (n i j : ℕ) (hij : i ≤ j) (r : ℝ) (hr : 0 < r)
    (hpot : ∀ t, 0 < t → t < root n j → pot n t ≤ r^2) :
    ((j:ℝ)-i)*π ≤ r*(root n j-root n i) := by
  induction j,hij using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    have hs := step_gap n j r hr (fun t ht => hpot t ((root_pos n j).trans ht.1) ht.2)
    have hi := ih (fun t h h' => hpot t h (h'.trans ((succRoot n j).1.1)))
    rw [Nat.cast_succ]
    linarith

theorem pi_gap (n i j : ℕ) (hij : i ≤ j) :
    ((j:ℝ)-i)*π ≤ root n j-root n i := by
  have h := all_gap n i j hij 1 zero_lt_one (by
    intro t _ _
    rw [pot,one_pow]
    exact sub_le_self _ (by positivity))
  rwa [one_mul] at h

theorem above (n : ℕ) (c : ℝ) : ∃ i, c < root n i := by
  obtain ⟨i,hi⟩ := exists_nat_gt c
  have h := pi_gap n 0 i (Nat.zero_le i)
  rw [Nat.cast_zero,sub_zero] at h
  exact ⟨i,by nlinarith [root_pos n 0,pi_gt_three,Nat.cast_nonneg (α:=ℝ) i]⟩

theorem covers (n : ℕ) (t : ℝ) (ht : 0 < t) (hz : sph t n=0) : ∃ i, root n i=t := by
  let h : ∃ i, t ≤ root n i := (above n t).imp fun _ hx => hx.le
  refine ⟨Nat.find h,le_antisymm ?_ (Nat.find_spec h)⟩
  cases he : Nat.find h with
  | zero => exact (first n).2 ⟨ht,hz⟩
  | succ i =>
    have ha := Nat.find_min h (show i < Nat.find h by omega)
    exact (succRoot n i).2 ⟨lt_of_not_ge ha,ht,hz⟩
end CMP7
