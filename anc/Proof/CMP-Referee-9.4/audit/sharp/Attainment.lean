import LimitDone
import Endpoints

/-! The largest rounded numerator over realizable local blocks. -/
open CMP6 CMP7 CMP8 CMP9
noncomputable section
namespace Sharp
set_option maxHeartbeats 2200000

-- The endpoint X/10000 is deliberately excluded as in §9.4.
-- A bracket between consecutive roots is a regular test point.
def Occurs (a b p : ℕ) : Prop :=
  2 ≤ b ∧ b ≤ a ∧ a+b ≤ 160 ∧ fits a b=false ∧
  ∃ x : ℝ, xi (a+b) < x ∧ x < (hi (a+b):ℝ)/10000 ∧ root a p < x ∧ x < root a (p+1)

theorem covered {a b p : ℕ} (h : Occurs a b p) :
    a+b ≤ 152 ∧ p < bound a (hi (a+b)) 21 := by
  obtain ⟨hb,ha,hm,hf,x,_,hu,hl,_⟩ := h
  have hm' : a+b ≤ 152 := by
    by_contra! hh
    have fit := from_runs final_rows hh (by omega)
    have he := from_runs (P:=fun i => fits (a+b-i) i) (a:=2) (k:=(a+b)/2-1) fit hb (by omega)
    simp [hf] at he
  refine ⟨hm',?_⟩
  have hh := from_runs (P:=fun i => pair (a+b-i) i) (a:=2) (k:=(a+b)/2-1)
    (rows_done (a+b) (by omega) hm') hb (by omega)
  simp only [Nat.add_sub_cancel,pair,hf,Bool.false_or,verify,Bool.and_eq_true] at hh
  have hs : scan a b (hi (a+b)) (lo (a+b)) (bound a (hi (a+b)) 21)=true := hh.2
  have hle (j : ℕ) : bound a (hi (a+b)) j ≤ j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [bound];split <;> omega
  have hc := from_runs part0_2 (show 2 ≤ a by omega) (by omega)
  have ht := hle 21
  generalize bound a (hi (a+b)) 21 = n at ht hs ⊢
  have hr : hi (a+b) ≤ lower a n := by
    cases n with
    | zero => simpa only [scan,decide_eq_true_eq] using hs
    | succ n => simp only [scan,Bool.and_eq_true,decide_eq_true_eq] at hs;exact hs.1
  have hR : (hi (a+b):ℝ) ≤ lower a n := by exact_mod_cast hr
  have hL := grid_bound (by omega) (by omega) hc (show n≤40 by omega)
  unfold T at hL
  by_contra! hnp
  linarith [((root_mono a).monotone hnp)]

theorem upper {a b p : ℕ} (h : Occurs a b p) : value a b p ≤ cutoff := by
  obtain ⟨hm',hbnd⟩ := covered h
  obtain ⟨hb,ha,_,hf,x,hx,hu,hl,hr⟩ := h
  have hh := from_runs (P:=inner (a+b)) (a:=2) (k:=(a+b)/2-1)
    (checked (a+b) (by omega) hm') hb (by omega)
  simp only [inner,Nat.add_sub_cancel,hf,Bool.false_or] at hh
  have H := from_runs hh (Nat.zero_le p) (by simpa using hbnd)
  simp only [test,decide_eq_true_eq] at H
  rcases H with ⟨rfl,rfl,rfl⟩|h
  · have := Referee.actual_block_six hx.le hu.le hl hr
    omega
  exact h

theorem attain : Occurs 7 7 2 := by
  have hh := (bracket10000 14 (by decide) (by decide)).2
  obtain ⟨x,hx,hu⟩ := exists_between
    (show xi 14 < (hi 14:ℝ)/10000 by linarith)
  exact ⟨by decide,by decide,by decide,by decide +kernel,x,hx,hu,
    Referee.order_fourteen.1.trans hx,hu.trans Referee.order_fourteen.2⟩

theorem maximum :
    IsGreatest {v : ℕ | ∃ a b p, Occurs a b p ∧ v = value a b p}
      989027444217645939639200 := by
  refine ⟨⟨7,7,2,attain,Referee.six_scores.2.2.symm⟩,?_⟩
  rintro _ ⟨a,b,p,h,rfl⟩
  exact upper h
end Sharp
