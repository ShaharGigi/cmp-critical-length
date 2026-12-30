import BoxCompression
import TableDone
import ClassicalCMP
open CMP6 CMP7 CMP8 Real Finset
open scoped RealInnerProductSpace
noncomputable section
namespace CMP9
set_option maxHeartbeats 1800000
variable {a b p i j X Y : ℕ} {x : ℝ}

theorem grid_increasing (h : gridOK a=true) (hi : i ≤ 40) : lo a ≤ lower a i := by
  simp only [gridOK,Bool.and_eq_true,decide_eq_true_eq] at h
  induction i with
  | zero => exact h.1.2.ge
  | succ i ih =>
    have ht := from_runs h.2 (Nat.zero_le i) (by omega)
    simp only [stepOK,Bool.and_eq_true,decide_eq_true_eq] at ht
    exact (ih (by omega)).trans ht.1.le

theorem checked_tail (hb : 2 ≤ b) (ha : b ≤ a) (hm : a+b ≤ 152)
    (h : verify a b=true) : ∃ y, xi (a+b) ≤ y ∧ TailPositive a b y := by
  have hc := from_runs part0_2 (show 2 ≤ a by omega) (by omega)
  have hr := bracket10000 (a+b) (by omega) (by omega)
  obtain ⟨y,hy,hU,reg⟩ := regular_above a (first (a+b)).1.1
    (show xi (a+b)<(hi (a+b):ℝ)/10000 by linarith [hr.2])
  obtain ⟨p,hp,hn⟩ := between_roots a y ((xi_mono (by omega : a<a+b)).trans hy) reg
  have h0 : T a p<10000*y := by unfold T;linarith
  have h1 : 10000*y ≤ (hi (a+b):ℝ) := by linarith
  have ht := fromScan h hc (by omega) (by omega) (h0.trans_le h1)
  have hb' := ht
  simp only [block,decide_eq_true_eq] at hb'
  have hg := hc
  simp only [gridOK,Bool.and_eq_true,decide_eq_true_eq] at hg
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at h
  have hz : 2*((hi (a+b):ℝ)-lo a) ≤ lo (a+b) := by
    have h2 : 2*(hi (a+b):ℝ) ≤ lo (a+b)+2*(lo a:ℝ) := by
      exact_mod_cast (show 2*hi (a+b) ≤ lo (a+b)+2*lo a by omega)
    linarith
  have F : Frame a b p (hi (a+b)) (lo (a+b)) (10000*y) := {
    big := hb
    dim := hb'.1
    cnt := hb'.2.1
    low := fun i hi => grid_bound (by omega) (by omega) hc hi
    inc := fun i hi => grid_increasing hc hi
    eq := hg.1.2
    tp := by exact_mod_cast hg.1.1
    yp := by exact_mod_cast h.1.1
    small := hz
    range := ⟨by linarith [hr.1],h1⟩
    before := h0
    after := by unfold T;linarith }
  exact ⟨y,hy.le,by simpa using F.tail ht⟩

theorem remaining : Remaining := by
  intro a b hb ha hm hf
  have hh := from_runs (P:=fun i => pair (a+b-i) i) (a:=2) (k:=(a+b)/2-1)
    (rows_done (a+b) (by omega) hm) hb (by omega)
  simp only [Nat.add_sub_cancel,pair,hf,Bool.false_or] at hh
  exact checked_tail hb ha hm hh

theorem all_admissible (m : ℕ) : Admissible m := from_remaining remaining m
theorem small : SmallOrders := fun a b hb ha _ => all_admissible (a+b) a b rfl hb ha
theorem all_mixed (hb : 1 ≤ b) (ha : b ≤ a) (hx : 0<x) (hu : x ≤ xi (a+b)) :
    (mixed a b x).det ≠ 0 := all_mixed_of_small small hb ha hx hu
theorem all_hermite (hb : 1 ≤ b) (ha : b ≤ a) (hx : 0<x) (hu : x ≤ xi (a+b)) :
    Free (a+b+1) (2*a+1) (2*b+1) x := mixed_all small hb ha hx hu
theorem cmp_all (m : ℕ) : Conclusion m := cmp_reduction remaining m
theorem critical_length (m : ℕ) :
    IsLeast {t : ℝ | 0<t ∧ besselJ m t=0} (lengthCMP m) ∧
    ∀ L : ℝ, GoodLength m L ↔ 0<L ∧ L<lengthCMP m := cmp_all m
end CMP9
