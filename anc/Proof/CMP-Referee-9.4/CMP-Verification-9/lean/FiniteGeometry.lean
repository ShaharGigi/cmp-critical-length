import RootTable
open Complex Polynomial CMP6.Fourier CMP7
open scoped ContDiff
noncomputable section
namespace CMP8
set_option maxHeartbeats 1200000

open Audit CMP6 Real
variable {a b : ℕ} {x : ℝ}

theorem make_geometry (hb : 2 ≤ b) (hx' : 0<x) (ht : xi a < x) (hr : Regular a x)
    (hg : x-xi a ≤ π*g b) (hrel : x-xi a ≤ sig b*x)
    (hdim : x-xi a ≤ sig b*(2*D a))
    (hfreq : ∀ t, 0<t → t<x → pot a t ≤ R b^2) :
    ∃ p, Nonempty (Geometry a b p x) := by
  obtain ⟨p,hp,hp'⟩ := between_roots a x ht hr
  refine ⟨p,⟨{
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
    gap := hg
    rel := hrel
    dim := hdim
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
      hfreq t ht' (htj.trans_le (((root_mono a).monotone hj).trans hp.le)))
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


theorem fitted (hb : 2 ≤ b) (ha : b ≤ a) (hm : a+b ≤ 160) (h : fits a b=true) :
    ∃ x, xi (a+b) ≤ x ∧ TailPositive a b x := by
  have hu := (bracket10000 (a+b) (by omega) hm).2
  have hl := (bracket10000 a (by omega) (by omega)).1
  obtain ⟨x,hx,hxu,hr⟩ := regular_above a (first (a+b)).1.1
    (show xi (a+b)<(hi (a+b):ℝ)/10000 by linarith)
  have ht : xi a<x := (xi_mono (by omega : a<a+b)).trans hx
  have hx' : 0<x := (first a).1.1.trans ht
  have hle : lo a ≤ hi (a+b) := by
    exact_mod_cast (show (lo a:ℝ) ≤ hi (a+b) by linarith)
  simp only [fits,decide_eq_true_eq] at h
  obtain ⟨h1,h2,h3,h4⟩ := h
  have hg : x-xi a ≤ π*g b := by
    have hs : (50:ℝ)*↑(hi (a+b)-lo a) ≤ 31415*17*(b:ℝ) := by exact_mod_cast h1
    rw [Nat.cast_sub hle] at hs
    unfold g u
    push_cast
    linarith [mul_le_mul_of_nonneg_right pi_gt_d4.le (Nat.cast_nonneg (α:=ℝ) b)]
  have hrel : x-xi a ≤ sig b*x ∧ x-xi a ≤ sig b*(2*D a) := by
    have hs : (mult b:ℝ)*↑(hi (a+b)-lo a) ≤ hi (a+b) := by exact_mod_cast h2
    have hd : (mult b:ℝ)*↑(hi (a+b)-lo a) ≤ 2*(2*(a:ℝ)+3)*10000 := by exact_mod_cast h3
    rw [Nat.cast_sub hle] at hs hd
    unfold sig D
    by_cases hbb : b≤10
    · norm_num [mult,hbb] at hs hd ⊢
      constructor <;> linarith
    norm_num [mult,hbb] at hs hd ⊢
    constructor <;> linarith
  have hf (t : ℝ) (h0 : 0<t) (htx : t<x) : pot a t ≤ R b^2 := by
    have hd : (10000:ℝ)*(hi (a+b):ℝ)^2 ≤ (Audit.v b:ℝ)^2*(hi (a+b):ℝ)^2+
        10000*a*((a:ℝ)+1)*10000^2 := by exact_mod_cast h4
    have hs : (10000*t)^2 ≤ (hi (a+b):ℝ)^2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have hv : (Audit.v b:ℝ) ≤ 100 := by
      exact_mod_cast (show Audit.v b ≤ 100 by unfold Audit.v;split_ifs <;> decide)
    have hn : 0 ≤ 10000-(Audit.v b:ℝ)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) (Audit.v b)]
    rw [pot,sub_le_comm,le_div_iff₀ (by positivity)]
    unfold R
    linarith [mul_le_mul_of_nonneg_left hs hn]
  obtain ⟨p,⟨G⟩⟩ := make_geometry hb hx' ht hr hg hrel.1 hrel.2 hf
  exact ⟨x,hx.le,fun A hc f hn hf' => compression G.layout A hc f hn (tail_jets A f hf' x)⟩

def Remaining := ∀ a b : ℕ, 2 ≤ b → b ≤ a → a+b ≤ 152 → fits a b=false →
  ∃ x, xi (a+b) ≤ x ∧ TailPositive a b x

theorem range153 (m : ℕ) (hm : 153 ≤ m) : Admissible m := by
  by_cases h : 161 ≤ m
  · exact auto_range m (.inr h)
  intro a b hs hb ha
  subst m
  have h1 := from_runs final_rows hm (by omega)
  have h2 := from_runs (P:=fun j => fits (a+b-j) j) (a:=2) (k:=(a+b)/2-1) h1 hb (by omega)
  simp only [Nat.add_sub_cancel] at h2
  exact fitted hb ha (by omega) h2

theorem from_remaining (H : Remaining) (m : ℕ) : Admissible m := by
  by_cases h : 153 ≤ m
  · exact range153 _ h
  intro a b hs hb ha
  subst m
  cases he : fits a b with
  | true => exact fitted hb ha (by omega) he
  | false => exact H a b hb ha (by omega) he
end CMP8
