import HLClosed
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
open CMP7 CMP8 CMP9 Set
noncomputable section
namespace Scaled
variable {m n : ℕ} {ω x a b : ℝ} {S T : Set ℝ} {g : RF}

def Space (m : ℕ) (ω : ℝ) (f : RF) : Prop :=
  ∃ g, Trig m g ∧ f = fun t => g (ω*t)

def Disconjugate (m : ℕ) (ω : ℝ) (S : Set ℝ) : Prop :=
  ∀ f, Space m ω f → Zeros f S (2*m+2) → f=0

theorem jets_iff (hg : Trig m g) (hw : 0 < ω) :
    jets n x (fun t => g (ω*t)) ↔ jets n (ω*x) g := by
  have h (i : ℕ) := iteratedDeriv_comp_const_mul (n:=i)
    (contDiff_infty.mp (r_smooth (of_trig hg)) i) ω
  simp only [jets,h,mul_eq_zero,pow_ne_zero _ hw.ne',false_or]

theorem push (hg : Trig m g) (hw : 0 < ω) (z : Zeros (fun t => g (ω*t)) S n)
    (hi : ∀ t ∈ S, ω*t ∈ T) : Zeros g T n := by
  induction z generalizing T with
  | nil => exact .nil _
  | @cons S x i r hx hv _ ih =>
    exact .cons (hi x hx) ((jets_iff hg hw).mp hv)
      (ih fun t ht => ⟨hi t ht.1,mul_lt_mul_of_pos_left ht.2 hw⟩)

theorem pull (hg : Trig m g) (hw : 0 < ω) (z : Zeros g T n)
    (hi : ∀ t ∈ T, t/ω ∈ S) : Zeros (fun t => g (ω*t)) S n := by
  induction z generalizing S with
  | nil => exact .nil _
  | @cons T x i r hx hv _ ih =>
    refine .cons (hi x hx) ((jets_iff hg hw).mpr ?_)
      (ih fun t ht => ⟨hi t ht.1,div_lt_div_of_pos_right ht.2 hw⟩)
    rwa [mul_div_cancel₀ _ hw.ne']

theorem dilation (m : ℕ) (hw : 0 < ω) (S : Set ℝ) :
    Disconjugate m ω S ↔ EC m ((fun t => ω*t) '' S) := by
  constructor
  · intro he g hg hz
    have h := he _ ⟨g,hg,rfl⟩ (pull hg hw hz (by
      rintro _ ⟨t,ht,rfl⟩
      simpa [hw.ne'] using ht))
    funext t
    simpa [mul_div_cancel₀ _ hw.ne'] using congrFun h (t/ω)
  · rintro he _ ⟨g,hg,rfl⟩ hz
    have h := he g hg (push hg hw hz fun t ht => ⟨t,ht,rfl⟩)
    rw [h];rfl

theorem criterion (m : ℕ) (hw : 0 < ω) (hS : OrdConnected S) :
    Disconjugate m ω S ↔ ¬ ∃ t, Icc t (t+xi m/ω) ⊆ S := by
  rw [dilation m hw]
  constructor
  · rintro he ⟨t,ht⟩
    have hp : t ≤ t+xi m/ω := le_add_of_nonneg_right (div_pos (first m).1.1 hw).le
    exact no_pair he ⟨t,ht (left_mem_Icc.mpr hp),rfl⟩
      ⟨_,ht (right_mem_Icc.mpr hp),by simp only [mul_add,mul_div_cancel₀ _ hw.ne']⟩
  intro hn
  apply short_set
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
  change ω*b-ω*a < xi m
  apply lt_of_not_ge
  intro h
  have h' : xi m/ω ≤ b-a := (div_le_iff₀ hw).mpr (by linarith)
  exact hn ⟨a,(Icc_subset_Icc le_rfl (show a+xi m/ω ≤ b by linarith)).trans (hS.out ha hb)⟩

theorem closed (m : ℕ) (hw : 0 < ω) (a b : ℝ) :
    Disconjugate m ω (Icc a b) ↔ b-a < xi m/ω := by
  rw [criterion m hw ordConnected_Icc]
  have hp := div_pos (first m).1.1 hw
  constructor
  · intro h
    by_contra! hn
    exact h ⟨a,Icc_subset_Icc le_rfl (by linarith)⟩
  · rintro h ⟨t,ht⟩
    have hle : t ≤ t+xi m/ω := by linarith
    have h1 := (ht (left_mem_Icc.mpr hle)).1
    have h2 := (ht (right_mem_Icc.mpr hle)).2
    linarith

theorem moments (a b : ℕ) (hb : 1 ≤ b) (hw : 0 < ω)
    (hx : |x| ≤ xi (a+2*b)/ω) :
    0 < (Osc.D a (2*b+1) (ω*x)).re ∧ (Osc.D a (2*b+1) (ω*x)).im = 0 := by
  apply Osc.odd_interval a b hb
  rw [abs_mul,abs_of_pos hw,mul_comm]
  exact (le_div_iff₀ hw).mp hx
end Scaled
#print axioms Scaled.criterion
#print axioms Scaled.closed
#print axioms Scaled.moments
namespace Scaled
open Polynomial
variable {m : ℕ} {ω : ℝ} {f : RF}
theorem rescale_degree {p : ℝ[X]} (hp : p.degree < ↑(m+1)) (hw : ω ≠ 0) :
    (p.comp (C ω * X)).degree < ↑(m+1) := by
  by_cases h : p.comp (C ω * X) = 0
  · rw [h,degree_zero]; exact WithBot.bot_lt_coe _
  have h0 : p ≠ 0 := fun he => h (by simp [he])
  rw [← natDegree_lt_iff_degree_lt h,natDegree_comp,natDegree_C_mul_X _ hw,mul_one]
  exact (natDegree_lt_iff_degree_lt h0).mpr hp

theorem polynomials (hw : 0 < ω) :
    Space m ω f ↔ ∃ p q : ℝ[X], p.degree < ↑(m+1) ∧ q.degree < ↑(m+1) ∧
      ∀ t : ℝ, f t = p.eval t * Real.cos (ω*t) + q.eval t * Real.sin (ω*t) := by
  constructor
  · rintro ⟨g,⟨p,q,hp,hq,hg⟩,rfl⟩
    refine ⟨_,_,rescale_degree hp hw.ne',rescale_degree hq hw.ne',fun t => ?_⟩
    simp only [eval_comp,eval_mul,eval_C,eval_X,hg]
  · rintro ⟨p,q,hp,hq,hf⟩
    refine ⟨fun y => f (ω⁻¹*y),⟨_,_,rescale_degree hp (inv_ne_zero hw.ne'),
      rescale_degree hq (inv_ne_zero hw.ne'),fun y => ?_⟩,?_⟩
    · simp only [hf,mul_inv_cancel_left₀ hw.ne',eval_comp,eval_mul,eval_C,eval_X]
    · funext t
      simp [hw.ne']

end Scaled
#print axioms Scaled.polynomials
