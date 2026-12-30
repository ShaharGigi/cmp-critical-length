import RootMass
open Audit Real
noncomputable section
namespace CMP6
set_option maxHeartbeats 1200000
variable {a b p : ℕ} {x : ℝ}

-- Distances are unscaled. Delta is only used for the cancelled positive roots.
structure Geometry (a b p : ℕ) (x : ℝ) where
  big : 2 ≤ b
  positive : 0 < x
  enum : (Fin (p+1) ⊕ (Fin (l b) ⊕ (ℕ ⊕ ℕ))) ≃ Roots a
  dist : ℕ → ℝ
  delta : ℕ → ℝ
  low : ∀ i, (enum (.inl i):ℝ)=x-dist i
  high : ∀ j, (enum (.inr (.inl j)):ℝ)=x+delta j
  lower : ∀ i ≤ p, 0 < dist i
  upper : ∀ i ≤ p, dist i ≤ dist 0
  len : dist 0 < x
  gap : dist 0 ≤ π*g b
  rel : dist 0 ≤ sig b*x
  dim : dist 0 ≤ sig b*(2*D a)
  spacing : ∀ i j, i < j → j ≤ p → ((j:ℝ)-i)*π ≤ R b*(dist i-dist j)
  dp0 : ∀ i < l b, 0 < delta i
  spacing' : ∀ i < l b, π*i ≤ delta i
  after : ∀ j : ℕ, π*((l b:ℝ)+j) ≤ (enum (.inr (.inr (.inl j))):ℝ)-x
  ordered : ∀ j : ℕ, ∀ i < l b, delta i ≤ (enum (.inr (.inr (.inl j))):ℝ)-x
  before : ∀ j : ℕ, (enum (.inr (.inr (.inr j))):ℝ) ≤ -(x-dist 0)

namespace Geometry
variable (Gm : Geometry a b p x)

def node := scaled Gm.big x Gm.positive Gm.dist Gm.delta Gm.lower Gm.gap Gm.rel
  Gm.spacing Gm.dp0 Gm.spacing'
def fw (j : ℕ) := Gm.enum (.inr (.inr (.inl j)))
def bw (j : ℕ) := Gm.enum (.inr (.inr (.inr j)))
theorem far (j : ℕ) : 0 < (Gm.fw j:ℝ)-x := by
  have hb := Gm.big
  have hl : 0 < l b := by unfold l;omega
  exact (mul_pos pi_pos (by positivity : 0 < (l b:ℝ)+j)).trans_le (Gm.after j)
theorem back (j : ℕ) : (Gm.bw j:ℝ) < 0 := (Gm.before j).trans_lt (neg_neg_of_pos (sub_pos.mpr Gm.len))
include Gm in
theorem regular : Regular a x := by
  intro t
  obtain ⟨i,rfl⟩ := Gm.enum.surjective t
  rcases i with i|i
  · rw [Gm.low]; linarith [Gm.lower i (by omega)]
  rcases i with i|i
  · rw [Gm.high];linarith [Gm.dp0 i i.isLt]
  rcases i with j|j
  · exact (sub_pos.mp (Gm.far j)).ne'
  exact ((Gm.back j).trans Gm.positive).ne

theorem z_eq (i : ℕ) (hi : i < l b) : z Gm.node i=1+x/Gm.delta i := by
  change 1+x*R b/π/(Gm.delta i*R b/π)=_
  have hr := rp b
  have hd := Gm.dp0 i hi
  have hp := pi_pos
  field_simp
  ring
theorem win : 1+Gm.node.X/G b = 1+x/(π*l b) := by
  change 1+x*R b/π/(R b*l b)=_
  have hr := rp b
  have hp := pi_pos
  have hb := Gm.big
  have hl : 0 < l b := by unfold l;omega
  field_simp
  ring

theorem neg_eq (i : Fin (p+1)) : s x (Gm.enum (.inl i))=pole Gm.node.X (Gm.node.y i) := by
  rw [pole_eq,Gm.low]
  change (x-Gm.dist i)/(x-Gm.dist i-x) = 1-x*R b/π/(Gm.dist i*R b/π)
  have hr := rp b
  have hp := pi_pos
  have hd := Gm.lower i (by omega)
  rw [show x-Gm.dist i-x = -Gm.dist i by ring,div_neg]
  field_simp
  ring

theorem cancel_eq (j : Fin (l b)) : s x (Gm.enum (.inr (.inl j)))=z Gm.node j := by
  rw [pole_eq,Gm.high,Gm.z_eq j j.isLt,add_sub_cancel_left]
  have ht := Gm.dp0 j j.isLt
  field_simp
  ring

theorem support (j : ℕ ⊕ ℕ) : survives Gm.node (s x (Gm.enum (.inr (.inr j)))) := by
  have hx := Gm.positive
  unfold survives
  rw [Gm.win]
  rcases j with j|j
  · have hp := Gm.far j
    have hh : π*(l b:ℝ) ≤ (Gm.fw j:ℝ)-x :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Nat.cast_nonneg j)) pi_pos.le).trans (Gm.after j)
    have hb := Gm.big
    have hl : 0 < l b := by unfold l;omega
    have ht : 0 < π*(l b:ℝ) := by positivity
    have hq : s x (Gm.fw j)=1+x/((Gm.fw j:ℝ)-x) := by
      rw [pole_eq];field_simp
    change 1/3 ≤ s x (Gm.fw j) ∧ s x (Gm.fw j) ≤ _ ∧ ∀ i < l b, s x (Gm.fw j) ≤ _
    rw [hq]
    refine ⟨by linarith [div_pos hx hp],add_le_add le_rfl (div_le_div_of_nonneg_left hx.le ht hh),?_⟩
    intro i hi
    rw [Gm.z_eq i hi]
    exact add_le_add le_rfl (div_le_div_of_nonneg_left hx.le (Gm.dp0 i hi) (Gm.ordered j i hi))
  have hh : (Gm.bw j:ℝ) ≤ -(x-Gm.dist 0) := Gm.before j
  have hd : Gm.dist 0 ≤ x/2 := by
    linarith [Gm.rel,mul_le_mul_of_nonneg_right (sigbounds b).2 hx.le]
  have ht : (Gm.bw j:ℝ)-x < 0 := by linarith
  have hl : 1/3 ≤ s x (Gm.bw j) := by rw [pole_eq,le_div_iff_of_neg ht];linarith
  have hu : s x (Gm.bw j) ≤ 1 := by rw [pole_eq,div_le_iff_of_neg ht];linarith
  refine ⟨hl,hu.trans (le_add_of_nonneg_right (by positivity)),fun i hi => hu.trans ?_⟩
  rw [Gm.z_eq i hi]
  exact le_add_of_nonneg_right (div_nonneg hx.le (Gm.dp0 _ hi).le)

theorem lower_weight (i : Fin (p+1)) :
    wt x (Gm.enum (.inl i)) ≤ -scale a x (Gm.dist 0) := by
  have ht := Gm.lower i (by omega)
  have hu := Gm.upper i (by omega)
  have hv := sub_pos.mpr Gm.len
  have ha := dp a
  rw [weight_eq,Gm.low,show x-Gm.dist i-x= -Gm.dist i by ring,
    show (-Gm.dist i)^3= -(Gm.dist i)^3 by ring,div_neg,neg_le_neg_iff,scale]
  exact div_le_div₀ (mul_nonneg ha.le (by linarith)) (mul_le_mul_of_nonneg_left (by linarith) ha.le)
    (pow_pos ht _) (pow_le_pow_left₀ ht.le hu _)

def layout : Layout Gm.node a x (ℕ ⊕ ℕ) := by
  have hd := Gm.lower 0 (Nat.zero_le p)
  have ht := Gm.len
  have hb := Gm.big
  have hl : 0 < l b := by unfold l;omega
  have hf (j : ℕ) := forward_mass hb x (Gm.dist 0) hd ht Gm.gap Gm.rel
    ((l b:ℝ)+j) (by positivity) (Gm.fw j) (Gm.after j)
  refine ⟨Gm.regular,Gm.enum,Gm.neg_eq,Gm.cancel_eq,Gm.support,scale a x (Gm.dist 0),
    scale_pos _ _ hd ht,Gm.lower_weight,fun j => wt x (Gm.fw j)/scale a x (Gm.dist 0),
    fun j => (hf j).1,fun j => (hf j).2,?_⟩
  have hf' := (mass b hb (fun j => wt x (Gm.fw j)/scale a x (Gm.dist 0))
    (fun j => (hf j).1) (fun j => (hf j).2) (mirror b) le_rfl).1
  have hi : Function.Injective Gm.bw := fun _ _ he =>
    Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Gm.enum.injective he)))
  have h := reverse_mass hb x _ hd ht Gm.gap Gm.rel Gm.dim Gm.bw hi Gm.back
  rw [Summable.tsum_sum (f:=fun j => wt x (Gm.enum (.inr (.inr j)))/scale a x (Gm.dist 0)) hf' h.1]
  exact add_le_add le_rfl h.2
end Geometry
end CMP6
