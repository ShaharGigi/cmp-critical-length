import BoxMass
import BoxCardinal
open CMP6 CMP7 CMP8 Real Finset
open scoped RealInnerProductSpace
noncomputable section
namespace CMP9
set_option maxHeartbeats 350000
variable {a b p i j X Y : ℕ} {x : ℝ}

namespace Frame
variable (F : Frame a b p X Y x)
include F

theorem forward_est (j : ℕ) :
    0 ≤ μ a b p X x (.inl j) ∧
    μ a b p X x (.inl j) ≤ Z a X*X/((cut a b X p:ℝ)+g*j)^3+
      Z a X/((cut a b X p:ℝ)+g*j)^2 := by
  let t := T a (p+1+(Audit.l b+j))
  have h := F.fw j
  have hx := F.xp
  have hc := F.cp
  have hz := F.zp
  have hp : 0 < (cut a b X p:ℝ)+g*j := by positivity
  have ht : 0<t-x := hp.trans_le h
  rw [μ,normalized]
  change 0 ≤ Z a X*(t/(t-x)^3) ∧ Z a X*(t/(t-x)^3) ≤ _
  rw [show Z a X*(t/(t-x)^3)=Z a X*x/(t-x)^3+Z a X/(t-x)^2 by field_simp;ring]
  have hu := F.Xp
  exact ⟨by positivity,add_le_add (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left F.range.2 hz.le)
    (pow_pos hp _) (pow_le_pow_left₀ hp.le h _))
    (div_le_div_of_nonneg_left hz.le (pow_pos hp _) (pow_le_pow_left₀ hp.le h _))⟩

theorem bp : 0 < (Back a Y:ℝ) := by rw [Back,Nat.cast_add]; exact add_pos F.tp F.yp
theorem backward_est (j : ℕ) :
    0 ≤ μ a b p X x (.inr j) ∧
    μ a b p X x (.inr j) ≤ 0/((Back a Y:ℝ)+g*j)^3+Z a X/((Back a Y:ℝ)+g*j)^2 := by
  have h := F.bw j
  have hx := F.xp
  have hc := F.bp
  have hz := F.zp
  have hp : 0 < (Back a Y:ℝ)+g*j := by positivity
  have ht := hp.trans_le h
  have hu : 0<T a j := F.tp.trans_le (F.base.trans ((ordered a).monotone (Nat.zero_le _)))
  rw [μ,normalized]
  change 0 ≤ Z a X*(10000*(-root a j)/(10000*(-root a j)-x)^3) ∧
    Z a X*(10000*(-root a j)/(10000*(-root a j)-x)^3) ≤ _
  rw [mul_neg,←show T a j=10000*root a j from rfl,neg_sub_left,neg_pow,zero_div,zero_add]
  rw [show Z a X*(-T a j/((-1:ℝ)^3*(x+T a j)^3))=Z a X*T a j/(T a j+x)^3 by
    norm_num; ring]
  refine ⟨by positivity,le_trans ?_ (div_le_div_of_nonneg_left hz.le (pow_pos hp 2)
    (pow_le_pow_left₀ hp.le h _))⟩
  rw [show (T a j+x)^3=(T a j+x)^2*(T a j+x) by ring,div_mul_eq_div_div]
  rw [div_le_iff₀ ht]
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hx.le) (by positivity)

theorem sum_est :
    Summable (μ a b p X x) ∧ (∑' j, μ a b p X x j) ≤ (massCap X Y (lo a) (cut a b X p):ℝ)/K := by
  have h1 := series (mul_nonneg F.zp.le F.Xp.le) F.zp.le F.cp (fun j => μ a b p X x (.inl j)) F.forward_est
  have h2 := series (le_refl 0) F.zp.le F.bp (fun j => μ a b p X x (.inr j)) F.backward_est
  have h : Summable (μ a b p X x) := Summable.sum _ h1.1 h2.1
  rw [Summable.tsum_sum (f:=μ a b p X x) h1.1 h2.1]
  exact ⟨h,(add_le_add h1.2 h2.2).trans (cost_cap F.cp F.tp (by exact_mod_cast F.tlt.le))⟩

theorem leakage (h : block a b X Y p=true) :
    (∑' j, μ a b p X x j)*(∑ i : Fin (p+1), (column a b X Y p i).val)^2 < 1 := by
  simp only [block,decide_eq_true_eq] at h
  let f := fun i => (column a b X Y p i).cap
  have hv : (∑ i : Fin (p+1), (column a b X Y p i).val) ≤ (addUp f (p+1):ℝ)/K := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (column a b X Y p i).val),eval_sum,sum_div]
    exact sum_le_sum fun i _ => (column a b X Y p i).upper
  have hm : 0 ≤ ∑ i : Fin (p+1), (column a b X Y p i).val :=
    sum_nonneg fun _ _ => Fr.nonneg _
  apply lt_of_le_of_lt (mul_le_mul F.sum_est.2 (pow_le_pow_left₀ hm hv 2)
    (sq_nonneg _) (by positivity))
  rw [div_pow,div_mul_div_comm,div_lt_one (by have := Kpos; positivity),←pow_succ']
  exact_mod_cast h.2.2
end Frame
end CMP9
