import BoxCheb
open CMP6 CMP7 CMP8 Real Finset
open scoped RealInnerProductSpace
noncomputable section
namespace CMP9
set_option maxHeartbeats 1800000
variable {a b p i j X Y : ℕ} {x : ℝ}

def leftP (a p : ℕ) (x : ℝ) (i : ℕ) (s : ℝ) :=
  ∏ j ∈ range p, (s-neg a x (Audit.omitAt i j))/(neg a x i-neg a x (Audit.omitAt i j))
def rightP (a b p : ℕ) (x : ℝ) (i : ℕ) (s : ℝ) :=
  ∏ j ∈ range (Audit.l b), (pos a p x j-s)/(pos a p x j-neg a x i)
def Q (a b p X : ℕ) (x : ℝ) (i : ℕ) (s : ℝ) :=
  leftP a p x i s * rightP a b p x i s *
    (Audit.C (Audit.χ x (cut a b X p) s) (b-1-p-Audit.l b) /
     Audit.C (Audit.χ x (cut a b X p) (neg a x i)) (b-1-p-Audit.l b))

theorem canceled (hj : j < Audit.l b) : Q a b p X x i (pos a p x j)=0 := by
  have h : rightP a b p x i (pos a p x j)=0 := by
    apply prod_eq_zero (mem_range.mpr hj)
    simp
  rw [Q,h,mul_zero,zero_mul]

theorem off (hi : i ≤ p) (hj : j ≤ p) (hne : i ≠ j) : Q a b p X x i (neg a x j)=0 := by
  obtain ⟨k,hk,he⟩ : ∃ k < p, Audit.omitAt i k=j := by
    by_cases h : j < i
    · exact ⟨j,by omega,if_pos h⟩
    exact ⟨j-1,by omega,by unfold Audit.omitAt;split <;> omega⟩
  have hz : leftP a p x i (neg a x j)=0 := by
    apply prod_eq_zero (mem_range.mpr hk)
    simp [he]
  rw [Q,hz,zero_mul,zero_mul]

namespace Frame
variable (F : Frame a b p X Y x)
include F

theorem diag (hi : i ≤ p) : Q a b p X x i (neg a x i)=1 := by
  have hl : leftP a p x i (neg a x i)=1 := by
    apply prod_eq_one
    intro j hj
    have hj' := mem_range.mp hj
    have h : Audit.omitAt i j ≤ p ∧ i ≠ Audit.omitAt i j := by unfold Audit.omitAt;split <;> omega
    exact div_self (sub_ne_zero.mpr (F.neg_ne hi h.1 h.2))
  have hr : rightP a b p x i (neg a x i)=1 := by
    apply prod_eq_one
    intro j _
    exact div_self (sub_ne_zero.mpr (ne_of_gt ((F.below hi).trans (F.above j))))
  obtain ⟨hu,hv⟩ := F.arg_lower hi
  have ht := (Audit.growth _ _ (hu.trans hv) le_rfl (b-1-p-Audit.l b)).1
  rw [Q,hl,hr,div_self (zero_lt_one.trans_le ht).ne',one_mul,one_mul]

theorem interpolation (z : Fin (p+1) → ℝ) (k : Fin (p+1)) :
    (∑ i : Fin (p+1), Q a b p X x i (neg a x k)*z i)=z k := by
  rw [sum_eq_single k]
  · rw [F.diag (by omega),one_mul]
  · intro i _ hi
    rw [off (by omega) (by omega) (by omega),zero_mul]
  simp

open CMP6.Poly
theorem polynomial (i : ℕ) : Fits (b-1) (Q a b p X x i) := by
  have hl : Fits p (leftP a p x i) := by
    apply prod_linear (fun j s => (s-neg a x (Audit.omitAt i j))/
      (neg a x i-neg a x (Audit.omitAt i j)))
    intro j
    exact (identity.minus (constant 1 _)).div _
  have hr : Fits (Audit.l b) (rightP a b p x i) := by
    apply prod_linear (fun j s => (pos a p x j-s)/(pos a p x j-neg a x i))
    intro j
    exact ((constant 1 _).minus identity).div _
  exact ((hl.times hr).times ((cheb _ _ (b-1-p-Audit.l b)).div _)).widen
    (by have := F.dim;omega)

theorem column_bound (hi : i ≤ p) {s : ℝ} (hs : Survives a b p X x s) :
    |Q a b p X x i s| ≤ (column a b X Y p i).val := by
  rw [Q,abs_mul,abs_mul,column,Fr.map_mul,Fr.map_mul]
  apply mul_le_mul _ (F.cheb_box hi _ hs) (abs_nonneg _) (mul_nonneg (Fr.nonneg _) (Fr.nonneg _))
  apply mul_le_mul _ _ (abs_nonneg _) (Fr.nonneg _)
  · rw [leftP,Finset.abs_prod,eval_many]
    apply prod_le_prod (fun _ _ => abs_nonneg _)
    intro j hj
    have hj' := mem_range.mp hj
    have h : Audit.omitAt i j ≤ p ∧ i ≠ Audit.omitAt i j := by unfold Audit.omitAt;split <;> omega
    exact F.negative_box hi h.1 h.2 hs
  rw [rightP,Finset.abs_prod,eval_many]
  exact prod_le_prod (fun _ _ => abs_nonneg _) (fun j hj => F.positive_box hi (mem_range.mp hj) hs)
end Frame
end CMP9
