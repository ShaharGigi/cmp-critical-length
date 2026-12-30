import Trigonometric
open Complex Polynomial CMP6.Fourier CMP7
open scoped ContDiff
noncomputable section
namespace CMP8
set_option maxHeartbeats 1200000

open CMP6 Filter Topology
-- Both checks use nonnegative integers. Each step compares one row.
def upperRows (t d : ℕ) : ℕ → ℕ → List ℕ → Bool
  | u,v,[] => decide (0<u ∧ v=0)
  | u,v,w::L => decide (10000*d*v ≤ t*(u+w)) && upperRows t (d+2) v w L
def lowerRows (t d : ℕ) : ℕ → ℕ → List ℕ → Bool
  | u,v,[] => decide (u=v ∧ 2*t ≤ 10000*d)
  | u,v,w::L => decide (t*(u+w) ≤ 10000*d*v) && lowerRows t (d+2) v w L

def crossRow (n i u v : ℕ) := (v:ℝ)*y n i-(u:ℝ)*y n (i+1)
theorem cross_diff (n i u v w : ℕ) :
    crossRow n (i+1) v w-crossRow n i u v =
      ((u:ℝ)+w-(D n+2*i)*v/xi n)*y n (i+1) := by
  unfold crossRow
  rw [show (D n+2*i)*(v:ℝ)/xi n=(D n+2*i)/xi n*v by ring]
  linear_combination -(v:ℝ)*yrec n i

theorem tail_drop (n i : ℕ) (h : 2*xi n ≤ D n+2*i) : y n (i+1) ≤ y n i := by
  have hd (j : ℕ) (hj : i ≤ j) :
      y n (j+1)-y n j ≤ y n (j+2)-y n (j+1) := by
    have ht : 2 ≤ (D n+2*j)/xi n := by
      rw [le_div_iff₀ (first n).1.1]
      linarith [show (i:ℝ) ≤ j by exact_mod_cast hj]
    linarith [yrec n j,mul_le_mul_of_nonneg_right ht (yp n j).le]
  have hm (j : ℕ) (hj : i ≤ j) :
      y n (i+1)-y n i ≤ y n (j+1)-y n j := by
    induction j,hj using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih => exact ih.trans (hd j hj)
  have hl : Tendsto (fun j => y n (j+1)-y n j) atTop (𝓝 (0:ℝ)) := by
    simpa only [Function.comp_def,Pi.sub_apply,sub_zero] using
      (((ylim n).comp (tendsto_add_atTop_nat 1)).sub (ylim n))
  exact sub_nonpos.mp (le_of_tendsto_of_tendsto tendsto_const_nhds hl
    ((eventually_ge_atTop i).mono hm))

theorem up_sign (n t i u v : ℕ) (L : List ℕ) (ht : (t:ℝ) ≤ 10000*xi n)
    (h : upperRows t (2*n+3+2*i) u v L=true) : crossRow n i u v < 0 := by
  induction L generalizing i u v with
  | nil =>
    simp only [upperRows,decide_eq_true_eq] at h
    rw [crossRow,h.2,Nat.cast_zero,zero_mul]
    exact sub_neg.mpr (mul_pos (by exact_mod_cast h.1) (yp n i))
  | cons w L ih =>
    simp only [upperRows,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [show 2*n+3+2*i+2=2*n+3+2*(i+1) by omega] at h
    refine lt_of_le_of_lt (sub_nonneg.mp ?_) (ih _ _ _ h.2)
    rw [cross_diff]
    refine mul_nonneg (sub_nonneg.mpr ?_) (yp _ _).le
    rw [div_le_iff₀ (first n).1.1]
    have h1 : 10000*(D n+2*i)*v ≤ (t:ℝ)*(u+w) := by unfold D;exact_mod_cast h.1
    linarith [mul_le_mul_of_nonneg_right ht (by positivity : (0:ℝ) ≤ u+w)]

theorem lo_sign (n t i u v : ℕ) (L : List ℕ) (ht : 10000*xi n ≤ (t:ℝ))
    (h : lowerRows t (2*n+3+2*i) u v L=true) : 0 ≤ crossRow n i u v := by
  induction L generalizing i u v with
  | nil =>
    simp only [lowerRows,decide_eq_true_eq] at h
    have he : 2*(t:ℝ) ≤ 10000*(D n+2*i) := by unfold D;exact_mod_cast h.2
    rw [crossRow,h.1,←mul_sub]
    exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (tail_drop _ _ (by linarith)))
  | cons w L ih =>
    simp only [lowerRows,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [show 2*n+3+2*i+2=2*n+3+2*(i+1) by omega] at h
    refine le_trans (ih _ _ _ h.2) (sub_nonpos.mp ?_)
    rw [cross_diff]
    refine mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ?_) (yp _ _).le
    rw [le_div_iff₀ (first n).1.1]
    have h1 : (t:ℝ)*(u+w) ≤ 10000*(D n+2*i)*v := by unfold D;exact_mod_cast h.1
    linarith [mul_le_mul_of_nonneg_right ht (by positivity : (0:ℝ) ≤ u+w)]

-- Search for a suitable list. Its correctness is immaterial to the row tests.
def shoot (d t guard : ℕ) : ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0,u,v,L => u::v::L
  | k+1,u,v,L => shoot d t guard k ((10000*(d+2*k)*u+guard)/t-v) u (v::L)

def upperCheck (n t : ℕ) := match shoot (2*n+3) t (t-1) 30 1000000000 0 [] with
  | u::v::L => decide (u=0) && upperRows t (2*n+3) u v L
  | _ => false
def lowerCheck (n t : ℕ) := match shoot (2*n+3) t 0 30 1000000000 1000000000 [] with
  | u::v::L => decide (0<u) && lowerRows t (2*n+3) u v L
  | _ => false

theorem upper_bound {n t : ℕ} (h : upperCheck n t=true) : 10000*xi n < (t:ℝ) := by
  by_contra! ht
  unfold upperCheck at h
  split at h
  · rename_i u v L _
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    have hz := up_sign n t 0 u v L ht (by simpa using h.2)
    simp [crossRow,h.1,y0] at hz
  contradiction

theorem lower_bound {n t : ℕ} (h : lowerCheck n t=true) : (t:ℝ) < 10000*xi n := by
  by_contra! ht
  unfold lowerCheck at h
  split at h
  · rename_i u v L _
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    have hz := lo_sign n t 0 u v L ht (by simpa using h.2)
    rw [crossRow,y0,mul_zero] at hz
    exact (not_lt.mpr hz) (sub_neg.mpr (mul_pos (by exact_mod_cast h.1) (yp _ _)))
  contradiction
end CMP8
