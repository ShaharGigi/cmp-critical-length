import TightData
import Imports
import Mathlib.Tactic.LinearCombination
/- The real argument of CMP8.IntegerShooting, with its precise hypotheses
   from FirstRoots and RootOrder as fields. The tests are the same ones
   compiled for the standalone finite certificate. -/
open Filter Topology CMP8
noncomputable section
namespace FiniteShoot
set_option maxHeartbeats 1500000
def D (n : Nat) := 2*(n:ℝ)+3

structure Model where
  xi : Nat → ℝ
  y : Nat → Nat → ℝ
  pos (n : Nat) : 0 < xi n
  y0 (n : Nat) : y n 0 = 0
  yp (n i : Nat) : 0 < y n (i+1)
  ylim (n : Nat) : Tendsto (y n) atTop (𝓝 0)
  yrec (n i : Nat) : y n i+y n (i+2)=(D n+2*i)/xi n*y n (i+1)

variable (A : Model)
def crossRow (n i u v : Nat) := (v:ℝ)*A.y n i-(u:ℝ)*A.y n (i+1)
theorem cross_diff (n i u v w : Nat) :
    crossRow A n (i+1) v w-crossRow A n i u v =
      ((u:ℝ)+w-(D n+2*i)*v/A.xi n)*A.y n (i+1) := by
  unfold crossRow
  rw [show (D n+2*i)*(v:ℝ)/A.xi n=(D n+2*i)/A.xi n*v by ring]
  linear_combination -(v:ℝ)*A.yrec n i

theorem tail_drop (n i : Nat) (h : 2*A.xi n ≤ D n+2*i) : A.y n (i+1) ≤ A.y n i := by
  have hd (j : Nat) (hj : i ≤ j) :
      A.y n (j+1)-A.y n j ≤ A.y n (j+2)-A.y n (j+1) := by
    have ht : 2 ≤ (D n+2*j)/A.xi n := by
      rw [le_div_iff₀ (A.pos n)]
      linarith [show (i:ℝ) ≤ j by exact_mod_cast hj]
    linarith [A.yrec n j,mul_le_mul_of_nonneg_right ht (A.yp n j).le]
  have hm (j : Nat) (hj : i ≤ j) :
      A.y n (i+1)-A.y n i ≤ A.y n (j+1)-A.y n j := by
    induction j,hj using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih => exact ih.trans (hd j hj)
  have hl : Tendsto (fun j => A.y n (j+1)-A.y n j) atTop (𝓝 (0:ℝ)) := by
    simpa only [Function.comp_def,Pi.sub_apply,sub_zero] using
      (((A.ylim n).comp (tendsto_add_atTop_nat 1)).sub (A.ylim n))
  exact sub_nonpos.mp (le_of_tendsto_of_tendsto tendsto_const_nhds hl
    ((eventually_ge_atTop i).mono hm))

theorem up_sign (n t i u v : Nat) (L : List Nat) (ht : (t:ℝ) ≤ 10000*A.xi n)
    (h : upperRows t (2*n+3+2*i) u v L=true) : crossRow A n i u v < 0 := by
  induction L generalizing i u v with
  | nil =>
    simp only [upperRows,decide_eq_true_eq] at h
    rw [crossRow,h.2,Nat.cast_zero,zero_mul]
    exact sub_neg.mpr (mul_pos (by exact_mod_cast h.1) (A.yp n i))
  | cons w L ih =>
    simp only [upperRows,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [show 2*n+3+2*i+2=2*n+3+2*(i+1) by omega] at h
    refine lt_of_le_of_lt (sub_nonneg.mp ?_) (ih _ _ _ h.2)
    rw [cross_diff]
    refine mul_nonneg (sub_nonneg.mpr ?_) (A.yp _ _).le
    rw [div_le_iff₀ (A.pos n)]
    have h1 : 10000*(D n+2*i)*v ≤ (t:ℝ)*(u+w) := by unfold D;exact_mod_cast h.1
    linarith [mul_le_mul_of_nonneg_right ht (by positivity : (0:ℝ) ≤ u+w)]

theorem lo_sign (n t i u v : Nat) (L : List Nat) (ht : 10000*A.xi n ≤ (t:ℝ))
    (h : lowerRows t (2*n+3+2*i) u v L=true) : 0 ≤ crossRow A n i u v := by
  induction L generalizing i u v with
  | nil =>
    simp only [lowerRows,decide_eq_true_eq] at h
    have he : 2*(t:ℝ) ≤ 10000*(D n+2*i) := by unfold D;exact_mod_cast h.2
    rw [crossRow,h.1,←mul_sub]
    exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (tail_drop A _ _ (by linarith)))
  | cons w L ih =>
    simp only [lowerRows,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [show 2*n+3+2*i+2=2*n+3+2*(i+1) by omega] at h
    refine le_trans (ih _ _ _ h.2) (sub_nonpos.mp ?_)
    rw [cross_diff]
    refine mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ?_) (A.yp _ _).le
    rw [le_div_iff₀ (A.pos n)]
    have h1 : (t:ℝ)*(u+w) ≤ 10000*(D n+2*i)*v := by unfold D;exact_mod_cast h.1
    linarith [mul_le_mul_of_nonneg_right ht (by positivity : (0:ℝ) ≤ u+w)]
theorem upper_bound {n t : Nat} (h : upperCheck n t=true) : 10000*A.xi n < (t:ℝ) := by
  by_contra! ht
  unfold upperCheck at h
  split at h
  · rename_i u v L _
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    have hz := up_sign A n t 0 u v L ht (by simpa using h.2)
    simp [crossRow,h.1,A.y0] at hz
  contradiction

theorem lower_bound {n t : Nat} (h : lowerCheck n t=true) : (t:ℝ) < 10000*A.xi n := by
  by_contra! ht
  unfold lowerCheck at h
  split at h
  · rename_i u v L _
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    have hz := lo_sign A n t 0 u v L ht (by simpa using h.2)
    rw [crossRow,A.y0,mul_zero] at hz
    exact (not_lt.mpr hz) (sub_neg.mpr (mul_pos (by exact_mod_cast h.1) (A.yp _ _)))
  contradiction

theorem improved (n : Nat) (hn : 2 ≤ n) (hu : n ≤ 160) :
    (TightGrid.center n : ℝ) < 10000*A.xi n ∧
    10000*A.xi n < (TightGrid.center n : ℝ) + 1 := by
  have h := TightGrid.both n hn hu
  refine ⟨lower_bound A h.1, ?_⟩
  simpa only [Nat.cast_add, Nat.cast_one] using upper_bound A h.2

theorem room (n : Nat) (hn : 2 ≤ n) (hu : n ≤ 160) :
    A.xi n + 1/10000 < (CMP8.hi n : ℝ)/10000 := by
  have h := (improved A n hn hu).2
  rw [show hi n = TightGrid.center n + 2 by rfl]
  push_cast
  linarith only [h]
#print axioms improved
#print axioms room
end FiniteShoot
