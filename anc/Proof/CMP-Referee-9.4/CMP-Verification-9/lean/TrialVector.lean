import FirstRoots
open Real CMP6
noncomputable section
namespace CMP7
set_option maxHeartbeats 1100000

-- Both boundary values are zero. This is a finite exact certificate.
def trial (i : ℕ) : ℕ := [0,53,100,137,162,174,174,164,147,125,100,74,48,23,0].getD i 0

theorem rows : ∀ i : Fin 13, 1000*(325+2*i.val)*trial (i.val+1) <
    531*325*(trial i.val+trial (i.val+2)) := by decide

def cap (m : ℕ) : ℝ := 531/500*((m:ℝ)+3/2)
theorem trial_row (m : ℕ) (hm : 161 ≤ m) (i : ℕ) (hi : i < 13) :
    (D m+2*i)*(trial (i+1):ℝ) < cap m*((trial i:ℝ)+trial (i+2)) := by
  have h : 1000*(325+2*(i:ℝ))*trial (i+1) < 531*325*((trial i:ℝ)+trial (i+2)) :=
    by exact_mod_cast (show 1000*(325+2*i)*trial (i+1) < 531*325*(trial i+trial (i+2)) from rows ⟨i,hi⟩)
  have hl : 325 ≤ D m := by
    have : (161:ℝ) ≤ m := by exact_mod_cast hm
    unfold D;linarith
  have hr : 0 ≤ (D m-325)*(i:ℝ)*trial (i+1) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hl) (by positivity)) (by positivity)
  have hh : cap m=531/1000*D m := by unfold cap D;ring
  rw [hh]
  linarith only [mul_lt_mul_of_pos_left h (dp m),hr]

theorem trial_bound (m : ℕ) (hm : 161 ≤ m) : xi m < cap m := by
  by_contra! h
  let w (i : ℕ) := (trial (i+1):ℝ)*y m i-(trial i:ℝ)*y m (i+1)
  have hs (i : ℕ) (hi : i < 13) : w i < w (i+1) := by
    have h1 := (trial_row m hm i hi).trans_le (mul_le_mul_of_nonneg_right h (by positivity))
    have h2 : (D m+2*i)/xi m * trial (i+1) < (trial i:ℝ)+trial (i+2) := by
      rw [div_mul_eq_mul_div,div_lt_iff₀ (root_pos _ _)]
      rwa [mul_comm _ (xi m)]
    have h3 := mul_lt_mul_of_pos_right h2 (yp m i)
    unfold w
    linarith only [h3,congrArg (fun z : ℝ => (trial (i+1):ℝ)*z) (yrec m i)]
  have hn (i : ℕ) (hi : i ≤ 13) : 0 ≤ w i := by
    induction i with
    | zero => simp [w,trial,y0,List.getD]
    | succ i ih => exact (ih (by omega)).trans (hs i (by omega)).le
  have hh := hn 13 le_rfl
  have ht : trial 14=0 := by decide
  have hu : trial 13=23 := by decide
  change 0 ≤ (trial 14:ℝ)*y m 13-(trial 13:ℝ)*y m 14 at hh
  rw [ht,hu] at hh
  norm_num at hh
  linarith [yp m 13]
end CMP7
