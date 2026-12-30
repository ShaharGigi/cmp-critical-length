import RatioChecks
namespace FiniteCS

/-- Sharp uniform gap for an odd power, allowing either argument to be negative. -/
theorem odd_gap (x y : ℝ) (h : x ≤ y) (b : ℕ) :
    (y-x)^(2*b+1) ≤ 4^b * (y^(2*b+1)-x^(2*b+1)) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have o : Odd (2*b+1) := ⟨b,rfl⟩
    have d : 0 ≤ y^(2*b+1)-x^(2*b+1) := sub_nonneg.mpr (odd_compare _ _ h b)
    have s : 0 ≤ (y+x)*(y^(2*b+1)+x^(2*b+1)) := by
      rcases le_total (-x) y with h'|h'
      · have hh := o.strictMono_pow.monotone h'
        rw [o.neg_pow] at hh
        exact mul_nonneg (by linarith) (by linarith)
      · have hh := o.strictMono_pow.monotone h'
        rw [o.neg_pow] at hh
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    have e := add_nonneg (mul_nonneg (sq_nonneg (y+x)) d)
      (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (sub_nonneg.mpr h)) s)
    rw [show 2*(b+1)+1=2*b+1+2 by omega, pow_add (y-x), pow_add y, pow_add x, pow_succ (4:ℝ)]
    calc
      _ ≤ (4^b * (y^(2*b+1)-x^(2*b+1))) * (y-x)^2 :=
        mul_le_mul_of_nonneg_right ih (sq_nonneg _)
      _ ≤ _ := by
        rw [mul_assoc, mul_assoc (4^b)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith only [e]

#print axioms odd_gap
end FiniteCS
