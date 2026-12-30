import Expansion
import Mathlib.Tactic.LinearCombination
open Finset Real
noncomputable section
namespace CubicCheck
set_option maxHeartbeats 1200000
variable {I : Type} [Fintype I]

theorem pair_variance (p x : I → ℝ) (hp : ∑ i, p i=1) :
    (∑ i, ∑ j, p i*p j*(x i-x j)^2) =
    2*((∑ i, p i*(x i)^2)-(∑ i, p i*x i)^2) := by
  have eq (i j : I) : p i*p j*(x i-x j)^2 =
      (p i*x i^2)*p j+p i*(p j*x j^2)-2*(p i*x i)*(p j*x j) := by ring
  simp_rw [eq,sum_sub_distrib,sum_add_distrib,←mul_sum,←sum_mul,hp,mul_one,one_mul]
  rw [← Finset.mul_sum]
  ring

-- The sine correction of the shifted phase cancels the first-order change in weights.
theorem cancellation (C S B : ℝ) (h : C^2+S^2=1) :
    C+B*S^2-B*C^2 = C-B*(2*C^2-1) := by
  linear_combination B*h

-- d is the loss of the averaged cosine. Its square root can be absorbed uniformly.
theorem absorb (u h K : ℝ) (hu : u^2 ≤ 1) :
    (1-u^2)^2 + K*h^2*u ≤ 1+ K^2*h^4/4 := by
  nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg u), sq_nonneg (u-K*h^2/2)]

theorem cubic_shift (h B : ℝ) (hh : 1+h ≠ 0) :
    B*h^2/(1+h)^2 - (B*h^2-2*B*h^3) =
      B*h^4*(3+2*h)/(1+h)^2 := by
  field_simp
  ring

-- Loss of a contact vector relative to a quadratic minimizer is second order.
theorem contact (A B C d : ℝ) (hb : 0 < B)
    (bound : C ≤ A*d^2) (identity : C=A-1/B) (hd : d^2 ≤ 1/2) :
    A*B ≤ 1+2*d^2 := by
  have he : A*B*(1-d^2) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right bound hb.le
    rw [identity,sub_mul,one_div,inv_mul_cancel₀ hb.ne'] at h
    linarith
  apply le_of_mul_le_mul_right _ (by linarith : 0 < 1-d^2)
  nlinarith [mul_le_mul_of_nonneg_left hd (sq_nonneg d)]

-- An explicit fourth-order relative bound. Unlike a leading-order limit, this
-- preserves the cubic term. No Taylor theorem for exp is required.
theorem cubic_relative (e b h K L : ℝ) (he : 0 < e) (he2 : e ≤ 2)
    (hl : |log e| ≤ L*h^2) (hr : |log e-(b*h^2/2-b*h^3)| ≤ K*h^4) :
    |(e-1)-(b*h^2/2-b*h^3)| ≤ (K+2*L^2)*h^4 := by
  have hlo := log_le_sub_one_of_pos he
  have hhi : e-1 ≤ e*log e := by
    have h := log_le_sub_one_of_pos (inv_pos.mpr he)
    rw [log_inv] at h
    have h' := mul_le_mul_of_nonneg_left h he.le
    rw [mul_sub,mul_inv_cancel₀ he.ne'] at h'
    linarith
  have hp := (abs_nonneg _).trans hl
  have ht : |e-1| ≤ 2*(L*h^2) := by
    rw [abs_le]
    constructor
    · linarith [(abs_le.mp hl).1]
    · linarith [mul_le_mul_of_nonneg_left (abs_le.mp hl).2 he.le,
        mul_le_mul_of_nonneg_right he2 hp]
  have hk := mul_le_mul ht hl (abs_nonneg _) (by linarith)
  rw [←abs_mul] at hk
  have hh := (abs_le.mp hk).2
  obtain ⟨h1,h2⟩ := abs_le.mp hr
  exact abs_le.mpr ⟨by linarith [show 0 ≤ L^2*h^4 by positivity],by linarith⟩
end CubicCheck

namespace CubicCheck

-- Independent elimination of the five integration-by-parts equations for the
-- pooled determinant. The Haar integration step is an analytic input.
theorem trace_remainder (L s v r f df ddf q q1 z t u w : ℝ)
    (h1 : L*df = -s*(L*v*f-q))
    (h2 : L*ddf = -L*v*(f+s*df)+q-s*q1)
    (h3 : L*z = s*(L*r*f-u))
    (h4 : L*t = -2*q1+s*(u-w))
    (h5 : L*q = ddf-s*(z-t)) :
    L^3*df + L^3*s*v*f - L*(-s*v+s^3*(v^2-r))*f =
      s*((1-v*s^2)*q-3*s*q1+s^2*(2*u-w)) := by
  linear_combination (L^2-s^2*v)*h1 + s*h2 - s^2*h3 + s^2*h4 + s*L*h5

end CubicCheck
