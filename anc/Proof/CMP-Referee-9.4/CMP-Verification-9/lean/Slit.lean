import Estimates
import Mathlib.Tactic.LinearCombination
open Set Real
noncomputable section
namespace Constants75
set_option maxHeartbeats 1200000
def q (t : ℝ) := √(64/9 - t^2)
def r := √((55:ℝ)/9)
def rho (t : ℝ) := ((8:ℝ)/3)*(t+1)/(64/9+t+q t*r)
def phi (t : ℝ) := q t + 3*log (rho t)

theorem qpos {t : ℝ} (ht : t ∈ Icc (0:ℝ) (4/3)) :
    0 < q t ∧ q t ≤ 8/3 ∧ q t ^2 = 64/9-t^2 := by
  obtain ⟨h1,h2⟩ := ht
  have hp : 0 < 64/9-t^2 := by nlinarith
  exact ⟨Real.sqrt_pos_of_pos hp,(Real.sqrt_le_iff).mpr ⟨by norm_num,by nlinarith [sq_nonneg t]⟩,
      Real.sq_sqrt hp.le⟩

theorem algebra (t u v : ℝ) (h1 : 0 ≤ t) (hu : 0 < u) (hv : 0 ≤ v)
    (h2 : u^2=64/9-t^2) (h3 : v^2=55/9) :
    1/(t+1) - (1+(-t/u)*v)/(64/9+t+u*v) = v/(t+1)/u := by
  have ht : 0 < t+1 := by linarith
  have he : 0 < 64/9+t+u*v := by positivity
  field_simp
  ring_nf
  linear_combination 9*u*(t+1)*v*h2 - 9*u^2*(t+1)*h3

theorem derivative_bound (t : ℝ) (ht : t ∈ Icc (0:ℝ) (4/3)) :
    HasDerivAt phi ((3*r/(t+1)-t)/q t) t := by
  obtain ⟨hq,_,hh⟩ := qpos ht
  obtain ⟨h1,h2⟩ := ht
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = 55/9 := Real.sq_sqrt (by norm_num)
  have ht1 : 0 < t+1 := by linarith
  have hf : 0 < 64/9+t+q t*r := by positivity
  have v : HasDerivAt q (-t / q t) t := by
    have hs := (((hasDerivAt_id' t).pow 2).const_sub (64/9)).sqrt
      (by dsimp; nlinarith : 64/9-t^2 ≠ 0)
    convert hs using 1
    simp [q]
    ring
  have hd := ((hasDerivAt_id' t).const_add (64/9)).add (v.mul_const r)
  have hb := ((hasDerivAt_id' t).add_const 1).const_mul (8/3)
  have hrho : 0 < rho t := div_pos (by positivity) hf
  have u := v.add (((hb.div hd hf.ne').log hrho.ne').const_mul 3)
  change HasDerivAt phi _ t at u
  have aux := algebra t (q t) r h1 hq hr hh hr2
  convert u using 1
  dsimp
  rw [show (3*r/(t+1)-t)/q t = -t/q t + 3*(r/(t+1)/q t) by ring, ← aux]
  field_simp
  ring

theorem exponent_bound {t : ℝ} (ht : t ∈ Icc (0:ℝ) (4/3)) :
    phi t ≤ -(15/100) - (69/100)*(4/3-t) := by
  let g : ℝ → ℝ := fun x => phi x - (69/100)*x
  have hd (x : ℝ) (hx : x ∈ Icc (0:ℝ) (4/3)) :
      HasDerivAt g ((3*r/(x+1)-x)/q x-69/100) x :=
    (derivative_bound x hx).sub ((hasDerivAt_id' x).const_mul (69/100) |>.congr_deriv (by ring))
  have hm : MonotoneOn g (Icc (0:ℝ) (4/3)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact continuousOn_of_forall_continuousAt (fun x hx => (hd x hx).continuousAt)
    · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have h := interior_subset hx
      rw [(hd x h).deriv]
      exact sub_nonneg.mpr (slope (r := r) (Real.sqrt_nonneg _) (Real.sq_sqrt (by norm_num))
        (qpos h).1 (qpos h).2.1 h.1 h.2).le
  have qe := qpos (t := 4/3) ⟨by norm_num,le_rfl⟩
  have endp := endpoint (q := q (4/3)) (r := r) qe.1.le (Real.sqrt_nonneg _)
    (by linarith [qe.2.2]) (Real.sq_sqrt (by norm_num))
  have eq : rho (4/3) = 56/(76 + 9*q (4/3)*r) := by
    unfold rho
    rw [div_eq_div_iff]
    · ring
    · unfold r q; positivity
    · unfold r q; positivity
  have he : phi (4/3) < -(15/100) := by unfold phi; rw [eq];exact endp
  have w := hm ht (show 4/3 ∈ Icc (0:ℝ) (4/3) from ⟨by norm_num,le_rfl⟩) ht.2
  unfold g at w
  linarith
end Constants75
