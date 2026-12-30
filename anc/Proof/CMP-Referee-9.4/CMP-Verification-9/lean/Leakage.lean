import Slit
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Real Set MeasureTheory intervalIntegral
noncomputable section
namespace Constants75
set_option maxHeartbeats 1200000

-- On the positive half of the slit, integrate the exponential envelope.
theorem half_mass (c N : ℝ) (hc : 0 < c) (hn : 0 < N)
    (g : ℝ → ℝ) (hg : Continuous g)
    (h : ∀ t ∈ Icc (0:ℝ) (4/3), g t ≤ N * exp (2*c*phi t)) :
    (∫ t in (0:ℝ)..(4/3), g t) ≤ N * exp (-(3/10)*c)/(2*c*(69/100)) := by
  let K := 2*c*(69/100)
  have hk : 0 < K := by unfold K; positivity
  let w := fun t : ℝ => -(3/10)*c+K*(t-4/3)
  have hw : Continuous w := by unfold w; fun_prop
  let f := fun t : ℝ => N * exp (w t)
  have hf : Continuous f := continuous_const.mul hw.rexp
  have hdom (t : ℝ) (ht : t ∈ Icc (0:ℝ) (4/3)) : g t ≤ f t := by
    refine (h t ht).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hn.le)
    unfold w K
    nlinarith [mul_le_mul_of_nonneg_left (exponent_bound ht) hc.le]
  apply (integral_mono_on (by norm_num : (0:ℝ) ≤ 4/3)
    (hg.intervalIntegrable _ _) (hf.intervalIntegrable _ _) hdom).trans
  have hd (t : ℝ) : HasDerivAt (fun t => f t / K) (f t) t := by
    have hw' : HasDerivAt w K t := by
      simpa [w] using (((hasDerivAt_id' t).sub_const (4/3)).const_mul K).const_add (-(3/10)*c)
    apply ((hw'.exp.const_mul N).div_const K).congr_deriv
    dsimp [f]
    field_simp
    ring
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hf.intervalIntegrable _ _)]
  have he : f (4/3) = N * exp (-(3/10)*c) := by simp [f,w]
  rw [he]
  exact sub_le_self _ (div_nonneg (mul_nonneg hn.le (exp_pos _).le) hk.le)

-- g(t) is the squared pointwise modulus, M uses the c/pi normalization.
theorem slit_mass (c N : ℝ) (hc : 0 < c) (hn : 0 < N)
    (g : ℝ → ℝ) (hg : Continuous g)
    (h : ∀ t : ℝ, |t| ≤ 4/3 → g t ≤ N * exp (2*c*phi |t|)) :
    c/π * (∫ t in (-(4/3):ℝ)..(4/3), g t) ≤ exp (-(3/10)*c)/(π*(69/100))*N := by
  have hr := half_mass c N hc hn g hg (by
    intro t ht
    simpa [abs_of_nonneg ht.1] using h t (by rw [abs_of_nonneg ht.1]; exact ht.2))
  have hl := half_mass c N hc hn (fun t => g (-t)) (hg.comp continuous_neg) (by
    intro t ht
    simpa [abs_of_nonneg ht.1] using h (-t) (by rw [abs_neg,abs_of_nonneg ht.1]; exact ht.2))
  rw [integral_comp_neg,neg_zero] at hl
  rw [← integral_add_adjacent_intervals (hg.intervalIntegrable _ 0) (hg.intervalIntegrable 0 _)]
  apply (mul_le_mul_of_nonneg_left (add_le_add hl hr) (by positivity : 0 ≤ c/π)).trans
  apply le_of_eq
  have hpi := Real.pi_pos
  field_simp
  ring

-- The analytic input in this implication is the disk estimate, in logarithmic form.
theorem many_zeros (m : ℕ) (c N : ℝ) (hc : 0 < c) (hn : 0 < N)
    (hm : 3*c ≤ (m : ℝ)) (g : ℝ → ℝ) (hg : Continuous g)
    (h : ∀ t : ℝ, |t| ≤ 4/3 → g t ≤ N *
      exp (2*(c*q |t| + (m:ℝ)*log (rho |t|)))) :
    c/π * (∫ t in (-(4/3):ℝ)..(4/3), g t) ≤ exp (-(3/10)*c)/(π*(69/100))*N := by
  apply slit_mass c N hc hn g hg
  intro t ht
  have hq := (qpos (t := |t|) ⟨abs_nonneg _,ht⟩).1
  have he := exponent_bound (t := |t|) ⟨abs_nonneg _,ht⟩
  unfold phi at he
  have hs : log (rho |t|) ≤ 0 := by linarith
  refine (h t ht).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hn.le)
  unfold phi
  nlinarith [mul_le_mul_of_nonpos_right hm hs]
end Constants75
