import OscGram
open Complex Polynomial CMP6.Fourier CMP7 CMP8
open scoped ContDiff
noncomputable section
namespace Osc
set_option maxHeartbeats 1250000


open Matrix Set
open scoped ComplexConjugate

theorem reflMoment (a r : ℕ) (x : ℝ) (i j : Fin r) :
    conj (moments a r x i j) = (-1:ℂ)^i.val * ((-1:ℂ)^j.val * moments a r x i j) := by
  let g (u : ℝ) := kernel x u * ((1-(u:ℂ)^2)^a * (u:ℂ)^(i.val+j.val))
  have hg : Continuous g := (kernel_cont x).mul (by fun_prop)
  change conjCLE.toContinuousLinearMap (∫ u in (-1:ℝ)..1, g u) =
    (-1:ℂ)^i.val*((-1:ℂ)^j.val*(∫ u in (-1:ℝ)..1, g u))
  rw [←ContinuousLinearMap.intervalIntegral_comp_comm _ (hg.intervalIntegrable _ _)]
  have h := intervalIntegral.integral_comp_neg (a:=(-1:ℝ)) (b:=1) g
  rw [neg_neg] at h
  rw [←h,←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u _
  change conj (g u) = _ * (_ * g (-u))
  have eq : conj (kernel x u) = kernel x (-u) := by
    simp [kernel,←Complex.exp_conj]
  simp only [g,map_mul,map_pow,map_sub,map_one,conj_ofReal,eq,ofReal_neg,neg_sq]
  rw [neg_eq_neg_one_mul (u:ℂ),mul_pow,←mul_assoc ((-1:ℂ)^i.val),←pow_add]
  generalize i.val+j.val=n
  have hsq : (-1:ℂ)^n * (-1:ℂ)^n = 1 := by rw [←mul_pow];simp
  linear_combination -kernel x (-u) * (1-(u:ℂ)^2)^a * (u:ℂ)^n * hsq

theorem D_real (a r : ℕ) (x : ℝ) : conj (D a r x)=D a r x := by
  let e (i : Fin r) := (-1:ℂ)^i.val
  rw [D,RingHom.map_det]
  have hh : (starRingEnd ℂ).mapMatrix (moments a r x) =
      of (fun i j => e i * (of fun k l => e l * moments a r x k l) i j) := by
    ext i j
    exact reflMoment a r x i j
  rw [hh,det_mul_column,det_mul_row,←mul_assoc,←Finset.prod_mul_distrib]
  simp [e,←mul_pow]

theorem D_cont (a r : ℕ) : Continuous (D a r) := by
  apply Continuous.matrix_det
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  have eq : (fun x => moments a r x i j) = four a (i.val+j.val) := by
    funext x
    simp [moments,four,transform,Pev,W]
  rw [eq]
  exact (t_smooth (pc _)).continuous

theorem D_neg (a r : ℕ) (x : ℝ) : D a r (-x)=D a r x := by
  rw [←D_real a r x]
  rw [D,D,RingHom.map_det]
  congr 1
  ext i j
  let g (u : ℝ) := kernel x u * ((1-(u:ℂ)^2)^a * (u:ℂ)^(i.val+j.val))
  have hg : Continuous g := (kernel_cont x).mul (by fun_prop)
  change moments a r (-x) i j = conjCLE.toContinuousLinearMap (∫ u in (-1:ℝ)..1, g u)
  rw [←ContinuousLinearMap.intervalIntegral_comp_comm _ (hg.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro u _
  change _ = conj (g u)
  simp [g,kernel,←Complex.exp_conj]

theorem D_positive {a r m : ℕ} (hm : a+r=m+1) (hr : 2 ≤ r) {x : ℝ}
    (hu : |x| ≤ xi m) : 0 < (D a r x).re := by
  suffices 0 < (D a r |x|).re by
    rcases le_total 0 x with h|h
    · rwa [abs_of_nonneg h] at this
    rwa [abs_of_nonpos h,D_neg] at this
  by_contra! hn
  obtain ⟨t,ht,hz⟩ := intermediate_value_Icc' (abs_nonneg x)
    (f:=fun y => (D a r y).re) (continuous_re.comp (D_cont a r)).continuousOn
    (show (0:ℝ) ∈ Icc (D a r |x|).re (D a r 0).re from ⟨hn,(D0_pos a r).le⟩)
  have h0 : D a r t=0 := Complex.ext hz (conj_eq_iff_im.mp (D_real a r t))
  rcases ht.1.eq_or_lt with h|h
  · exact D0_ne a r (h.symm ▸ h0)
  exact D_ne_before hm hr h (ht.2.trans hu) (D0_ne a r) h0

theorem odd_interval (a b : ℕ) (hb : 1 ≤ b) {x : ℝ} (hu : |x| ≤ xi (a+2*b)) :
    0 < (D a (2*b+1) x).re ∧ (D a (2*b+1) x).im = 0 :=
  ⟨D_positive (by omega) (by omega) hu,conj_eq_iff_im.mp (D_real _ _ _)⟩
end Osc
