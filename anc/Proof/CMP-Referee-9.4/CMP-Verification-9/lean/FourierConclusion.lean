import Physical
open Complex MeasureTheory
open scoped ComplexConjugate ComplexInnerProductSpace
noncomputable section
namespace CMP6.Fourier
set_option maxHeartbeats 1000000
variable {a b p : ℕ} {x y : ℝ} {q : ℝ → ℂ}

theorem nonzero_energy (hq : Continuous q) (hn : ∃ w, transform q w ≠ 0) :
    0 < energy q q := by
  obtain ⟨w,hw⟩ := hn
  have hv : lift2 (cut q hq) ≠ 0 := by
    intro hz
    have hk : Continuous (fun u => conj (kernel w u)) :=
      continuous_star.comp (kernel_cont w)
    have hh := ip hk hq
    rw [hz,inner_zero_right] at hh
    simp_rw [starRingEnd_self_apply,mul_comm (q _)] at hh
    exact hw hh.symm
  rw [energy,←ip hq hq,inner_self_eq_norm_sq_to_K]
  change 0 < 2 * ((↑‖lift2 (cut q hq)‖ : ℂ)^2).re
  rw [←ofReal_pow,ofReal_re]
  exact mul_pos (by norm_num) (pow_pos (norm_pos_iff.mpr hv) _)

theorem multiplied (hq : Continuous q)
    (hj : ∀ i ≤ a+b, iteratedDeriv i (transform q) 0=0)
    (y w : ℝ) (n : ℕ) (hn : n ≤ b+1) :
    (w:ℂ)^n*transform (run y q n) w=((w:ℂ)-y)^n*transform q w := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    have hz := vanishes hq y (a+b) (jet_moments hq _ hj) n 0 (by omega)
    rw [run,pow_succ,mul_assoc,multiplier (run_cont hq y n) hz,
      mul_left_comm,ih (by omega),pow_succ' ((w:ℂ)-y),mul_assoc]

-- The conclusion simultaneously identifies both endpoint transforms
-- and proves strict positivity of their real inner product.
theorem fourier_positive (G : Geometry a b p x) (hy : 0 < y) (hyx : y ≤ x)
    (hq : Continuous q) (hn : ∃ w, transform q w ≠ 0)
    (hj : ∀ i ≤ a+b, iteratedDeriv i (transform q) 0=0) :
    (∀ n ≤ b+1, ∀ w : ℝ, (w:ℂ)^n*transform (run y q n) w =
      ((w:ℂ)-y)^n*transform q w) ∧
    0 < (∫ u in (-1:ℝ)..1, run y q b u * conj (run y q (b+1) u)).re := by
  refine ⟨fun n hn w => multiplied hq hj y w n hn,?_⟩
  have ht := physical_positive G hy hyx hq hj (nonzero_energy hq hn)
  exact pos_of_mul_pos_right ht (by norm_num : (0:ℝ) ≤ 2)
end CMP6.Fourier
