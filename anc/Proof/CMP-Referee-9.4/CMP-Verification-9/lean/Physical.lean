import LegDensity
import Endpoint
open Complex MeasureTheory intervalIntegral
open scoped ComplexConjugate ComplexInnerProductSpace
noncomputable section
namespace CMP6.Fourier
set_option maxHeartbeats 1150000

def energy (q r : ℝ → ℂ) : ℝ :=
  2 * (∫ u in (-1:ℝ)..1, q u * conj (r u)).re

theorem legendre_parseval {q r : ℝ → ℂ} (hq : Continuous q) (hr : Continuous r) :
    HasSum (quadrature q r) (energy q r) := by
  have h := (HilbertBasis.mkOfOrthogonalEqBot unit_orth full_span).hasSum_inner_mul_inner
    (lift2 (cut r hr)) (lift2 (cut q hq))
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot,ip] at h
  have hu := reCLM.hasSum (h.mul_left (2:ℂ))
  rw [reCLM_apply,mul_re] at hu
  rw [show (2:ℂ).re=2 by norm_num,show (2:ℂ).im=0 by norm_num,zero_mul,sub_zero] at hu
  refine hu.congr_fun ?_
  intro n
  rw [reCLM_apply,←inner_conj_symm (lift2 (cut r hr)) (unitP n),ip_unit,ip_unit,
    map_mul,show conj (sc n)=sc n by simp [sc]]
  rw [show (2:ℂ)*(sc n*conj (moment n r)*(sc n*moment n q)) =
      ((2*(n:ℝ)+1:ℝ):ℂ)*(moment n q*conj (moment n r)) by
        push_cast
        rw [show 2*(n:ℂ)+1=2*sc n^2 by rw [sc_sq];ring]
        ring,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  rfl

variable {a b p : ℕ} {x y : ℝ} {q : ℝ → ℂ}

-- This statement needs no moment, summability, or Parseval input.
theorem physical_positive (G : Geometry a b p x) (hy : 0 < y) (hyx : y ≤ x)
    (hq : Continuous q) (hj : ∀ i ≤ a+b, iteratedDeriv i (transform q) 0=0)
    (he : 0 < energy q q) : 0 < energy (run y q b) (run y q (b+1)) := by
  have hs := legendre_parseval hq hq
  have ht := legendre_parseval (run_cont hq y b) (run_cont hq y (b+1))
  have hn : energy (run y q b) (run y q (b+1)) ≠ 0 := by
    intro hz
    rw [hz] at ht
    exact jet_exclusion G hy hyx hq hj he hs ht
  have h0 := jet_moments hq _ hj
  have hR := Summable.of_nonneg_of_le (paired_nn reCLM.toLinearMap q)
    (fun i => by rw [split_phase]; exact le_add_of_nonneg_right (paired_nn _ _ _)) hs.summable
  have hI := Summable.of_nonneg_of_le (paired_nn imCLM.toLinearMap q)
    (fun i => by rw [split_phase]; exact le_add_of_nonneg_left (paired_nn _ _ _)) hs.summable
  obtain ⟨r,hr,r0,_⟩ := part_energy G hy hyx _ hq h0 hR
  obtain ⟨i,hi,i0,_⟩ := part_energy G hy hyx _ hq h0 hI
  exact lt_of_le_of_ne (by rw [←(hr.add hi).unique (ht.congr_fun fun j =>
    (split_phase _ _ j).symm)];exact add_nonneg r0 i0) hn.symm
end CMP6.Fourier
