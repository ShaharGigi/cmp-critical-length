import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Tactic.Ring

/-! The prime and factorial argument for a finite exponential sum. -/
open Finset Polynomial Complex Filter
open scoped Nat
noncomputable section
namespace HL
set_option maxHeartbeats 1300000
variable {ι : Type*} [Fintype ι]

theorem contradiction (P : ℤ[X]) (hp : P.eval 0 ≠ 0)
    (x : ι → ℂ) (a : ι → ℤ) (w k : ℤ) (hw : w ≠ 0) (hk : k ≠ 0)
    (hr : ∀ i, x i ∈ P.aroots ℂ)
    (he : (w:ℂ) + ∑ i, (a i:ℂ) * exp (x i) = 0)
    (hint : ∀ (g : ℤ[X]) (t : ℕ), g.natDegree ≤ t →
      ∃ z : ℤ, (k:ℂ)^t * ∑ i, (a i:ℂ) * aeval (x i) g = z) : False := by
  obtain ⟨c,approx⟩ := LindemannWeierstrass.exp_polynomial_approx P hp
  let L := ∑ i, ‖(a i : ℂ)‖
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((FloorSemiring.tendsto_mul_pow_div_factorial_sub_atTop L
      (‖(k:ℂ)‖^P.natDegree*c) 1).eventually_lt_const (by norm_num : (0:ℝ) < 1))
  obtain ⟨q,hq,prime⟩ := Nat.exists_infinite_primes (N + (P.eval 0).natAbs + k.natAbs + w.natAbs + 1)
  obtain ⟨n,hn,g,hg,h⟩ := approx q (by omega) prime
  let t := P.natDegree*q
  obtain ⟨z,hz⟩ := hint g t (by dsimp [t]; rw [mul_comm];exact hg.trans (Nat.sub_le _ _))
  let d (i : ι) := (q:ℂ)*aeval (x i) g - (n:ℂ)*exp (x i)
  have hid : ((k^t*n*w + q*z : ℤ):ℂ) = (k:ℂ)^t * ∑ i, (a i:ℂ) * d i := by
    have hd : ∑ i, (a i:ℂ) * d i =
        (q:ℂ)*(∑ i, (a i:ℂ)*aeval (x i) g) - (n:ℂ)*(∑ i, (a i:ℂ)*exp (x i)) := by
      rw [mul_sum,mul_sum,←sum_sub_distrib]
      exact sum_congr rfl (fun i _ => by dsimp [d];ring)
    rw [hd,eq_neg_of_add_eq_zero_right he]
    push_cast
    rw [←hz]
    ring
  have H : ‖((k^t*n*w + q*z : ℤ):ℂ)‖ < 1 := by
    rw [hid,norm_mul,norm_pow]
    calc
      _ ≤ ‖(k:ℂ)‖^t * ∑ i, ‖(a i:ℂ) * d i‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ ‖(k:ℂ)‖^t * ∑ i, ‖(a i:ℂ)‖ * (c^q / (q-1)!) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine sum_le_sum (fun i _ => ?_)
        rw [norm_mul]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        dsimp [d]
        rw [norm_sub_rev]
        simpa only [nsmul_eq_mul,zsmul_eq_mul] using h (hr i)
      _ = L * (‖(k:ℂ)‖^P.natDegree*c)^q / (q-1)! := by
        rw [←sum_mul,mul_pow,←pow_mul]
        dsimp [L,t]
        ring
      _ < 1 := hN q (by omega)
  rw [norm_intCast, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at H
  have hd : (q:ℤ) ∣ k^t*n*w := by
    rw [←Int.dvd_add_self_mul (c:=z),H]
    exact dvd_zero _
  rcases Int.Prime.dvd_mul prime hd with h1|h1
  · rw [Int.natAbs_mul, prime.dvd_mul,Int.natAbs_pow] at h1
    rcases h1 with h1|h1
    · have := Nat.le_of_dvd (Int.natAbs_pos.mpr hk) (prime.dvd_of_dvd_pow h1)
      omega
    exact hn (Int.natCast_dvd.mpr h1)
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr hw) h1
  omega

end HL
