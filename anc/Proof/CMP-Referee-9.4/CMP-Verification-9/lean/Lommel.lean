import Spherical
open Real Filter Topology Finset
open scoped RealInnerProductSpace
noncomputable section
namespace CMP6
set_option maxHeartbeats 550000

def flux (t : ℝ) (n : ℕ) :=
  t^2 * (sph t (n+1)^2-sph t n*sph t (n+2))+t*sph t n*sph t (n+1)
def D (n : ℕ) := 2*(n:ℝ)+3
def W (n : ℕ) := √(D n)
theorem dp (n : ℕ) : 0 < D n := by unfold D;positivity
theorem wp (n : ℕ) : 0 < W n := Real.sqrt_pos_of_pos (dp _)
theorem ws (n : ℕ) : W n ^ 2 = D n := Real.sq_sqrt (dp _).le

theorem lommel (t : ℝ) (n : ℕ) :
    flux t n - flux t (n+1) = (W n*sph t (n+1))^2 := by
  rw [flux,flux,mul_pow,ws,D]
  have h2 := rec_sph t (n+1)
  rw [Nat.cast_succ] at h2
  linear_combination (sph t (n+1)-t*sph t (n+2))*(rec_sph t n) +
     t*sph t (n+1)*h2

theorem flux_zero (t : ℝ) : Tendsto (flux t) atTop (𝓝 0) := by
  have h := sph_zero t
  have h1 := h.comp (tendsto_add_atTop_nat 1)
  have h2 := h.comp (tendsto_add_atTop_nat 2)
  simpa only [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_sub,neg_zero,zero_add] using
    ((((h1.pow 2).sub (h.mul h2)).const_mul (t^2)).add ((h.const_mul t).mul h1))

def component (a : ℕ) (t : ℝ) (i : ℕ) := W (a+i)*sph t (a+i+1)
theorem norm_series (a : ℕ) (t : ℝ) :
    HasSum (fun i => component a t i ^ 2) (flux t a) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun i => sq_nonneg _) _).mpr
  have ht := (flux_zero t).comp (tendsto_add_atTop_nat a)
  have hq : Tendsto (fun n => flux t a-flux t (n+a)) atTop (𝓝 (flux t a)) := by
    simpa using ht.const_sub (flux t a)
  refine hq.congr (fun n => ?_)
  change flux t a - flux t (n+a) = _
  simp only [component,←lommel]
  have h := sum_range_sub' (fun i => flux t (a+i)) n
  rw [Nat.add_zero,Nat.add_comm a n] at h
  simpa only [Nat.add_assoc] using h.symm

theorem zero_norm (a : ℕ) (t : ℝ) (h : sph t a=0) :
    flux t a = t^2*sph t (a+1)^2 := by simp [flux,h]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
def wave (e : HilbertBasis ℕ ℝ H) (a : ℕ) (t : ℝ) : H :=
  e.repr.symm ⟨component a t, by
    apply memℓp_gen
    simpa [Real.norm_eq_abs] using (norm_series a t).summable⟩

theorem wave_entry (e : HilbertBasis ℕ ℝ H) (a : ℕ) (t : ℝ) (i : ℕ) :
    ⟪e i,wave e a t⟫ = component a t i := by
  rw [←e.repr_apply_apply,wave,LinearIsometryEquiv.apply_symm_apply]

theorem wave_norm (e : HilbertBasis ℕ ℝ H) (a : ℕ) (t : ℝ) :
    ‖wave e a t‖^2 = flux t a := by
  have h := e.hasSum_inner_mul_inner (wave e a t) (wave e a t)
  simp_rw [real_inner_comm (e _) (wave e a t),wave_entry,←sq] at h
  rw [←real_inner_self_eq_norm_sq]
  exact h.unique (norm_series a t)
end CMP6
