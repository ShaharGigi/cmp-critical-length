import Resolution
open Filter Topology Finset Real
open scoped RealInnerProductSpace
noncomputable section
namespace CMP6
set_option maxHeartbeats 800000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {a : ℕ}
def lam (x : ℝ) (t : Roots a) := 1-x/(t:ℝ)
def s (x : ℝ) (t : Roots a) := (lam x t)⁻¹
def Regular (a : ℕ) (x : ℝ) := ∀ t : Roots a, (t:ℝ) ≠ x
theorem reg {x : ℝ} (hx : Regular a x) (t : Roots a) : lam x t ≠ 0 := by
  rw [lam,sub_ne_zero,ne_eq,eq_comm,div_eq_iff t.property.1,one_mul]
  exact (hx t).symm
theorem pole_eq (x : ℝ) (t : Roots a) : s x t = (t:ℝ)/(t-x) := by
  rw [s,lam,←div_self t.property.1,←sub_div,inv_div]

namespace Jacobi
variable (A : Jacobi a H)
omit [CompleteSpace H] in
theorem diagonal (x : ℝ) (t : Roots a) (u : H) :
    ⟪A.V t,A.L x u⟫=lam x t*⟪A.V t,u⟫ := by
  rw [←A.symmetric,apply_L,eigen,inner_sub_left,real_inner_smul_left,real_inner_smul_left,lam,
    div_eq_mul_inv]
  ring

omit [CompleteSpace H] in
theorem diagonal_pow (x : ℝ) (t : Roots a) (u : H) (n : ℕ) :
    ⟪A.V t,(A.L x ^ n) u⟫=lam x t ^ n * ⟪A.V t,u⟫ := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',Module.End.mul_apply,diagonal,ih,pow_succ',mul_assoc]

theorem spectral_power (hc : IsCompactOperator A.J) (x : ℝ) (n : ℕ) (u : H) :
    HasSum (fun t : Roots a => lam x t ^ n * ⟪A.V t,u⟫^2) ⟪(A.L x ^ n) u,u⟫ := by
  have h := A.parseval hc ((A.L x ^ n) u) u
  simpa only [real_inner_comm (A.V _) ((A.L x ^ n) u),diagonal_pow,mul_assoc,←sq] using h

theorem transfer (hc : IsCompactOperator A.J) {x y : ℝ} (hy : 0 < y) (hxy : y ≤ x)
    (n : ℕ) (hn : Odd n) (u : H) (hu : 0 < ⟪(A.L x ^ n) u,u⟫) :
    0 < ⟪(A.L y ^ n) u,u⟫ := by
  have hx := hy.trans_le hxy
  have h1 := (A.spectral_power hc x n u).div_const (x^n)
  have h2 := (A.spectral_power hc y n u).div_const (y^n)
  have h : ⟪(A.L x ^ n) u,u⟫/x^n ≤ ⟪(A.L y ^ n) u,u⟫/y^n := by
    refine hasSum_le (fun t => ?_) h1 h2
    dsimp only
    rw [mul_div_right_comm,mul_div_right_comm _ _ (y^n),←div_pow,←div_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply hn.strictMono_pow.monotone
    have ht := t.property.1
    rw [lam,lam,sub_div,sub_div,div_right_comm x,div_self hx.ne',div_right_comm y,div_self hy.ne']
    exact sub_le_sub (one_div_le_one_div_of_le hy hxy) le_rfl
  have hf := (div_pos hu (pow_pos hx n)).trans_le h
  simpa only [zero_mul] using (lt_div_iff₀ (pow_pos hy n)).mp hf

theorem resolvent_bound (hc : IsCompactOperator A.J) (x : ℝ) :
    ∃ M : ℝ, ∀ t : Roots a, (s x t)^2 ≤ M := by
  have h := (A.mass_sum hc).summable.tendsto_cofinite_zero
  have he : Tendsto (fun t : Roots a => (t:ℝ)⁻¹) cofinite (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hu := (h.div_const (D a)).sqrt
    rw [zero_div,Real.sqrt_zero] at hu
    refine hu.congr (fun t => ?_)
    dsimp only
    rw [Real.norm_eq_abs,←Real.sqrt_sq_eq_abs,inv_pow]
    congr 1
    have hp := dp a
    have ht := t.property.1
    field_simp;ring
  have hz : Tendsto (s x : Roots a → ℝ) cofinite (𝓝 1) := by
    have h1 := (tendsto_const_nhds (x:=(1:ℝ))).sub (he.const_mul x)
    rw [mul_zero,sub_zero] at h1
    simpa only [s,lam,div_eq_mul_inv,inv_one] using h1.inv₀ one_ne_zero
  obtain ⟨M,hM⟩ := (hz.pow 2).bddAbove_range_of_cofinite
  exact ⟨M,fun t => hM (Set.mem_range_self t)⟩

theorem invertible (hc : IsCompactOperator A.J) (x : ℝ) (hx : Regular a x) :
    Function.Bijective (A.L x) := by
  let E := HilbertBasis.mkOfOrthogonalEqBot A.orth (A.complete hc)
  have he : ⇑E=A.V := HilbertBasis.coe_mkOfOrthogonalEqBot _ _
  constructor
  · intro u v h
    apply coord_ext E
    intro t
    rw [he]
    apply mul_left_cancel₀ (reg hx t)
    rw [←diagonal,←diagonal,h]
  intro u
  obtain ⟨M,hM⟩ := A.resolvent_bound hc x
  let y (t : Roots a) := s x t*⟪A.V t,u⟫
  have hy : Memℓp y 2 := by
    apply memℓp_gen
    have hh := (A.parseval hc u u).summable
    simp_rw [real_inner_comm (A.V _) u,←sq] at hh
    apply Summable.of_nonneg_of_le (fun i => by positivity) _ (hh.mul_left M)
    intro t
    simp only [y,Real.norm_eq_abs,ENNReal.toReal_ofNat,Real.rpow_two,sq_abs,mul_pow]
    exact mul_le_mul_of_nonneg_right (hM t) (sq_nonneg _)
  refine ⟨E.repr.symm ⟨y,hy⟩,coord_ext E (fun t => ?_)⟩
  rw [he,diagonal,←he,←E.repr_apply_apply,LinearIsometryEquiv.apply_symm_apply]
  change lam x t*y t = ⟪E t,u⟫
  rw [he,show y t=s x t*⟪A.V t,u⟫ by rfl,s,←mul_assoc,mul_inv_cancel₀ (reg hx t),one_mul]

-- Green form for a finite polynomial Q. The coordinate count is arbitrary.
def combo (U : H →ₗ[ℝ] H) {b : ℕ} (c : Fin b → ℝ) :=
  ∑ i : Fin b, c i • ((U^(i.val+2)) (A.e 0))
def eval {b : ℕ} (c : Fin b → ℝ) (r : ℝ) := ∑ i : Fin b, c i*r^i.val

omit [CompleteSpace H] in
theorem inverse_power {x : ℝ} (hx : Regular a x) (U : H →ₗ[ℝ] H)
    (hu : ∀ v, A.L x (U v)=v) (t : Roots a) (n : ℕ) :
    ⟪A.V t,(U^n) (A.e 0)⟫=(s x t)^n * (W a/(t:ℝ)) := by
  induction n with
  | zero => rw [pow_zero,Module.End.one_apply,pow_zero,one_mul,real_inner_comm,V_entry]
  | succ n ih =>
    apply mul_left_cancel₀ (reg hx t)
    rw [←diagonal,pow_succ',Module.End.mul_apply,hu,ih,pow_succ',s,
      ←mul_assoc,←mul_assoc,mul_inv_cancel₀ (reg hx t),one_mul]

omit [CompleteSpace H] in
theorem projection {x : ℝ} (hx : Regular a x) (U : H →ₗ[ℝ] H)
    (hu : ∀ v, A.L x (U v)=v) (t : Roots a) {b : ℕ} (c : Fin b → ℝ) :
    ⟪A.V t,A.combo U c⟫=(s x t)^2 * (W a/(t:ℝ)) * eval c (s x t) := by
  rw [combo,inner_sum,eval,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [real_inner_smul_right,A.inverse_power hx U hu,pow_add]
  ring

theorem signed (hc : IsCompactOperator A.J) {x : ℝ} (hx : Regular a x)
    (U : H →ₗ[ℝ] H) (hu : ∀ v, A.L x (U v)=v) {b : ℕ} (c : Fin b → ℝ) :
    HasSum (fun t : Roots a => D a/(t:ℝ)^2 * (s x t)^3 * (eval c (s x t))^2)
      ⟪A.L x (A.combo U c),A.combo U c⟫ := by
  have h := A.parseval hc (A.L x (A.combo U c)) (A.combo U c)
  refine h.congr_fun (fun t => ?_)
  rw [real_inner_comm (A.V t),diagonal,A.projection hx U hu,←ws,s]
  have hl := reg hx t
  have ht := t.property.1
  field_simp
  ring
end Jacobi
end CMP6
