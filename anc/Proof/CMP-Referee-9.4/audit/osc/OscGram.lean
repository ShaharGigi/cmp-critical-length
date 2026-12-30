import OscDictionary
open Complex Polynomial CMP6.Fourier CMP7 CMP8
open scoped ContDiff
noncomputable section
namespace Osc
set_option maxHeartbeats 1250000


open Matrix Set
variable {r : ℕ}

def Rmom (a r : ℕ) : Matrix (Fin r) (Fin r) ℝ :=
  fun i j => ∫ t in (-1:ℝ)..1, (1-t^2)^a*t^(i.val+j.val)
def rf (v : Fin r → ℝ) (x : ℝ) := ∑ j, v j*x^j.val

theorem witness (v : Fin r → ℝ) (hv : v≠0) :
    ∃ x ∈ Ioo (-1:ℝ) 1, rf v x ≠ 0 := by
  by_contra! h
  let q : ℂ[X] := ∑ j, C (v j : ℂ)*X^j.val
  have hz : q=0 := by
    apply poly_zero
    intro x hx
    simpa [rf,q,eval_finset_sum] using congrArg Complex.ofReal (h x hx)
  apply hv
  funext i
  have he := congrArg (fun p : ℂ[X] => p.coeff i.val) hz
  simpa [q,finset_sum_coeff,coeff_C_mul,coeff_X_pow,Fin.val_inj] using he

theorem quadratic (a : ℕ) (v : Fin r → ℝ) :
    dotProduct v (Rmom a r *ᵥ v) =
    ∫ t in (-1:ℝ)..1, (1-t^2)^a * (rf v t)^2 := by
  have aux (t : ℝ) : (1-t^2)^a * (rf v t)^2 =
      ∑ i, ∑ j, v i * ((1-t^2)^a * t^(i.val+j.val) * v j) := by
    rw [sq (rf v t)]; simp only [rf,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_add]
    ring
  simp_rw [aux]
  rw [intervalIntegral.integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_finset_sum]
    · simp only [dotProduct,mulVec,Rmom,Finset.mul_sum,
        intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const]
    · intro j _; exact Continuous.intervalIntegrable (by fun_prop) _ _
  · intro i _; exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem quadratic_pos (a : ℕ) (v : Fin r → ℝ) (hv : v ≠ 0) :
    0 < dotProduct v (Rmom a r *ᵥ v) := by
  rw [quadratic]
  apply intervalIntegral.integral_pos (by norm_num) (by unfold rf; fun_prop)
  · intro x hx
    have h : 0 ≤ 1-x^2 := by nlinarith [hx.1,hx.2]
    exact mul_nonneg (pow_nonneg h _) (sq_nonneg _)
  obtain ⟨x,hx,he⟩ := witness v hv
  have h : 0 < 1-x^2 := by nlinarith [hx.1,hx.2]
  exact ⟨x,⟨hx.1.le,hx.2.le⟩,mul_pos (pow_pos h _) (sq_pos_of_ne_zero he)⟩

theorem det_path (M : Matrix (Fin r) (Fin r) ℝ)
    (h : ∀ v, v ≠ 0 → 0 < dotProduct v (M *ᵥ v)) : 0 < M.det := by
  let A (t : ℝ) := (1-t) • (1:Matrix (Fin r) (Fin r) ℝ) + t • M
  have hd : Continuous (fun t => (A t).det) := by
    apply Continuous.matrix_det; unfold A; fun_prop
  have h0 : (A 0).det = 1 := by simp [A]
  have h1 : (A 1).det = M.det := by simp [A]
  by_contra! hle
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ 1 by norm_num)
    hd.continuousOn (show (0:ℝ) ∈ Icc (A 1).det (A 0).det by rw [h0,h1];exact ⟨hle,zero_le_one⟩)
  have hn : (A t).det ≠ 0 := by
    rw [←isUnit_iff_ne_zero,←Matrix.isUnit_iff_isUnit_det,
        ←Matrix.mulVec_injective_iff_isUnit]
    intro v w heq
    by_contra hv
    have hn := sub_ne_zero.mpr hv
    have hvw : 0 < dotProduct (v-w) (A t *ᵥ (v-w)) := by
      rw [show A t=(1-t) • (1:Matrix (Fin r) (Fin r) ℝ) + t • M from rfl,add_mulVec,
        smul_mulVec_assoc,smul_mulVec_assoc,one_mulVec,dotProduct_add,dotProduct_smul,dotProduct_smul,
        smul_eq_mul,smul_eq_mul]
      have hpos : 0 < dotProduct (v-w) (v-w) := by
        apply lt_of_le_of_ne
        · exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
        intro hz; apply hn; funext i
        have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg ((v-w) j))).mp hz.symm i (Finset.mem_univ _)
        exact (mul_eq_zero.mp hi).elim id id
      rcases ht.1.eq_or_lt with h'|h'
      · rw [←h'];simpa using hpos
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hpos.le)
        (mul_pos h' (h _ hn))
    rw [mulVec_sub,heq,sub_self,dotProduct_zero] at hvw
    exact (lt_irrefl _ hvw)
  exact hn he

theorem atZero (a r : ℕ) : D a r 0 = ((Rmom a r).det:ℂ) := by
  change D a r 0=ofRealHom (Rmom a r).det
  rw [D,RingHom.map_det]
  congr 1
  ext i j
  change moments a r 0 i j = ((Rmom a r i j):ℂ)
  simp [moments,Rmom,kernel,←intervalIntegral.integral_ofReal]

theorem D0_pos (a r : ℕ) : 0 < (D a r 0).re := by
  rw [atZero,ofReal_re]
  exact det_path _ (quadratic_pos _)

theorem D0_ne (a r : ℕ) : D a r 0 ≠ 0 := by
  intro h
  have hh := D0_pos a r
  rw [h,zero_re] at hh
  exact lt_irrefl _ hh
end Osc
