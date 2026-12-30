import OscDictionary
open Complex Polynomial CMP6.Fourier CMP7 CMP8
open scoped ContDiff
noncomputable section
namespace Osc
set_option maxHeartbeats 1250000


open Matrix Topology Filter Set CMP6
variable {m r s : ℕ}

theorem smoothF (m : ℕ) : ContDiff ℝ ∞ (F m) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing m with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact continuous_iff_continuousAt.mpr (fun t => (F_d m t).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun t => (F_d m t).differentiableAt,by simp,?_⟩
    rw [show deriv (F m) = fun t => -t*F (m+1) t from funext (fun t => (F_d m t).deriv)]
    exact contDiff_id.neg.mul (ih _)

def regular (m : ℕ) := ofRealCLM ∘ F m

theorem regularC (m : ℕ) : ContDiff ℝ ∞ (regular m) := ofRealCLM.contDiff.comp (smoothF m)

theorem positive_eq (m : ℕ) {x : ℝ} (hx : 0 < x) :
    phi m x = weight 0 (2*m+1) (regular m) x := by
  rw [phi_eval m hx]
  simp only [weight,ofReal_zero,sub_zero,regular,Function.comp_apply,ofRealCLM_apply,
    sph,F,ofReal_mul,ofReal_pow,show 2*m+1=m+1+m by omega,pow_add,mul_assoc]

theorem jet0 (m : ℕ) :
    iteratedDeriv (2*m+1) (phi m) 0 = ((2*m+1).factorial:ℂ) / (odd m:ℂ) := by
  let k := 2*m+1
  have he : EqOn (iteratedDeriv k (phi m)) (iteratedDeriv k (weight 0 k (regular m)))
      (Ioi (0:ℝ)) := by
    intro x hx
    exact EventuallyEq.iteratedDeriv_eq k
      ((eventually_gt_nhds (show 0<x from hx)).mono (fun t ht => positive_eq m ht))
  have hz := he.closure ((member_smooth (phi_mem m)).continuous_iteratedDeriv k (ltInf k).le)
    ((w_smooth 0 k (regularC m)).continuous_iteratedDeriv k (ltInf k).le)
  rw [closure_Ioi] at hz
  have h := hz (show (0:ℝ) ∈ Ici 0 by simp)
  have hr : regular m 0 = ((1:ℂ)/odd m) := by
    change (↑(∑' i, CMP6.coeff 0 m i):ℂ) = _
    rw [(coeff_sum 0 m).tsum_eq_zero_add]
    simp [CMP6.coeff]
  have hh := headWeight (regularC m) k 0
  simp only [add_zero,down,Nat.descFactorial_self,iteratedDeriv_zero,hr] at hh
  exact (h.trans hh).trans (by rw [mul_one_div])

def power (h j : ℕ) : Fn := fun x => (h.descFactorial j : ℂ) * (x:ℂ)^(h-j)

theorem powerC (h j : ℕ) : ContDiff ℝ ∞ (power h j) :=
  contDiff_const.mul (ofRealCLM.contDiff.pow _)

theorem dPower (h j : ℕ) : deriv (power h j) = power h (j+1) := by
  funext x
  have e := ((((hasDerivAt_id' x).pow (h-j)).ofReal_comp).const_mul (h.descFactorial j:ℂ)).deriv
  simp only [ofReal_mul,ofReal_pow,ofReal_natCast,ofReal_one] at e
  unfold power
  rw [e,Nat.descFactorial_succ,Nat.cast_mul,Nat.sub_sub]
  ring

theorem jetPower (h i j : ℕ) :
    iteratedDeriv i (power h j)=power h (i+j) := by
  induction i with
  | zero => rw [zero_add,iteratedDeriv_zero]
  | succ i ih => rw [iteratedDeriv_succ,ih,dPower,Nat.succ_add]

def fall (h r : ℕ) : Sq r := fun i j => (h.descFactorial (i.val+j.val):ℂ)

theorem fallDet (he : s+r=2*m+2) :
    (block (fun j : Fin r => power (2*m+1) j.val) s 0).det =
      scale s r * (fall (2*m+1) r).det := by
  let v (j : Fin r) : Fn := fun x => ((2*m+1).descFactorial j.val:ℂ)*(x:ℂ)^(r-1-j.val)
  have hv (j : Fin r) : ContDiff ℝ ∞ (v j) := contDiff_const.mul (ofRealCLM.contDiff.pow _)
  have h (j : Fin r) : power (2*m+1) j.val = weight 0 s (v j) := by
    funext x
    simp only [v,power,weight,ofReal_zero,sub_zero,show 2*m+1-j.val=s+(r-1-j.val) by omega,pow_add]
    ring
  have e : block (fun j : Fin r => power (2*m+1) j.val) 0 1 = fall (2*m+1) r := by
    ext i j
    simp [block,jetPower,fall,power]
  simp_rw [h] at e ⊢
  rw [highDet hv,←e,weightDet hv,ofReal_one,one_pow,one_mul]
  let A := block v 0 0
  let B := block v 0 1
  have d (i j : Fin r) (x : ℝ) :
      block v 0 x i j = ((2*m+1).descFactorial j.val:ℂ) *
        power (r-1-j.val) i.val x := by
    have hvj : v j = ((2*m+1).descFactorial j.val:ℂ) • power (r-1-j.val) 0 := by
      funext t;simp [v,power]
    simp only [block,zero_add,hvj,d_scale (powerC _ _),jetPower,add_zero]
  have ht (x : ℝ) : ((block v 0 x).submatrix id Fin.revPerm).BlockTriangular id := by
    intro i j hij
    have hl : j.val < i.val := hij
    simp only [submatrix_apply,id_eq,d,power,Fin.revPerm_apply,Fin.val_rev]
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr (show r-1-(r-(j.val+1)) < i.val by omega)]
    simp
  have equal : (A.submatrix id Fin.revPerm).det = (B.submatrix id Fin.revPerm).det := by
    rw [det_of_upperTriangular (ht 0),det_of_upperTriangular (ht 1)]
    apply Finset.prod_congr rfl
    intro i _
    simp only [submatrix_apply,id_eq,d,power,Fin.revPerm_apply,Fin.val_rev,
      show r-1-(r-(i.val+1))-i.val=0 by omega,pow_zero]
  rw [det_permute',det_permute'] at equal
  congr 1
  exact mul_left_cancel₀ (by simp : ((↑(Equiv.Perm.sign (Fin.revPerm (n:=r))):ℤ):ℂ) ≠ 0) equal
end Osc
