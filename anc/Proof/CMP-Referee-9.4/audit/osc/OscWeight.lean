import OscFrame
open Complex Polynomial CMP6.Fourier CMP7 CMP8
open scoped ContDiff
noncomputable section
namespace Osc
set_option maxHeartbeats 1250000


open Matrix
variable {m r s a : ℕ} {f : Fn}

def down (s i : ℕ) : ℂ := ((s+i).descFactorial s : ℂ)
def scale (s r : ℕ) := ∏ i : Fin r, down s i.val

theorem down_succ (s i : ℕ) : down (s+1) i = (s+i+1:ℂ) * down s i := by
  unfold down
  have h := Nat.factorial_mul_descFactorial (show s ≤ s+i by omega)
  have k := Nat.factorial_mul_descFactorial (show s+1 ≤ s+1+i by omega)
  rw [show s+i-s=i by omega] at h
  rw [show s+1+i-(s+1)=i by omega,show s+1+i=s+i+1 by omega,Nat.factorial_succ,←h] at k
  rw [show s+1+i=s+i+1 by omega]
  have w : (s+i+1).descFactorial (s+1)=(s+i+1)*(s+i).descFactorial s :=
    Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos i) (by rw [k];ring)
  rw [w]; push_cast; rfl

theorem weightInc (s : ℕ) (f : Fn) : weight 0 (s+1) f = lin 0 (weight 0 s f) := by
  funext t
  simp only [weight,lin,pow_succ',mul_assoc]

theorem headWeight (hf : ContDiff ℝ ∞ f) (s i : ℕ) :
    iteratedDeriv (s+i) (weight 0 s f) 0 = down s i * iteratedDeriv i f 0 := by
  induction s with
  | zero =>
    rw [show weight 0 0 f=f by funext t; simp [weight]]
    simp [down]
  | succ s ih =>
    rw [Nat.succ_add,weightInc,dzero _ _ (w_smooth _ _ hf),ih,down_succ,Nat.cast_add,mul_assoc]

theorem scale_ne (s r : ℕ) : scale s r ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  have hd : down s i.val ≠ 0 := by
    induction s with
    | zero => simp [down]
    | succ s ih => rw [down_succ]; exact mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero (s+i.val)) ih
  exact hd

def factorRow (x : ℝ) (i j : Fin r) : ℂ :=
  (if i=j then (x:ℂ) else 0) + if i.val=j.val+1 then (i.val:ℂ) else 0

theorem factorRowDet (x : ℝ) :
    (show Sq r from factorRow x).det=(x:ℂ)^r := by
  rw [det_of_lowerTriangular]
  · simp [factorRow]
  intro i j hij
  have hh : i.val < j.val := hij
  simp [factorRow,Fin.ne_of_val_ne hh.ne,show i.val≠j.val+1 by omega]

theorem stepBlock {v : Fin r → Fn} (hv : ∀ i, ContDiff ℝ ∞ (v i)) (x : ℝ) :
    block (fun j => lin 0 (v j)) 0 x = (show Sq r from factorRow x) * block v 0 x := by
  ext i j
  simp only [block,zero_add,Matrix.mul_apply,factorRow,add_mul,Finset.sum_add_distrib,
    ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  obtain ⟨i,hi⟩ := i
  cases i with
  | zero => simp [lin]
  | succ i =>
    let k : Fin r := ⟨i,by omega⟩
    have e (l : Fin r) : (⟨i+1,hi⟩:Fin r).val=l.val+1 ↔ l=k := by
      simp only [k,Fin.ext_iff];omega
    simp only [e,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    simp [k,d_lin 0 (hv j)]

theorem weightDet {v : Fin r → Fn} (hv : ∀ i, ContDiff ℝ ∞ (v i)) (x : ℝ) (s : ℕ) :
    (block (fun j => weight 0 s (v j)) 0 x).det =
      (x:ℂ)^(r*s) * (block v 0 x).det := by
  induction s with
  | zero =>
    have h (j) : weight 0 0 (v j)=v j := by funext t;simp [weight]
    simp [h]
  | succ s ih =>
    simp only [weightInc]
    rw [stepBlock (fun j => w_smooth _ _ (hv j)),det_mul,factorRowDet,ih,
      Nat.mul_succ,pow_add]
    ring

theorem highDet {v : Fin r → Fn} (hv : ∀ i, ContDiff ℝ ∞ (v i)) (s : ℕ) :
    (block (fun j => weight 0 s (v j)) s 0).det =
      scale s r * (block v 0 0).det := by
  rw [scale,←det_mul_column (fun i : Fin r => down s i.val)]
  congr 1
  ext i j
  simp only [block,headWeight (hv j),of_apply,zero_add]
end Osc
