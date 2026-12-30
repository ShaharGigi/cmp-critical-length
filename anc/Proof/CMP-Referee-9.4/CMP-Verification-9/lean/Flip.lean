import Transfer
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
open Matrix Finset
noncomputable section
namespace Next75
variable {n : ℕ}
def alt (i : Fin (n+1)) : ℝ := (-1:ℝ)^i.val

def energy (G : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (s : Fin (n+1) → ℝ) :=
  ∑ i, ∑ j, s i * s j * G⁻¹ i j

theorem cofactor (G : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (i j : Fin (n+1)) :
    alt i * alt j * G⁻¹ i j = (G.submatrix j.succAbove i.succAbove).det / G.det := by
  rw [Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,Matrix.adjugate_fin_succ_eq_det_submatrix,
      Ring.inverse_eq_inv,pow_add]
  have eq (k : Fin (n+1)) : ((-1:ℝ)^k.val)^2 = 1 := by
    rw [←pow_mul,Nat.mul_comm,pow_mul];norm_num
  unfold alt
  calc
    _ = ((-1:ℝ)^i.val)^2 * ((-1:ℝ)^j.val)^2 *
        ((G.submatrix j.succAbove i.succAbove).det / G.det) := by rw [div_eq_mul_inv]; ring
    _ = _ := by rw [eq,eq,one_mul,one_mul]

theorem flip_block (G : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (hG : 0 < G.det)
    (b : Fin (n+1) → Bool) (u v : Fin (n+1)) (hu : b u ≠ b v)
    (neg : ∀ i j, b i ≠ b j → (G.submatrix j.succAbove i.succAbove).det < 0) :
    energy G alt < energy G (fun i => if b i then -alt i else alt i) := by
  let y := fun i => if b i then -alt i else alt i
  have ls (i j : Fin (n+1)) (h : b i ≠ b j) :
      alt i * alt j * G⁻¹ i j < y i * y j * G⁻¹ i j := by
    have he : y i * y j * G⁻¹ i j = -(alt i * alt j * G⁻¹ i j) := by
      unfold y; cases a : b i <;> cases d : b j <;> simp_all only [Bool.false_eq_true,
        ↓reduceIte,ne_eq,not_true_eq_false] <;> ring
    rw [he,cofactor]
    linarith [div_neg_of_neg_of_pos (neg i j h) hG]
  have lw (i j : Fin (n+1)) : alt i * alt j * G⁻¹ i j ≤ y i * y j * G⁻¹ i j := by
    by_cases h : b i = b j
    · unfold y;rw [h];split <;> simp
    · exact (ls i j h).le
  unfold energy
  apply sum_lt_sum (fun i _ => sum_le_sum (fun j _ => lw i j))
  exact ⟨u,mem_univ _, sum_lt_sum (fun j _ => lw u j) ⟨v,mem_univ _,ls u v hu⟩⟩

-- In the Desnanot-Jacobi relation the two neighboring even orders do not vanish.
theorem simple_root (f d dd p q : ℝ) (h : f*dd-d^2=p*q)
    (hf : f=0) (hp : p ≠ 0) (hq : q ≠ 0) : d ≠ 0 := by
  intro hd
  rw [hf,hd] at h
  exact (mul_ne_zero hp hq) (by linarith)
end Next75
