import FourierStep
import Inertia
open scoped RealInnerProductSpace
noncomputable section
namespace CMP6.Fourier
set_option maxHeartbeats 750000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {a : ℕ}
variable (R : ℂ →ₗ[ℝ] ℝ)

-- R may be real or imaginary part. Normalization uses a common factor
-- (the omitted Fourier measure 1/2) on all coordinates.
def val (n : ℕ) (q : ℝ → ℂ) := R (phase n q)
def entry (q : ℝ → ℂ) (n : ℕ) := W n * val R (n+1) q

theorem update {q : ℝ → ℂ} (hq : Continuous q) (n : ℕ) (x : ℝ) :
    D n * (val R (n+1) (advance x q) - val R (n+1) q) =
    -x * (val R n q+val R (n+2) q) := by
  have h := neighbors hq n x
  rw [←Complex.real_smul,←Complex.ofReal_neg,←Complex.real_smul] at h
  have hu := congrArg R h
  simpa only [map_smul,map_add,map_sub,smul_eq_mul,val] using hu

def run (x : ℝ) (q : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => q
  | n+1 => advance x (run x q n)

theorem run_cont {q : ℝ → ℂ} (hq : Continuous q) (x : ℝ) (j : ℕ) :
    Continuous (run x q j) := by
  induction j with
  | zero => exact hq
  | succ _ ih => exact advance_cont ih _

theorem vanishes {q : ℝ → ℂ} (hq : Continuous q) (x : ℝ) (m : ℕ)
    (h : ∀ i ≤ m, moment i q=0) (j i : ℕ) (hi : i+j ≤ m) : moment i (run x q j)=0 := by
  induction j generalizing i with
  | zero => exact h i (by omega)
  | succ j ih =>
    exact truncate (run_cont hq x j) x i (fun k hk => ih k (by omega)) i le_rfl

variable (A : Jacobi a H)
theorem one_step {q : ℝ → ℂ} (hq : Continuous q) (x : ℝ) (h0 : moment a q=0)
    (v : H) (hv : ∀ i, ⟪A.e i,v⟫=entry R q (a+i)) (i : ℕ) :
    ⟪A.e i,A.L x v⟫=entry R (advance x q) (a+i) := by
  rw [Jacobi.apply_L,inner_sub_right,real_inner_smul_right,hv]
  unfold entry
  cases i with
  | zero =>
    have h := A.first v
    rw [hv,entry,mul_div_cancel_left₀ _ (wp _).ne'] at h
    have hz : val R a q=0 := by simp [val,phase,h0]
    have he := update R hq a x
    rw [hz,zero_add] at he
    rw [Nat.add_zero]
    apply mul_left_cancel₀ (wp a).ne'
    rw [mul_sub,←mul_assoc,←sq,ws,mul_left_comm (W a) x,h,←mul_assoc,←sq,ws]
    linarith
  | succ j =>
    have h := A.row v j
    rw [hv,hv,entry,entry,←Nat.add_assoc a j 2,
      mul_div_cancel_left₀ _ (wp _).ne',mul_div_cancel_left₀ _ (wp _).ne'] at h
    rw [←Nat.add_assoc a j 1]
    apply mul_left_cancel₀ (wp (a+j+1)).ne'
    rw [mul_sub,←mul_assoc,←sq,ws,mul_left_comm (W (a+j+1)) x,h,←mul_assoc,←sq,ws]
    linarith [update R hq (a+j+1) x]

theorem coordinates {q : ℝ → ℂ} (hq : Continuous q) (x : ℝ) (b : ℕ)
    (h0 : ∀ i ≤ a+b, moment i q=0)
    (f : H) (hf : ∀ i, ⟪A.e i,f⟫=entry R q (a+i))
    (j : ℕ) (hj : j ≤ b+1) (i : ℕ) :
    ⟪A.e i,(A.L x ^ j) f⟫=entry R (run x q j) (a+i) := by
  induction j generalizing i with
  | zero => simpa [run] using hf i
  | succ j ih =>
    rw [pow_succ',Module.End.mul_apply]
    exact one_step R A (run_cont hq x j) x (vanishes hq x (a+b) h0 j a (by omega)) _
      (ih (by omega)) _

theorem annihilates {q : ℝ → ℂ} (hq : Continuous q) (x : ℝ) (b : ℕ)
    (h0 : ∀ i ≤ a+b, moment i q=0)
    (f : H) (hf : ∀ i, ⟪A.e i,f⟫=entry R q (a+i)) :
    ∀ j < b, ⟪(A.L x ^ j) (A.e 0),f⟫=0 := by
  intro j hj
  rw [SplitTest.move_pow _ (A.symmetric x),coordinates R A hq x b h0 f hf j (by omega)]
  simp [entry,val,phase,vanishes hq x (a+b) h0 j (a+1) (by omega)]

def paired (R : ℂ →ₗ[ℝ] ℝ) (q r : ℝ → ℂ) (n : ℕ) :=
  (2*(n:ℝ)+1)*val R n q * val R n r

-- Full Parseval input includes all frequencies, including the discarded part.
theorem null_power {q : ℝ → ℂ} (hq : Continuous q) (x : ℝ) (b : ℕ)
    (h0 : ∀ i ≤ a+b, moment i q=0)
    (f : H) (hf : ∀ i, ⟪A.e i,f⟫=entry R q (a+i))
    (horth : HasSum (paired R (run x q b) (run x q (b+1))) 0) :
    ⟪(A.L x ^ (2*b+1)) f,f⟫=0 := by
  let z := paired R (run x q b) (run x q (b+1))
  have hz : ∑ i ∈ Finset.range (a+1), z i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hi' := Finset.mem_range.mp hi
    simp [z,paired,val,phase,vanishes hq x (a+b) h0 b i (by omega)]
  have ht : HasSum (fun i => z (i+(a+1))) 0 := by
    have hw : HasSum z 0 := horth
    rw [←hasSum_nat_add_iff' (a+1),hz,sub_zero] at hw
    exact hw
  have hp := A.e.hasSum_inner_mul_inner ((A.L x ^ b) f) ((A.L x ^ (b+1)) f)
  have he (i : ℕ) : ⟪(A.L x ^ b) f,A.e i⟫*⟪A.e i,(A.L x ^ (b+1)) f⟫=z (i+(a+1)) := by
    rw [real_inner_comm (A.e i),coordinates R A hq x b h0 f hf b (by omega),
        coordinates R A hq x b h0 f hf (b+1) (by omega)]
    unfold z paired entry
    rw [show i+(a+1)=a+i+1 by omega,mul_mul_mul_comm,←sq,ws,D]
    push_cast;ring
  simp_rw [he] at hp
  rw [show 2*b+1=(b+1)+b by omega,pow_add,Module.End.mul_apply,SplitTest.move_pow _ (A.symmetric x)]
  exact hp.unique ht
end CMP6.Fourier
