import ConcreteGeometry
import FourierConclusion
open Real CMP6 CMP6.Fourier
open scoped ComplexConjugate RealInnerProductSpace
noncomputable section
namespace CMP7
set_option maxHeartbeats 900000
variable {a b m : ℕ} {x u : ℝ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
theorem tail_jets (A : Jacobi a H) (f : H)
    (hf : ∀ i < b, ⟪A.e i,f⟫=0) (x : ℝ) :
    ∀ j < b, ⟪(A.L x^j) (A.e 0),f⟫=0 := by
  have hv (j i : ℕ) (h : i+j < b) : ⟪A.e i,(A.L x ^ j) f⟫=0 := by
    induction j generalizing i with
    | zero => exact hf i h
    | succ j ih =>
      rw [pow_succ',Module.End.mul_apply,Jacobi.apply_L,inner_sub_right,real_inner_smul_right,
        ih i (by omega)]
      have hz : ⟪A.e i,A.J ((A.L x ^ j) f)⟫=0 := by
        cases i with
        | zero =>
          have hh := A.first ((A.L x ^ j) f)
          rw [ih 1 (by omega),zero_div] at hh
          exact (mul_eq_zero.mp hh).resolve_left (wp _).ne'
        | succ i =>
          have hh := A.row ((A.L x ^ j) f) i
          rw [ih i (by omega),ih (i+2) (by omega),zero_div,zero_div,zero_add] at hh
          exact (mul_eq_zero.mp hh).resolve_left (wp _).ne'
      rw [hz,mul_zero,sub_zero]
  intro j hj
  rw [SplitTest.move_pow _ (A.symmetric x)]
  exact hv _ _ (by omega)

theorem growing_power [CompleteSpace H] (hm : 161 ≤ m) (hb : 2 ≤ b)
    (hs : a+b=m) (hab : b ≤ a) (hu : 0 < u) (hl : u ≤ xi m)
    (A : Jacobi a H) (hc : IsCompactOperator A.J)
    (f : H) (hne : f ≠ 0) (hf : ∀ i < b, ⟪A.e i,f⟫=0) :
    0 < ⟪(A.L u ^ (2*b+1)) f,f⟫ := by
  obtain ⟨x,hx,_,p,⟨G⟩⟩ := geometry hm hb hs hab
  exact A.transfer hc hu (hl.trans hx.le) _ ⟨b,rfl⟩ f
    (compression G.layout A hc f hne (tail_jets A f hf x))

-- All root and operator inputs have been discharged.
theorem growing_fourier {q : ℝ → ℂ} (hm : 161 ≤ m) (hb : 2 ≤ b) (hb' : 2*b ≤ m)
    (hu : 0 < u) (hl : u ≤ xi m)
    (hq : Continuous q) (hn : ∃ w, transform q w ≠ 0)
    (hj : ∀ i ≤ m, iteratedDeriv i (transform q) 0=0) :
    (∀ n ≤ b+1, ∀ w : ℝ, (w:ℂ)^n*transform (run u q n) w =
      ((w:ℂ)-u)^n*transform q w) ∧
    0 < (∫ t in (-1:ℝ)..1, run u q b t * conj (run u q (b+1) t)).re := by
  obtain ⟨x,hx,_,p,⟨G⟩⟩ := geometry (a:=m-b) hm hb (by omega) (by omega)
  exact fourier_positive G hu (hl.trans hx.le) hq hn (fun i hi => hj i (by omega))
end CMP7
