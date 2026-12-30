import Envelopes
import Interpolate
open scoped RealInnerProductSpace
open Finset
noncomputable section
namespace CMP
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 1024

def decay : ℝ := ((93:ℝ)/25*(79/50))^303*(11/16)^150*(2/7)^397

theorem decay_bound (b : ℕ) (hb : 500 ≤ b) (D : ℝ)
    (hD : D^500 ≤ decay^b) : 2700*(b:ℝ)*D < 1 := by
  have hn : 0 ≤ decay := by unfold decay;positivity
  have hle : D ≤ (97/100:ℝ)^b := by
    apply le_of_pow_le_pow_left₀ (n:=500) (by decide) (by positivity)
    apply hD.trans
    rw [←pow_mul,mul_comm,pow_mul]
    exact pow_le_pow_left₀ hn rate.le b
  have h := mul_le_mul_of_nonneg_left hle (show 0 ≤ 2700*(b:ℝ) by positivity)
  exact lt_of_le_of_lt h (geometric b hb)

-- This is the norm bound used for both the finite block and the asymptotic tail.
theorem strict_loss (mass S total A B E T : ℝ)
    (h0 : 0 ≤ mass) (h1 : mass ≤ S) (h2 : 0 ≤ total)
    (h3 : total*T ≤ A*B*E) (ht : 0 < T)
    (budget : S*(A*B*E)^2 < T^2) :
    mass * total^2 < 1 := by
  have h4 := pow_le_pow_left₀ (mul_nonneg h2 ht.le) h3 2
  have h5 := mul_le_mul h1 h4 (sq_nonneg _) (h0.trans h1)
  rw [mul_pow,←mul_assoc] at h5
  exact lt_of_mul_lt_mul_right (by rw [one_mul]; exact h5.trans_lt budget :
      mass*total^2*T^2 < 1*T^2) (sq_nonneg T)

variable {I J : Type} [Fintype I]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

-- Conditional on the operator model and the explicitly stated estimates.
theorem from_budget (L U : H →ₗ[ℝ] H) (P : H →ₗ[ℝ] (I → ℝ)) (W : (I → ℝ) →ₗ[ℝ] H)
    (sym : ∀ u v, ⟪L u,v⟫ = ⟪u,L v⟫)
    (inv : ∀ u, L (U u)=u) (inj : Function.Injective L)
    (pos : ∀ v, P v = 0 → v ≠ 0 → 0 < ⟪L v,v⟫)
    (e f : H) (hf : f ≠ 0) (b : ℕ)
    (tail : ∀ j < b, ⟪(L^j) e,f⟫=0)
    (spanW : ∀ z, ∃ c : Fin b → ℝ, W z = ∑ i, c i • ((U^(i.val+2)) e))
    (mu : J → ℝ) (hmu : ∀ j, 0 ≤ mu j) (hs : Summable mu)
    (A : J → I → ℝ) (M : I → ℝ) (hA : ∀ j i, |A j i| ≤ M i)
    (Mpos : ∀ i, 0 ≤ M i)
    (S X Y Z T : ℝ) (ht : 0 < T) (mass : (∑' j, mu j) ≤ S)
    (envelope : (∑ i, M i)*T ≤ X*Y*Z)
    (budget : S*(X*Y*Z)^2 < T^2)
    (weight : ℝ) (hw : 0 < weight)
    (repr : ∀ z, ⟪L (W z),W z⟫ ≤ weight*((∑' j, mu j*(∑ i, A j i * z i)^2) -
          ∑ i, (z i)^2)) :
    0 < ⟪(L^(2*b+1)) f,f⟫ := by
  have loss := strict_loss _ _ _ _ _ _ _ (tsum_nonneg hmu) mass
    (sum_nonneg fun i _ => Mpos i) envelope ht budget
  exact positive_tail L U P W sym inv inj pos e f hf b tail spanW mu hmu hs A M hA
    loss weight hw repr
end CMP
