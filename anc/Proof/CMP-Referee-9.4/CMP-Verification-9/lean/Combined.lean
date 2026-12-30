import Transfer
import Leakage
/- Join the analytic estimates to the complex phase conclusion.
The pointwise disk estimate and the small-band Poincare inequality are inputs. -/
open Finset
namespace Audit75
variable {I J : Type} [Fintype I] [Fintype J]

structure Pole (m : ℕ) (x β : I → ℝ) (A c z D : ℝ) where
  B : ℝ
  T : ℝ
  N : ℝ
  M : ℝ
  npos : 0 < N
  zinside : z^2 < 1
  offsites : ∀ i, x i ≠ z
  reproduction : B = ∑ i, β i / (x i - z)
  moment : T = A + 2*z*B + z^2*N
  triangle : A ≤ 2*(T+N)
  defect : D = (∑ i, β i / (x i-z)^2)-N
  poincare : c ≤ 7/5 → Real.pi^2*N ≤ (2*c)^2*T
  g : ℝ → ℝ
  cont : Continuous g
  mass : M = c/Real.pi * (∫ t in (-(4/3):ℝ)..(4/3), g t)
  disk : ∀ t : ℝ, |t| ≤ 4/3 → g t ≤ N *
      Real.exp (2*(c*Constants75.q |t| + (m:ℝ)*Real.log (Constants75.rho |t|)))
  outside : (4/3)^2*(N-M) ≤ T

theorem pole_bound (m : ℕ) (x β : I → ℝ) (A c z D : ℝ) (p : Pole m x β A c z D)
    (hm : 3*c ≤ (m:ℝ)) (hc : 0 < c) (hA : 0 < A) (ha : A = ∑ i, β i) (hx : ∀ i, (x i)^2 ≤ 1)
    (hp : ∀ i, 0 ≤ β i) : A/20 < D := by
  have ht : 11*p.N < 9*p.T := by
    rcases le_total c (7/5) with h|h
    · exact Constants75.small_moment c p.N p.T hc h p.npos (p.poincare h)
    · have hle := Constants75.many_zeros m c p.N hc p.npos hm p.g p.cont p.disk
      rw [← p.mass] at hle
      exact Constants75.large_moment c p.N p.T p.M h p.npos hle p.outside
  rw [p.defect]
  exact centered_defect x β z A p.B p.T p.N p.offsites hx p.zinside hp ha
    p.reproduction p.moment hA p.triangle ht

-- t is log bandwidth and b i t is the effective weight at site i.
theorem transfer_from_estimates [DecidableEq I] (x : I → ℝ) (hx : ∀ i, (x i)^2 ≤ 1)
    (a c : ℝ) (hac : a ≤ c) (m : ℕ) (hm : 3*Real.exp c ≤ (m : ℝ)) (b : I → ℝ → ℝ)
    (hcont : ∀ i, Continuous (b i)) (h0 : ∀ i, 0 < b i a)
    (A : ℝ → ℝ) (z D : ℝ → J → ℝ)
    (hA : ∀ t ∈ Set.Icc a c, 0 < A t)
    (ha : ∀ t ∈ Set.Icc a c, A t = ∑ i, b i t)
    (p : ∀ t, t ∈ Set.Icc a c → ∀ j, Pole m x (fun i => b i t) (A t) (Real.exp t) (z t j) (D t j))
    (single : ∀ t ∈ Set.Icc a c, ∀ i : I, ∃ (E : ℝ) (r : J → ℝ),
      0 < E ∧ E = (∑ k, b k t * (if i = k then 1 else 0)) - ∑ j, D t j * (r j)^2)
    (y : I → ℂ) (r : J → ℂ) (E : ℝ)
    (hy : ∀ i, ‖y i‖ ≤ 1)
    (h : E = (∑ i, b i c * ‖y i‖^2) - ∑ j, D c j * ‖r j‖^2) :
    (∀ i, 0 < b i c) ∧ (∀ j, A c /20 < D c j) ∧
    E ≤ A c ∧ (E = A c → (∀ j, r j = 0) ∧ ∀ i, ‖y i‖ = 1) := by
  have pd (t : ℝ) (ht : t ∈ Set.Icc a c) (hw : ∀ i, 0 ≤ b i t) (j : J) :=
    pole_bound m x (fun i => b i t) (A t) (Real.exp t) (z t j) (D t j)
      (p t ht j) (by linarith [Real.exp_le_exp.mpr ht.2]) (Real.exp_pos _) (hA t ht) (ha t ht) hx hw
  have hp : ∀ i, 0 < b i c := by
    apply propagate b a c hac hcont h0
    intro t ht hw i
    obtain ⟨U,v,hu,hv⟩ := single t ht i
    apply singleton_weight (fun i => b i t) (D t) v U i hu _ hv
    intro j
    linarith [pd t ht hw j,hA t ht]
  have hc : c ∈ Set.Icc a c := Set.right_mem_Icc.mpr hac
  have hd := pd c hc (fun i => (hp i).le)
  refine ⟨hp,hd,?_⟩
  rw [ha c hc]
  apply phase_budget (fun i => b i c) (D c) y r E hp _ hy h
  intro j
  linarith [hd j,hA c hc]
end Audit75
