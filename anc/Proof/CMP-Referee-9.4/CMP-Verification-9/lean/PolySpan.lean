import Green
import Assembly
open Polynomial Finset
noncomputable section
namespace CMP6.Poly
set_option maxHeartbeats 700000
def Fits (n : ℕ) (f : ℝ → ℝ) := ∃ P : ℝ[X], P.natDegree ≤ n ∧ ∀ x, P.eval x=f x

theorem constant (n : ℕ) (c : ℝ) : Fits n (fun _ => c) :=
  ⟨C c,by simp,fun x => eval_C⟩
theorem identity : Fits 1 id := ⟨X,by simp,fun x => eval_X⟩
variable {n m : ℕ} {f g : ℝ → ℝ}
theorem Fits.widen (hf : Fits n f) (h : n ≤ m) : Fits m f := by
  obtain ⟨F,hF,eF⟩ := hf
  exact ⟨F,hF.trans h,eF⟩
theorem Fits.times (hf : Fits n f) (hg : Fits m g) : Fits (n+m) (fun x => f x*g x) := by
  obtain ⟨F,hF,eF⟩ := hf
  obtain ⟨G,hG,eG⟩ := hg
  exact ⟨F*G,natDegree_mul_le.trans (Nat.add_le_add hF hG),fun x => by rw [eval_mul,eF,eG]⟩
theorem Fits.plus (hf : Fits n f) (hg : Fits n g) : Fits n (fun x => f x+g x) := by
  obtain ⟨F,hF,eF⟩ := hf
  obtain ⟨G,hG,eG⟩ := hg
  exact ⟨F+G,(natDegree_add_le _ _).trans (max_le hF hG),fun x => by rw [eval_add,eF,eG]⟩
theorem Fits.minus (hf : Fits n f) (hg : Fits n g) : Fits n (fun x => f x-g x) := by
  obtain ⟨F,hF,eF⟩ := hf
  obtain ⟨G,hG,eG⟩ := hg
  exact ⟨F-G,(natDegree_sub_le _ _).trans (max_le hF hG),fun x => by rw [eval_sub,eF,eG]⟩
theorem Fits.div (hf : Fits n f) (c : ℝ) : Fits n (fun x => f x/c) := by
  simpa only [div_eq_mul_inv,Nat.add_zero] using hf.times (constant 0 c⁻¹)
theorem Fits.scale (hf : Fits n f) (c : ℝ) : Fits n (fun x => c*f x) := by
  simpa only [Nat.zero_add] using (constant 0 c).times hf

theorem prod_linear (u : ℕ → ℝ → ℝ) (hu : ∀ j, Fits 1 (u j)) (m : ℕ) :
    Fits m (fun x => ∏ j ∈ range m, u j x) := by
  induction m with
  | zero => simpa using constant 0 1
  | succ m ih => simpa only [prod_range_succ] using ih.times (hu m)

theorem cheb (y z : ℝ) (m : ℕ) : Fits m (fun x => Audit.C (Audit.χ y z x) m) := by
  have ha : Fits 1 (Audit.χ y z) :=
    (constant 1 1).plus ((((constant 1 (1/3)).minus identity).scale 2).div _)
  induction m using Nat.twoStepInduction with
  | zero => simpa only [Audit.C] using constant 0 1
  | one => simpa only [Audit.C] using ha
  | more m h0 h1 =>
    have he := ((ha.scale 2).times h1).minus (h0.widen (by omega))
    simpa only [Audit.C,show 1+(m+1)=m+2 by omega] using he

theorem column {b p : ℕ} (N : Audit.Nodes b p) (i : ℕ) : Fits (b-1) (Audit.Q N i) := by
  have hm : Fits p (Audit.minus N i) := by
    unfold Audit.minus
    apply prod_linear (fun j x => (x-Audit.pole N.X (N.y (Audit.omitAt i j))) /
      (Audit.pole N.X (N.y i)-Audit.pole N.X (N.y (Audit.omitAt i j))))
    intro j
    exact (identity.minus (constant 1 _)).div _
  have hp : Fits (Audit.l b) (Audit.plus N i) := by
    unfold Audit.plus
    apply prod_linear (fun j x => (Audit.z N j-x)/(Audit.z N j-Audit.pole N.X (N.y i)))
    intro j
    exact ((constant 1 _).minus identity).div _
  rw [←Audit.fits N]
  exact (hm.times hp).times ((cheb _ _ _).div _)

theorem coefficients {b : ℕ} (hb : 0 < b) (h : Fits (b-1) f) :
    ∃ c : Fin b → ℝ, ∀ r, Jacobi.eval c r=f r := by
  obtain ⟨P,hP,hf⟩ := h
  refine ⟨fun i => P.coeff i,fun r => ?_⟩
  rw [←hf,eval_eq_sum_range,Jacobi.eval,Fin.sum_univ_eq_sum_range (fun i => P.coeff i*r^i)]
  symm
  apply sum_subset (range_mono (show P.natDegree+1 ≤ b by omega))
  intro i _ hi
  rw [mem_range] at hi
  rw [coeff_eq_zero_of_natDegree_lt (by omega),zero_mul]
end CMP6.Poly
