import Textbook
import Statement

/-!
An interface audit. The specification is imported before the project.
The equivalences for zero counts and interpolation hold on arbitrary sets.
Only the length criterion requires an interval.
-/

open CMP7 CMP8 CMP9 Polynomial Finset
noncomputable section
namespace Referee
set_option maxHeartbeats 1800000
variable {m n : ℕ} {S : Set ℝ} {f : ℝ → ℝ}

theorem space_iff : Textbook.space m f ↔ Trig m f := by
  have e (p : Polynomial ℝ) : p.natDegree ≤ m ↔ p.degree < ↑(m+1) := by
    by_cases h : p = 0
    · rw [h,natDegree_zero,degree_zero];exact iff_of_true (Nat.zero_le _) (WithBot.bot_lt_coe _)
    exact Nat.lt_succ_iff.symm.trans (natDegree_lt_iff_degree_lt h)
  simp only [Textbook.space,Trig,e]

-- A large witness can end part way through a jet or between two nodes.
theorem take (h : Zeros f S n) {k : ℕ} (hk : k ≤ n) : Zeros f S k := by
  induction h generalizing k with
  | nil => rw [show k=0 by omega];exact .nil _
  | @cons S x j l hx hv _ ih =>
    by_cases h0 : k=0
    · subst k;exact .nil _
    by_cases h1 : k ≤ j+1
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
      exact .cons hx (fun i hi => hv i (by omega)) (.nil _)
    have hh := ih (show k-(j+1) ≤ l by omega)
    rw [show k=j+1+(k-(j+1)) by omega]
    exact .cons hx hv hh

theorem unpack (h : Zeros f S n) :
    ∃ (s : Finset ℝ) (w : ℝ → ℕ), (∀ t ∈ s, t ∈ S) ∧ (∀ t ∈ s, 0 < w t) ∧
      (∀ t ∈ s, jets (w t) t f) ∧ (∑ t ∈ s, w t)=n := by
  classical
  induction h with
  | nil => exact ⟨∅,0,by simp⟩
  | @cons S x j l hx hv _ ih =>
    obtain ⟨s,w,hs,hp,hz,he⟩ := ih
    have hn : x ∉ s := fun ht => lt_irrefl x (hs x ht).2
    let v := Function.update w x (j+1)
    have vx : v x = j+1 := Function.update_self _ _ _
    have vt (t : ℝ) (ht : t ∈ s) : v t = w t :=
      Function.update_of_ne (fun eq : t=x => hn (eq ▸ ht)) _ _
    refine ⟨insert x s,v,?_,?_,?_,?_⟩
    · intro t ht
      rcases mem_insert.mp ht with rfl|ht
      · exact hx
      exact (hs t ht).1
    · intro t ht
      rcases mem_insert.mp ht with rfl|ht
      · rw [vx];omega
      rw [vt t ht];exact hp t ht
    · intro t ht
      rcases mem_insert.mp ht with rfl|ht
      · rw [vx];exact hv
      rw [vt t ht];exact hz t ht
    rw [sum_insert hn,vx,sum_congr (s₂:=s) rfl vt,he]

theorem bound_iff : Textbook.zeroBound m S ↔ EC m S := by
  constructor
  · intro h f hf hz
    by_contra hn
    obtain ⟨s,w,hs,hp,hj,he⟩ := unpack hz
    have := h _ (space_iff.mpr hf) hn s w hs hp hj
    omega
  intro h f hf hn s w hs hp hj
  by_contra! ht
  exact hn (h f (space_iff.mp hf) (take (node_count hs hp hj) (by omega)))

theorem interpolation_iff : Textbook.interpolation m S ↔ Hermite m S := by
  simp only [Textbook.interpolation,Hermite,space_iff,Index]

-- Zero data are enough for the reverse implication, without connectedness.
theorem arbitrary_set : Textbook.interpolation m S ↔ Textbook.zeroBound m S := by
  rw [interpolation_iff,bound_iff]
  refine ⟨?_,solve⟩
  intro h f hf hz
  obtain ⟨s,w,hs,hp,hj,he⟩ := unpack hz
  have h0 : Trig m 0 := ⟨0,0,by rw [degree_zero];exact WithBot.bot_lt_coe _,by rw [degree_zero];exact WithBot.bot_lt_coe _,by simp⟩
  have hd (i : ℕ) : iteratedDeriv i (0:RF) = 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [iteratedDeriv_succ,ih]
      exact funext fun x => (hasDerivAt_const x (0:ℝ)).deriv
  exact (h s w hs hp he 0).unique
    ⟨hf,fun j => hj _ j.1.property _ j.2.isLt⟩ ⟨h0,fun j => by rw [hd];rfl⟩

theorem length_eq (m : ℕ) : Textbook.length m = lengthCMP m := by
  simp only [Textbook.length,lengthCMP,bound_iff,EC,GoodLength]

theorem term_eq (m : ℕ) {x : ℝ} (hx : 0 < x) (k : ℕ) :
    Textbook.term m x k = (x/2)^((m:ℝ)+1/2) * besselTerm m x k := by
  rw [Textbook.term,besselTerm,Real.rpow_add (by positivity : 0<x/2),
    show (2:ℝ)*k=((2*k:ℕ):ℝ) by push_cast;rfl,Real.rpow_natCast,pow_mul]
  rw [show (m:ℝ)+1/2+k+1=(m:ℝ)+k+3/2 by ring]
  rw [show -x^2/4=(-1)*(x/2)^2 by ring,mul_pow]
  ring

theorem actual_sum (m : ℕ) {x : ℝ} (hx : 0<x) :
    HasSum (Textbook.term m x) (besselJ m x) := by
  rw [funext (term_eq m hx),besselJ]
  exact (bessel_summable m x).hasSum.mul_left _

theorem critical_length_thm (m : ℕ) : Textbook.claim m := by
  have eq : {x : ℝ | 0 < x ∧ HasSum (Textbook.term m x) 0} =
      {x : ℝ | 0 < x ∧ besselJ m x = 0} := by
    ext x
    exact ⟨fun h => ⟨h.1,(actual_sum m h.1).unique h.2⟩,
      fun h => ⟨h.1,by rw [←h.2];exact actual_sum m h.1⟩⟩
  rw [Textbook.claim,eq,length_eq]
  refine ⟨fun _ hx => (actual_sum m hx).summable,(CMP9.cmp m).1,fun I h => ⟨?_,arbitrary_set⟩⟩
  rw [bound_iff]
  exact interval_criterion m h
end Referee
