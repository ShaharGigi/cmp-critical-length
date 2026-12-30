import FullCMP
open CMP7 CMP8 Set
noncomputable section
namespace CMP9
set_option maxHeartbeats 800000
variable {m k : ℕ} {f : RF} {S : Set ℝ} {a b : ℝ}

def EC (m : ℕ) (S : Set ℝ) : Prop :=
  ∀ f : RF, Trig m f → Zeros f S (2*m+2) → f=0

theorem hull (h : Zeros f S k) (hk : 0<k) :
    ∃ a ∈ S, ∃ b ∈ S, a ≤ b ∧ Zeros f (Icc a b) k := by
  induction h with
  | nil => omega
  | @cons S x i r hx hv ht ih =>
    by_cases hr : r=0
    · subst r
      exact ⟨x,hx,x,hx,le_rfl,.cons ⟨le_rfl,le_rfl⟩ hv (.nil _)⟩
    obtain ⟨u,hu,v,hv',_,hz⟩ := ih (by omega)
    exact ⟨x,hx,v,hv'.1,hv'.2.le,.cons ⟨le_rfl,hv'.2.le⟩ hv
      (z_mono hz (fun _ h => ⟨⟨hu.2.le.trans h.1,h.2⟩,hu.2.trans_le h.1⟩))⟩

theorem short_set (h : ∀ a ∈ S, ∀ b ∈ S, b-a < xi m) : EC m S := by
  intro f hf hz
  obtain ⟨a,ha,b,hb,hab,H⟩ := hull hz (by omega)
  obtain ⟨L,hL,hu⟩ := exists_between (h a ha b hb)
  have good := (length_set (all_admissible m) L).mpr ⟨by linarith,hu⟩
  exact good.2 a _ hf (z_mono H (Icc_subset_Icc le_rfl (by linarith)))

theorem no_pair (h : EC m S) (ha : a ∈ S) (hb : a+xi m ∈ S) : False := by
  obtain ⟨f,hf,hn,hz,hv⟩ := real_witness m
  have h0 : Zeros f {0,xi m} (2*m+2) := by
    rw [show 2*m+2=2*m+1+(0+1+0) by omega]
    exact .cons (by simp) hz (.cons ⟨by simp,(first m).1.1⟩ (jet_one hv) (.nil _))
  have hh := z_translate (-a) (T:=S) h0 (by
    intro t ht
    rcases ht with ht|ht
    · change t=0 at ht
      simpa [ht] using ha
    change t=xi m at ht
    simpa [ht,add_comm] using hb)
  have he := h _ (to_trig (member_shift hf (-a))) hh
  apply hn
  funext u
  simpa using congrFun he (u+a)

-- This is the interval convention of Definition 1 in Carnicer, Mainar and Peña.
theorem interval_criterion (m : ℕ) (h : OrdConnected S) :
    EC m S ↔ ¬∃ a : ℝ, Icc a (a+lengthCMP m) ⊆ S := by
  rw [trig_cmp (all_admissible m)]
  constructor
  · rintro he ⟨a,ha⟩
    have hp : a ≤ a+xi m := le_add_of_nonneg_right (first m).1.1.le
    exact no_pair he (ha (left_mem_Icc.mpr hp)) (ha (right_mem_Icc.mpr hp))
  intro hn
  apply short_set
  intro a ha b hb
  by_contra! ht
  exact hn ⟨a,(Icc_subset_Icc le_rfl (show a+xi m ≤ b by linarith)).trans (h.out ha hb)⟩
end CMP9
