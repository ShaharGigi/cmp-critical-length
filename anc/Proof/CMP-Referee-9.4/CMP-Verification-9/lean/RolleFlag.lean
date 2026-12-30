import CountZeros
open Complex Polynomial CMP6.Fourier CMP7
open scoped ContDiff
noncomputable section
namespace CMP8
set_option maxHeartbeats 1200000

open Set

abbrev Levels := ℕ → RF → Prop
structure Flag (V : Levels) (n : ℕ) (b : ℝ) : Prop where
  smooth : ∀ k ≤ n, ∀ f, V k f → Sm f
  sub : ∀ k ≤ n, ∀ j ≤ k, ∀ f g, V k f → V j g → ∀ c : ℝ, V k (f-c • g)
  unique : ∀ k ≤ n, ∀ f, V k f → ∀ x ∈ Ioo 0 b, jets (k+1) x f → f=0
  sharp : ∀ k ≤ n, ∃ x ∈ Ioo 0 b, ∃ f, V k f ∧ jets k x f ∧ f≠0

def reduce (V : Levels) (h : RF) : Levels :=
  fun k w => ∃ f, V (k+1) f ∧ wr h f=w

variable {k n : ℕ} {V : Levels} {b x : ℝ} {f h : RF}

theorem jet_one (hz : f x=0) : jets 1 x f := by
  intro i hi;rw [show i=0 by omega,iteratedDeriv_zero];exact hz

theorem pivot_exists (H : Flag V n b) : ∃ h, V 0 h ∧ ∀ x ∈ Ioo 0 b, h x≠0 := by
  obtain ⟨_,_,h,hh,_,hne⟩ := H.sharp 0 (Nat.zero_le _)
  exact ⟨h,hh,fun x hx h0 => hne (H.unique 0 (Nat.zero_le _) h hh x hx (jet_one h0))⟩

theorem lift_zero (H : Flag V n b) (hk : k ≤ n) (hh : V 0 h) (hn : h x≠0)
    (hf : V k f) (hx : x ∈ Ioo 0 b) (hz : f x=0) (hw : wr h f=0) : f=0 := by
  apply H.unique k hk f hf x hx
  apply wr_gain (H.smooth 0 (Nat.zero_le _) _ hh) (H.smooth _ hk _ hf) hn hz
  rw [hw]
  intro j _
  have he (i : ℕ) : iteratedDeriv i (0:RF)=0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [iteratedDeriv_succ,ih]
      exact funext fun t => (hasDerivAt_const t (0:ℝ)).deriv
  rw [he];rfl

theorem reduce_flag (H : Flag V (n+1) b) (hh : V 0 h) (hn : ∀ t ∈ Ioo 0 b, h t≠0) :
    Flag (reduce V h) n b := by
  have sh := H.smooth 0 (Nat.zero_le _) _ hh
  constructor
  · rintro k hk _ ⟨f,hf,rfl⟩
    exact sm_wr sh (H.smooth _ (Nat.succ_le_succ hk) _ hf)
  · rintro k hk j hj _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩ c
    refine ⟨_,H.sub (k+1) (by omega) (j+1) (by omega) f g hf hg c,?_⟩
    exact wr_comb sh (H.smooth _ (by omega) _ hf) (H.smooth _ (by omega) _ hg) _
  · rintro k hk _ ⟨f,hf,rfl⟩ x hx hz
    let c := f x/h x
    have he : (f-c • h) x=0 := sub_eq_zero.mpr (div_mul_cancel₀ _ (hn x hx)).symm
    have hk' := Nat.succ_le_succ hk
    have ha := H.sub _ hk' 0 (Nat.zero_le _) f h hf hh c
    have had := wr_adjust sh (H.smooth _ hk' _ hf) c
    have hv : jets (k+1) x (wr h (f-c • h)) := by rwa [had]
    have hm := wr_gain sh (H.smooth _ hk' _ ha) (hn x hx) he hv
    have h0 := H.unique _ hk' _ ha x hx hm
    rw [←had,h0]
    have hd : deriv (0:RF)=0 := funext fun t => (hasDerivAt_const t (0:ℝ)).deriv
    rw [wr,hd,zero_mul,zero_mul,sub_zero]
  intro k hk
  obtain ⟨x,hx,f,hf,hf0,hf'⟩ := H.sharp _ (Nat.succ_le_succ hk)
  refine ⟨x,hx,wr h f,⟨f,hf,rfl⟩,wr_loss sh (H.smooth _ (by omega) _ hf) hf0,?_⟩
  exact fun he => hf' (lift_zero H (Nat.succ_le_succ hk) hh (hn x hx) hf hx
    (hf0 0 (Nat.zero_lt_succ _)) he)

theorem count_flag (H : Flag V n b) (hf : V n f) (hz : Zeros f (Ioo 0 b) (n+1)) : f=0 := by
  induction n generalizing V f with
  | zero =>
    obtain ⟨x,hx,h0⟩ := z_first hz (by omega)
    exact H.unique 0 le_rfl _ hf x hx (jet_one h0)
  | succ n ih =>
    obtain ⟨h,hh,hn⟩ := pivot_exists H
    obtain ⟨x,hx,h0,z⟩ := z_descend (H.smooth _ (Nat.zero_le _) _ hh)
      (H.smooth _ le_rfl _ hf) hn hz (Set.Subset.rfl) (by omega)
    have hw : wr h f=0 := ih (reduce_flag H hh hn) ⟨f,hf,rfl⟩ (z 0 hx.1)
    exact lift_zero H le_rfl hh (hn x hx) hf hx h0 hw
end CMP8
