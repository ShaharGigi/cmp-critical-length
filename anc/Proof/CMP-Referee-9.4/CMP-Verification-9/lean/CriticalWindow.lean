import RolleFlag
open Complex Polynomial CMP6.Fourier CMP7
open scoped ContDiff
noncomputable section
namespace CMP8
set_option maxHeartbeats 1200000

open Set
variable {m : ℕ} {L : ℝ}
def levels (m : ℕ) : Levels :=
  fun k f => RealMem (m+1) f ∧ jets (2*m+1-k) 0 f

theorem window_flag (H : Admissible m) : Flag (levels m) (2*m+1) (xi m) := by
  constructor
  · exact fun _ _ _ h => r_smooth h.1
  · intro k _ j hj f g hf hg c
    constructor
    · rw [sub_eq_add_neg,←neg_smul];exact r_add hf.1 (r_scale hg.1 _)
    intro i hi
    rw [d_comb (r_smooth hf.1) (r_smooth hg.1),hf.2 i hi,hg.2 i (by omega),mul_zero,sub_zero]
  · intro k hk f hf x hx hz
    exact r_unique (all_cuts H hx.1 hx.2 (r:=2*m+1-k) (s:=k+1) (by omega)) hf.1 hf.2 hz
  intro k hk
  have ht : 0<xi m := (first m).1.1
  have hx : xi m/2 ∈ Ioo 0 (xi m) := ⟨by linarith,by linarith⟩
  have he : 2*m+1-k+(k+1)=2*(m+1) := by omega
  obtain ⟨f,hf,ha,hb,hn⟩ := pivot_data (all_cuts H hx.1 hx.2 he) he
  exact ⟨_,hx,f,⟨hf,ha⟩,hb,hn⟩

theorem open_bound (H : Admissible m) {f : RF} (hm : RealMem (m+1) f)
    (hz : Zeros f (Ioo 0 (xi m)) (2*(m+1))) : f=0 := by
  rw [show 2*(m+1)=2*m+1+1 by omega] at hz
  exact count_flag (window_flag H) ⟨hm,by intro j hj;omega⟩ hz

def Good (m : ℕ) (L : ℝ) := 0<L ∧
  ∀ (a : ℝ) (f : RF), RealMem (m+1) f →
    Zeros f (Icc a (a+L)) (2*(m+1)) → f=0

theorem shorter (H : Admissible m) (hl : 0<L) (hu : L<xi m) : Good m L := by
  refine ⟨hl,?_⟩
  intro a f hf hz
  let c := a-(xi m-L)/2
  have hm : RealMem (m+1) (fun t => f (t+c)) := member_shift hf c
  have h0 := open_bound H hm (z_translate c hz (by
    intro x hx
    unfold c
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩))
  funext t
  have ht := congrFun h0 (t-c)
  simpa only [sub_add_cancel] using ht

theorem real_witness (m : ℕ) :
    ∃ f, RealMem (m+1) f ∧ f≠0 ∧ jets (2*m+1) 0 f ∧ f (xi m)=0 := by
  obtain ⟨p,q,hp,hq,hn,hb⟩ := pure_at_root (first m).1.1 (first m).1.2
  obtain ⟨t,ht⟩ := Function.ne_iff.mp hn
  change wave p q t ≠ 0 at ht
  let c := (wave p q t)⁻¹
  let g := c • wave p q
  have hg : Member (m+1) g := member_scale c ⟨p,q,hp,hq,rfl⟩
  refine ⟨reCLM ∘ g,member_re hg,?_,?_,?_⟩
  · intro he
    have hc : g t=1 := inv_mul_cancel₀ ht
    have hv : (g t).re=0 := congrFun he t
    rw [hc,one_re] at hv
    exact one_ne_zero hv
  · intro i hi
    rw [real_derivs _ (member_smooth hg)]
    unfold g
    rw [d_scale (wave_smooth _ _),hb.1 i hi,mul_zero,map_zero]
  change (c * wave p q (xi m)).re=0
  rw [show wave p q (xi m)=0 from hb.2 0 (by decide),mul_zero,zero_re]

theorem obstruct (hL : xi m ≤ L) : ¬Good m L := by
  intro h
  obtain ⟨f,hf,hn,hz,hx⟩ := real_witness m
  have ht : 0<xi m := (first m).1.1
  apply hn
  apply h.2 0 _ hf
  rw [zero_add,show 2*(m+1)=2*m+1+(0+1+0) by omega]
  exact .cons ⟨le_rfl,ht.le.trans hL⟩ hz (.cons ⟨⟨ht.le,hL⟩,ht⟩ (jet_one hx) (.nil _))

theorem good_iff (H : Admissible m) : Good m L ↔ 0<L ∧ L<xi m :=
  ⟨fun h => ⟨h.1,lt_of_not_ge fun hu => obstruct hu h⟩,fun h => shorter H h.1 h.2⟩

def critical (m : ℕ) := sSup {L : ℝ | Good m L}
theorem critical_eq (H : Admissible m) : critical m=xi m := by
  rw [critical,show {L : ℝ | Good m L}=Ioo 0 (xi m) from Set.ext fun _ => good_iff H]
  exact csSup_Ioo (first m).1.1

theorem analytic_range (m : ℕ) (h : m ≤ 3 ∨ 161 ≤ m) : critical m=xi m :=
  critical_eq (auto_range m h)
theorem cmp_of_small (H : SmallOrders) (m : ℕ) : critical m=xi m :=
  critical_eq (admissible H m)
end CMP8
