import TableDone
import CountTable
import Caps

open CMP8 CMP9
namespace FiniteAudit

/-- Explicit coverage, including the 153--160 handoff. This asserts acceptance of
    the actual integer tests, without claiming an analytic conclusion. -/
theorem coverage (m b : Nat) (lo : 4 ≤ m) (hi : m ≤ 160)
    (bmin : 2 ≤ b) (bmax : 2*b ≤ m) :
    rowsOK m = true ∧ rowsOK (m-b) = true ∧
    CMP.Caps.valid b = true ∧
    (fits (m-b) b = true ∨
      (m ≤ 152 ∧ gridOK (m-b) = true ∧ verify (m-b) b = true)) := by
  refine ⟨from_runs all_brackets (by omega) (by omega), from_runs all_brackets (by omega) (by omega),
    CMP.Caps.finite_range b bmin (by omega), ?_⟩
  by_cases h : m ≤ 152
  · have ok : pair (m-b) b = true :=
      from_runs (P:=fun i => pair (m-i) i) (a:=2) (k:=m/2-1)
        (rows_done m lo h) bmin (by omega)
    simp only [pair, Bool.or_eq_true] at ok
    exact ok.imp_right (fun hv => ⟨h,from_runs part0_2 (by omega) (by omega),hv⟩)
  · have ok := from_runs final_rows (i:=m) (by omega) (by omega)
    exact Or.inl (from_runs (P:=fun i => fits (m-i) i) (a:=2) (k:=m/2-1) ok bmin (by omega))

theorem integer_tests : total 160 = 2451 ∧
    runs rowsOK 2 159 = true ∧ runs gridOK 2 151 = true :=
  ⟨left_count, all_brackets, part0_2⟩

set_option exponentiation.threshold 1024
theorem tail_rate :
    (93*79)^303 * 11^150 * 2^397 * 100^500 <
    (25*50)^303 * 16^150 * 7^397 * 97^500 ∧
    2700*500*97^500 < 100^500 := by decide +kernel

#print axioms coverage
#print axioms integer_tests
#print axioms tail_rate
end FiniteAudit
