import RootTable
open CMP8
namespace TightGrid
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000
def center (n : Nat) := grid.getD n 0
def tight (n : Nat) := lowerCheck n (center n) && upperCheck n (center n+1)
theorem all_tight : runs tight 2 159=true := by decide +kernel
theorem both (n : Nat) (h : 2 ≤ n) (u : n ≤ 160) :
    lowerCheck n (center n)=true ∧ upperCheck n (center n+1)=true := by
  have ht : tight n = true := from_runs all_tight h (by omega)
  simpa only [tight, Bool.and_eq_true] using ht
#print axioms both
end TightGrid
