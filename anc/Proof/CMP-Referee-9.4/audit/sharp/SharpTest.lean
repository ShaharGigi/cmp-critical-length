import IntervalTest
open CMP8 CMP9
namespace Sharp

-- A bound on the actual integer numerator, with a single exception.
def cutoff : ℕ := 989027444217645939639200

def value (a b p : ℕ) :=
  let X := hi (a+b)
  let Y := lo (a+b)
  let c := w a X p (Audit.l b)
  massCap X Y (lo a) c * (addUp (fun i => (column a b X Y p i).cap) (p+1))^2

def test (a b p : ℕ) := decide ((a=3 ∧ b=3 ∧ p=0) ∨ value a b p ≤ cutoff)

def inner (m b : ℕ) := fits (m-b) b ||
  runs (test (m-b) b) 0 (bound (m-b) (hi m) 21)
def line (m : ℕ) := runs (inner m) 2 (m/2-1)

end Sharp
