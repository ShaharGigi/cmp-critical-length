import RootTable
namespace CMP8
set_option maxRecDepth 16000
set_option maxHeartbeats 20000000
-- b = 2,...,floor(m/2), descending.
def uncovered (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => (if fits (m-(i+2)) (i+2) then 0 else 1)+uncovered m i
def total : ℕ → ℕ
  | 0 => 0
  | m+1 => uncovered (m+1) ((m+1)/2-1) + total m
theorem left_count : total 160=2451 := by decide +kernel
end CMP8
