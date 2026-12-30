import IntervalTest
open CMP9
-- Regression tests for m = 8, a = b = 4. All test the actual Boolean functions.
set_option maxHeartbeats 5000000

-- The proposed lower step passes. Increasing its endpoint by one unit fails.
example : speed 4 115876 34053 = true := by decide +kernel
example : speed 4 115877 34054 = false := by decide +kernel

-- The full two-block scan passes. A scan omitting the second block must fail.
example : scan 4 4 127909 127905 2 = true := by decide +kernel
example : scan 4 4 127909 127905 1 = false := by decide +kernel

-- A one-unit change to the upper enclosure crosses the loss threshold.
-- These are test enclosures, not assertions about the true Bessel zero.
example : block 4 4 128234 127905 1 = true := by decide +kernel
example : block 4 4 128235 127905 1 = false := by decide +kernel
