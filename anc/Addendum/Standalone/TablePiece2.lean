import IntervalTest
open CMP8
namespace CMP9
set_option maxRecDepth 60000
set_option maxHeartbeats 300000000
theorem part2_40 : runs row 40 3=true := by decide +kernel
theorem part2_43 : runs row 43 3=true := by decide +kernel
theorem part2_46 : runs row 46 3=true := by decide +kernel
theorem part2_49 : runs row 49 3=true := by decide +kernel
end CMP9
