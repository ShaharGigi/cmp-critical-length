import IntervalTest
open CMP8
namespace CMP9
set_option maxRecDepth 60000
set_option maxHeartbeats 300000000
theorem part15_122 : runs row 122 3=true := by decide +kernel
theorem part15_125 : runs row 125 3=true := by decide +kernel
end CMP9
