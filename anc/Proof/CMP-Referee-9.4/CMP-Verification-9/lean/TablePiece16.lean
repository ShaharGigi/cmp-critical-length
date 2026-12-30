import IntervalTest
open CMP8
namespace CMP9
set_option maxRecDepth 60000
set_option maxHeartbeats 300000000
theorem part16_128 : runs row 128 3=true := by decide +kernel
theorem part16_131 : runs row 131 3=true := by decide +kernel
theorem part16_134 : runs row 134 2=true := by decide +kernel
end CMP9
