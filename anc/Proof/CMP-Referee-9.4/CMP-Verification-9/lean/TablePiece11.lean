import IntervalTest
open CMP8
namespace CMP9
set_option maxRecDepth 60000
set_option maxHeartbeats 300000000
theorem part11_102 : runs row 102 3=true := by decide +kernel
theorem part11_105 : runs row 105 2=true := by decide +kernel
end CMP9
