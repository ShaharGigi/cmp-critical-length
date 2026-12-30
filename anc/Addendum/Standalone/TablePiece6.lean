import IntervalTest
open CMP8
namespace CMP9
set_option maxRecDepth 60000
set_option maxHeartbeats 300000000
theorem part6_76 : runs row 76 3=true := by decide +kernel
theorem part6_79 : runs row 79 3=true := by decide +kernel
end CMP9
