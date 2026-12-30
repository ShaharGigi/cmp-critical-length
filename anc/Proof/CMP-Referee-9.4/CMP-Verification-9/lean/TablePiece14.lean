import IntervalTest
open CMP8
namespace CMP9
set_option maxRecDepth 60000
set_option maxHeartbeats 300000000
theorem part14_117 : runs row 117 3=true := by decide +kernel
theorem part14_120 : runs row 120 2=true := by decide +kernel
end CMP9
