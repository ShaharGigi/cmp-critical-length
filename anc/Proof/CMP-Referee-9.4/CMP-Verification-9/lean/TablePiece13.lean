import IntervalTest
open CMP8
namespace CMP9
set_option maxRecDepth 60000
set_option maxHeartbeats 300000000
theorem part13_112 : runs row 112 3=true := by decide +kernel
theorem part13_115 : runs row 115 2=true := by decide +kernel
end CMP9
