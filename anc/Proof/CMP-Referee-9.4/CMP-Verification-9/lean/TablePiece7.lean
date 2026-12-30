import IntervalTest
open CMP8
namespace CMP9
set_option maxRecDepth 60000
set_option maxHeartbeats 300000000
theorem part7_82 : runs row 82 3=true := by decide +kernel
theorem part7_85 : runs row 85 2=true := by decide +kernel
end CMP9
