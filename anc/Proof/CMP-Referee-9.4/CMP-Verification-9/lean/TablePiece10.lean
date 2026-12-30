import IntervalTest
open CMP8
namespace CMP9
set_option maxRecDepth 60000
set_option maxHeartbeats 300000000
theorem part10_97 : runs row 97 3=true := by decide +kernel
theorem part10_100 : runs row 100 2=true := by decide +kernel
end CMP9
