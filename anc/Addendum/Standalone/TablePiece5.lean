import IntervalTest
open CMP8
namespace CMP9
set_option maxRecDepth 60000
set_option maxHeartbeats 300000000
theorem part5_69 : runs row 69 3=true := by decide +kernel
theorem part5_72 : runs row 72 3=true := by decide +kernel
theorem part5_75 : runs row 75 1=true := by decide +kernel
end CMP9
