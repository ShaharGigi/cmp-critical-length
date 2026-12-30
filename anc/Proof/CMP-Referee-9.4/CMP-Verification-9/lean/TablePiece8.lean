import IntervalTest
open CMP8
namespace CMP9
set_option maxRecDepth 60000
set_option maxHeartbeats 300000000
theorem part8_87 : runs row 87 3=true := by decide +kernel
theorem part8_90 : runs row 90 2=true := by decide +kernel
end CMP9
