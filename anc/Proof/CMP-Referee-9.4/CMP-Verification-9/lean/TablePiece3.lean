import IntervalTest
open CMP8
namespace CMP9
set_option maxRecDepth 60000
set_option maxHeartbeats 300000000
theorem part3_52 : runs row 52 3=true := by decide +kernel
theorem part3_55 : runs row 55 3=true := by decide +kernel
theorem part3_58 : runs row 58 3=true := by decide +kernel
end CMP9
