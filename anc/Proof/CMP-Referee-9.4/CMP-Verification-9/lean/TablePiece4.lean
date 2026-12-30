import IntervalTest
open CMP8
namespace CMP9
set_option maxRecDepth 60000
set_option maxHeartbeats 300000000
theorem part4_61 : runs row 61 3=true := by decide +kernel
theorem part4_64 : runs row 64 3=true := by decide +kernel
theorem part4_67 : runs row 67 2=true := by decide +kernel
end CMP9
