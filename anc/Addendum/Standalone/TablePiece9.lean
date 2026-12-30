import IntervalTest
open CMP8
namespace CMP9
set_option maxRecDepth 60000
set_option maxHeartbeats 300000000
theorem part9_92 : runs row 92 3=true := by decide +kernel
theorem part9_95 : runs row 95 2=true := by decide +kernel
end CMP9
