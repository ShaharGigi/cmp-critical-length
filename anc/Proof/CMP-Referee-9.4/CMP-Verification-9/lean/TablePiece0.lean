import IntervalTest
open CMP8
namespace CMP9
set_option maxRecDepth 60000
set_option maxHeartbeats 300000000
theorem part0_2 : runs gridOK 2 151=true := by decide +kernel
end CMP9
