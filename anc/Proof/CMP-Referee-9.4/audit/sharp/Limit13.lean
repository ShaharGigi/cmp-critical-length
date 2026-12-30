import SharpTest
open CMP8
namespace Sharp
set_option maxRecDepth 60000
set_option maxHeartbeats 300000000
theorem group112 : runs line 112 3=true := by decide +kernel
theorem group115 : runs line 115 2=true := by decide +kernel
end Sharp
