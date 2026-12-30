import SharpTest
open CMP8
namespace Sharp
set_option maxRecDepth 60000
set_option maxHeartbeats 300000000
theorem group107 : runs line 107 3=true := by decide +kernel
theorem group110 : runs line 110 2=true := by decide +kernel
end Sharp
