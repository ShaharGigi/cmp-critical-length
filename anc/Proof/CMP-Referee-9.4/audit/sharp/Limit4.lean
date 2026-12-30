import SharpTest
open CMP8
namespace Sharp
set_option maxRecDepth 60000
set_option maxHeartbeats 300000000
theorem group61 : runs line 61 3=true := by decide +kernel
theorem group64 : runs line 64 3=true := by decide +kernel
theorem group67 : runs line 67 2=true := by decide +kernel
end Sharp
