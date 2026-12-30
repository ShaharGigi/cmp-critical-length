import SharpTest
open CMP8
namespace Sharp
set_option maxRecDepth 60000
set_option maxHeartbeats 300000000
theorem group128 : runs line 128 3=true := by decide +kernel
theorem group131 : runs line 131 3=true := by decide +kernel
theorem group134 : runs line 134 2=true := by decide +kernel
end Sharp
