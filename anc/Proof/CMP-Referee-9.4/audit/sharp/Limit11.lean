import SharpTest
open CMP8
namespace Sharp
set_option maxRecDepth 60000
set_option maxHeartbeats 300000000
theorem group102 : runs line 102 3=true := by decide +kernel
theorem group105 : runs line 105 2=true := by decide +kernel
end Sharp
