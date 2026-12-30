import SharpTest
open CMP8
namespace Sharp
set_option maxRecDepth 60000
set_option maxHeartbeats 300000000
theorem group40 : runs line 40 3=true := by decide +kernel
theorem group43 : runs line 43 3=true := by decide +kernel
theorem group46 : runs line 46 3=true := by decide +kernel
theorem group49 : runs line 49 3=true := by decide +kernel
end Sharp
