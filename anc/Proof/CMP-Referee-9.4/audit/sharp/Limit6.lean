import SharpTest
open CMP8
namespace Sharp
set_option maxRecDepth 60000
set_option maxHeartbeats 300000000
theorem group76 : runs line 76 3=true := by decide +kernel
theorem group79 : runs line 79 3=true := by decide +kernel
end Sharp
