import SharpTest
open CMP8
namespace Sharp
set_option maxRecDepth 60000
set_option maxHeartbeats 300000000
theorem group87 : runs line 87 3=true := by decide +kernel
theorem group90 : runs line 90 2=true := by decide +kernel
end Sharp
