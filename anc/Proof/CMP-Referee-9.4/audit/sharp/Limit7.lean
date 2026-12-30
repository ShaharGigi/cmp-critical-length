import SharpTest
open CMP8
namespace Sharp
set_option maxRecDepth 60000
set_option maxHeartbeats 300000000
theorem group82 : runs line 82 3=true := by decide +kernel
theorem group85 : runs line 85 2=true := by decide +kernel
end Sharp
