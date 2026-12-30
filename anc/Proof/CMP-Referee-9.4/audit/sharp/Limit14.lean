import SharpTest
open CMP8
namespace Sharp
set_option maxRecDepth 60000
set_option maxHeartbeats 300000000
theorem group117 : runs line 117 3=true := by decide +kernel
theorem group120 : runs line 120 2=true := by decide +kernel
end Sharp
