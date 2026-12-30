import SharpTest
open CMP8
namespace Sharp
set_option maxRecDepth 60000
set_option maxHeartbeats 300000000
theorem group122 : runs line 122 3=true := by decide +kernel
theorem group125 : runs line 125 3=true := by decide +kernel
end Sharp
