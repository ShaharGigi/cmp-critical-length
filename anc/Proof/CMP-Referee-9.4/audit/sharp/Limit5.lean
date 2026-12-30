import SharpTest
open CMP8
namespace Sharp
set_option maxRecDepth 60000
set_option maxHeartbeats 300000000
theorem group69 : runs line 69 3=true := by decide +kernel
theorem group72 : runs line 72 3=true := by decide +kernel
theorem group75 : runs line 75 1=true := by decide +kernel
end Sharp
