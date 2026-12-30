import SharpTest
open CMP8
namespace Sharp
set_option maxRecDepth 60000
set_option maxHeartbeats 300000000
theorem group52 : runs line 52 3=true := by decide +kernel
theorem group55 : runs line 55 3=true := by decide +kernel
theorem group58 : runs line 58 3=true := by decide +kernel
end Sharp
