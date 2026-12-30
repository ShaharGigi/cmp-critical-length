import SharpTest
open CMP8
namespace Sharp
set_option maxRecDepth 60000
set_option maxHeartbeats 300000000
theorem group92 : runs line 92 3=true := by decide +kernel
theorem group95 : runs line 95 2=true := by decide +kernel
end Sharp
