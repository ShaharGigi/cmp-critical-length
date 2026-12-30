import SharpTest
open CMP8
namespace Sharp
set_option maxRecDepth 60000
set_option maxHeartbeats 300000000
theorem group97 : runs line 97 3=true := by decide +kernel
theorem group100 : runs line 100 2=true := by decide +kernel
end Sharp
