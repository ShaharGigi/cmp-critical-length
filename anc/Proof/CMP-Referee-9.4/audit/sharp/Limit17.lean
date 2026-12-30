import SharpTest
open CMP8
namespace Sharp
set_option maxRecDepth 60000
set_option maxHeartbeats 300000000
theorem group136 : runs line 136 3=true := by decide +kernel
theorem group139 : runs line 139 3=true := by decide +kernel
theorem group142 : runs line 142 3=true := by decide +kernel
theorem group145 : runs line 145 3=true := by decide +kernel
theorem group148 : runs line 148 3=true := by decide +kernel
theorem group151 : runs line 151 2=true := by decide +kernel
end Sharp
