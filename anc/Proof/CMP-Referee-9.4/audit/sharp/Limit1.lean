import SharpTest
open CMP8
namespace Sharp
set_option maxRecDepth 60000
set_option maxHeartbeats 300000000
theorem group4 : runs line 4 3=true := by decide +kernel
theorem group7 : runs line 7 3=true := by decide +kernel
theorem group10 : runs line 10 3=true := by decide +kernel
theorem group13 : runs line 13 3=true := by decide +kernel
theorem group16 : runs line 16 3=true := by decide +kernel
theorem group19 : runs line 19 3=true := by decide +kernel
theorem group22 : runs line 22 3=true := by decide +kernel
theorem group25 : runs line 25 3=true := by decide +kernel
theorem group28 : runs line 28 3=true := by decide +kernel
theorem group31 : runs line 31 3=true := by decide +kernel
theorem group34 : runs line 34 3=true := by decide +kernel
theorem group37 : runs line 37 3=true := by decide +kernel
end Sharp
