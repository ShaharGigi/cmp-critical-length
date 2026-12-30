import IntervalTest
open CMP8
namespace CMP9
set_option maxRecDepth 60000
set_option maxHeartbeats 300000000
theorem part12_107 : runs row 107 3=true := by decide +kernel
theorem part12_110 : runs row 110 2=true := by decide +kernel
end CMP9
