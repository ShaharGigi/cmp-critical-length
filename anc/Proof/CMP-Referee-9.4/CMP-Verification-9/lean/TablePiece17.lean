import IntervalTest
open CMP8
namespace CMP9
set_option maxRecDepth 60000
set_option maxHeartbeats 300000000
theorem part17_136 : runs row 136 3=true := by decide +kernel
theorem part17_139 : runs row 139 3=true := by decide +kernel
theorem part17_142 : runs row 142 3=true := by decide +kernel
theorem part17_145 : runs row 145 3=true := by decide +kernel
theorem part17_148 : runs row 148 3=true := by decide +kernel
theorem part17_151 : runs row 151 2=true := by decide +kernel
end CMP9
