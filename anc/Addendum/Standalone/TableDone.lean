import TablePiece0
import TablePiece1
import TablePiece2
import TablePiece3
import TablePiece4
import TablePiece5
import TablePiece6
import TablePiece7
import TablePiece8
import TablePiece9
import TablePiece10
import TablePiece11
import TablePiece12
import TablePiece13
import TablePiece14
import TablePiece15
import TablePiece16
import TablePiece17

open CMP8
namespace CMP9
theorem rows_done (m : ℕ) (h : 4 ≤ m) (hu : m ≤ 152) : row m=true := by
  by_cases ht : m < 7
  · exact from_runs part1_4 (by omega) (by omega)
  by_cases ht : m < 10
  · exact from_runs part1_7 (by omega) (by omega)
  by_cases ht : m < 13
  · exact from_runs part1_10 (by omega) (by omega)
  by_cases ht : m < 16
  · exact from_runs part1_13 (by omega) (by omega)
  by_cases ht : m < 19
  · exact from_runs part1_16 (by omega) (by omega)
  by_cases ht : m < 22
  · exact from_runs part1_19 (by omega) (by omega)
  by_cases ht : m < 25
  · exact from_runs part1_22 (by omega) (by omega)
  by_cases ht : m < 28
  · exact from_runs part1_25 (by omega) (by omega)
  by_cases ht : m < 31
  · exact from_runs part1_28 (by omega) (by omega)
  by_cases ht : m < 34
  · exact from_runs part1_31 (by omega) (by omega)
  by_cases ht : m < 37
  · exact from_runs part1_34 (by omega) (by omega)
  by_cases ht : m < 40
  · exact from_runs part1_37 (by omega) (by omega)
  by_cases ht : m < 43
  · exact from_runs part2_40 (by omega) (by omega)
  by_cases ht : m < 46
  · exact from_runs part2_43 (by omega) (by omega)
  by_cases ht : m < 49
  · exact from_runs part2_46 (by omega) (by omega)
  by_cases ht : m < 52
  · exact from_runs part2_49 (by omega) (by omega)
  by_cases ht : m < 55
  · exact from_runs part3_52 (by omega) (by omega)
  by_cases ht : m < 58
  · exact from_runs part3_55 (by omega) (by omega)
  by_cases ht : m < 61
  · exact from_runs part3_58 (by omega) (by omega)
  by_cases ht : m < 64
  · exact from_runs part4_61 (by omega) (by omega)
  by_cases ht : m < 67
  · exact from_runs part4_64 (by omega) (by omega)
  by_cases ht : m < 69
  · exact from_runs part4_67 (by omega) (by omega)
  by_cases ht : m < 72
  · exact from_runs part5_69 (by omega) (by omega)
  by_cases ht : m < 75
  · exact from_runs part5_72 (by omega) (by omega)
  by_cases ht : m < 76
  · exact from_runs part5_75 (by omega) (by omega)
  by_cases ht : m < 79
  · exact from_runs part6_76 (by omega) (by omega)
  by_cases ht : m < 82
  · exact from_runs part6_79 (by omega) (by omega)
  by_cases ht : m < 85
  · exact from_runs part7_82 (by omega) (by omega)
  by_cases ht : m < 87
  · exact from_runs part7_85 (by omega) (by omega)
  by_cases ht : m < 90
  · exact from_runs part8_87 (by omega) (by omega)
  by_cases ht : m < 92
  · exact from_runs part8_90 (by omega) (by omega)
  by_cases ht : m < 95
  · exact from_runs part9_92 (by omega) (by omega)
  by_cases ht : m < 97
  · exact from_runs part9_95 (by omega) (by omega)
  by_cases ht : m < 100
  · exact from_runs part10_97 (by omega) (by omega)
  by_cases ht : m < 102
  · exact from_runs part10_100 (by omega) (by omega)
  by_cases ht : m < 105
  · exact from_runs part11_102 (by omega) (by omega)
  by_cases ht : m < 107
  · exact from_runs part11_105 (by omega) (by omega)
  by_cases ht : m < 110
  · exact from_runs part12_107 (by omega) (by omega)
  by_cases ht : m < 112
  · exact from_runs part12_110 (by omega) (by omega)
  by_cases ht : m < 115
  · exact from_runs part13_112 (by omega) (by omega)
  by_cases ht : m < 117
  · exact from_runs part13_115 (by omega) (by omega)
  by_cases ht : m < 120
  · exact from_runs part14_117 (by omega) (by omega)
  by_cases ht : m < 122
  · exact from_runs part14_120 (by omega) (by omega)
  by_cases ht : m < 125
  · exact from_runs part15_122 (by omega) (by omega)
  by_cases ht : m < 128
  · exact from_runs part15_125 (by omega) (by omega)
  by_cases ht : m < 131
  · exact from_runs part16_128 (by omega) (by omega)
  by_cases ht : m < 134
  · exact from_runs part16_131 (by omega) (by omega)
  by_cases ht : m < 136
  · exact from_runs part16_134 (by omega) (by omega)
  by_cases ht : m < 139
  · exact from_runs part17_136 (by omega) (by omega)
  by_cases ht : m < 142
  · exact from_runs part17_139 (by omega) (by omega)
  by_cases ht : m < 145
  · exact from_runs part17_142 (by omega) (by omega)
  by_cases ht : m < 148
  · exact from_runs part17_145 (by omega) (by omega)
  by_cases ht : m < 151
  · exact from_runs part17_148 (by omega) (by omega)
  by_cases ht : m < 153
  · exact from_runs part17_151 (by omega) (by omega)
  omega
end CMP9
