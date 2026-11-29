import LozengeCount

-- Co-authors and owners: Cole Dexter and GPT 6.2 Astra.
namespace Lozenge

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem sample3 : powerSums 3 6 = [3, 9, 33, 135, 585, 2619, 11961] := by decide +kernel

theorem sample4 : powerSums 4 6 = [6, 18, 72, 330, 1632, 8478, 45546] := by decide +kernel

theorem sample5 : powerSums 5 6 = [10, 30, 126, 612, 3222, 17880, 102948] := by decide +kernel

end Lozenge
