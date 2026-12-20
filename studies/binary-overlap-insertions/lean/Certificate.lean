import Scan

namespace Overlap

set_option maxRecDepth 100000
set_option maxHeartbeats 100000000

theorem scan_001001 : scan row 18 [false,false,true,false,false,true] = true := by decide +kernel

theorem scan_001011 : scan row 18 [false,false,true,false,true,true] = true := by decide +kernel

theorem scan_001100 : scan row 18 [false,false,true,true,false,false] = true := by decide +kernel

theorem scan_001101 : scan row 18 [false,false,true,true,false,true] = true := by decide +kernel

theorem scan_010010 : scan row 18 [false,true,false,false,true,false] = true := by decide +kernel

theorem scan_010011 : scan row 18 [false,true,false,false,true,true] = true := by decide +kernel

theorem scan_010110 : scan row 18 [false,true,false,true,true,false] = true := by decide +kernel

theorem scan_011001 : scan row 18 [false,true,true,false,false,true] = true := by decide +kernel

theorem scan_011010 : scan row 18 [false,true,true,false,true,false] = true := by decide +kernel

theorem scan_011011 : scan row 18 [false,true,true,false,true,true] = true := by decide +kernel

theorem scan_100100 : scan row 18 [true,false,false,true,false,false] = true := by decide +kernel

theorem scan_100101 : scan row 18 [true,false,false,true,false,true] = true := by decide +kernel

theorem scan_100110 : scan row 18 [true,false,false,true,true,false] = true := by decide +kernel

theorem scan_101001 : scan row 18 [true,false,true,false,false,true] = true := by decide +kernel

theorem scan_101100 : scan row 18 [true,false,true,true,false,false] = true := by decide +kernel

theorem scan_101101 : scan row 18 [true,false,true,true,false,true] = true := by decide +kernel

theorem scan_110010 : scan row 18 [true,true,false,false,true,false] = true := by decide +kernel

theorem scan_110011 : scan row 18 [true,true,false,false,true,true] = true := by decide +kernel

theorem scan_110100 : scan row 18 [true,true,false,true,false,false] = true := by decide +kernel

theorem scan_110110 : scan row 18 [true,true,false,true,true,false] = true := by decide +kernel

theorem six_tails : words 6 = [
  [true,false,false,true,false,false],
  [true,true,false,true,false,false],
  [false,false,true,true,false,false],
  [true,false,true,true,false,false],
  [false,true,false,false,true,false],
  [true,true,false,false,true,false],
  [false,true,true,false,true,false],
  [true,false,false,true,true,false],
  [false,true,false,true,true,false],
  [true,true,false,true,true,false],
  [false,false,true,false,false,true],
  [true,false,true,false,false,true],
  [false,true,true,false,false,true],
  [true,false,false,true,false,true],
  [false,false,true,true,false,true],
  [true,false,true,true,false,true],
  [false,true,false,false,true,true],
  [true,true,false,false,true,true],
  [false,false,true,false,true,true],
  [false,true,true,false,true,true]] := by decide +kernel

theorem certificate : (words 6).all (scan row 18) = true := by
  rw [six_tails]
  simp only [List.all,scan_001001,scan_001011,scan_001100,scan_001101,scan_010010,scan_010011,scan_010110,scan_011001,scan_011010,scan_011011,scan_100100,scan_100101,scan_100110,scan_101001,scan_101100,scan_101101,scan_110010,scan_110011,scan_110100,scan_110110, Bool.true_and]

theorem interior_certificate :
    (words 10).all (fun w => [false,true].all fun a => !(starts 6 (ins w 5 a))) = true := by
  decide +kernel

end Overlap
