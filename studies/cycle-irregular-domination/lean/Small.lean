import Remainders

set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

namespace Cycles

/-- Small instances are stored as centers in increasing order of their radii. -/
def points (n : ℕ) (ys : List ℤ) : List Row :=
  ys.zipIdx |>.map fun p =>
    ⟨⟨0,p.1⟩,⟨0,p.2⟩,⟨0,1⟩,0,decide (p.2 = 0 ∨ p.2 = 2*n)⟩

def small3 := points 3
  [0,8,1,5,9,11,4]

theorem case3 : verified ⟨0,6⟩ small3 := by decide +kernel

def small4 := points 4
  [0,7,13,10,5,15,8,12,4]

theorem case4 : verified ⟨0,8⟩ small4 := by decide +kernel

def small5 := points 5
  [0,6,10,18,13,8,5,17,14,7,4]

theorem case5 : verified ⟨0,10⟩ small5 := by decide +kernel

def small6 := points 6
  [0,6,11,18,16,22,17,21,2,10,12,19,4]

theorem case6 : verified ⟨0,12⟩ small6 := by decide +kernel

def small7 := points 7
  [0,26,6,19,15,7,9,17,21,14,16,3,5,22,4]

theorem case7 : verified ⟨0,14⟩ small7 := by decide +kernel

def small8 := points 8
  [0,2,4,1,3,24,20,15,19,14,31,7,5,29,6,30,28]

theorem case8 : verified ⟨0,16⟩ small8 := by decide +kernel

def small9 := points 9
  [0,2,4,1,3,10,14,18,24,21,19,8,34,5,9,6,33,7,32]

theorem case9 : verified ⟨0,18⟩ small9 := by decide +kernel

def small10 := points 10
  [0,21,28,38,12,33,13,6,10,36,27,22,3,23,18,9,30,26,7,2,32]

theorem case10 : verified ⟨0,20⟩ small10 := by decide +kernel

def small11 := points 11
  [0,42,13,30,10,26,29,9,40,43,39,36,5,32,6,25,23,11,4,37,33,3,20]

theorem case11 : verified ⟨0,22⟩ small11 := by decide +kernel

def small12 := points 12
  [0,22,40,19,13,32,5,12,6,41,30,18,42,26,1,16,9,43,15,37,23,31,2,11,20]

theorem case12 : verified ⟨0,24⟩ small12 := by decide +kernel

def small13 := points 13
  [0,21,8,15,1,51,25,9,7,18,13,2,29,46,49,23,37,12,6,17,5,11,4,16,20,3,40]

theorem case13 : verified ⟨0,26⟩ small13 := by decide +kernel

def small14 := points 14
  [0,44,15,27,46,20,10,21,39,55,11,33,14,50,24,34,52,1,16,42,12,30,7,29,35,2,9,26,48]

theorem case14 : verified ⟨0,28⟩ small14 := by decide +kernel

def small15 := points 15
  [0,30,14,58,18,57,2,56,59,15,25,9,31,10,39,33,29,22,8,23,7,20,6,17,45,11,4,44,5,3,40]

theorem case15 : verified ⟨0,30⟩ small15 := by decide +kernel

def small16 := points 16
  [0,45,21,23,56,60,9,20,3,7,19,28,22,15,4,63,41,25,40,57,12,26,8,47,11,24,59,34,17,2,6,10,36]

theorem case16 : verified ⟨0,32⟩ small16 := by decide +kernel

def small17 := points 17
  [0,32,39,45,23,54,40,50,5,49,46,6,20,66,8,67,12,18,43,2,24,3,25,15,30,55,65,56,38,16,37,57,41,51,36]

theorem case17 : verified ⟨0,34⟩ small17 := by decide +kernel

def small18 := points 18
  [0,68,56,36,16,19,12,66,69,22,18,5,15,42,35,38,1,9,53,44,10,30,65,60,8,23,48,20,6,17,49,11,4,43,7,3,32]

theorem case18 : verified ⟨0,36⟩ small18 := by decide +kernel

def small19 := points 19
  [0,19,60,51,59,52,13,44,64,14,63,15,5,73,16,7,17,29,57,47,18,66,10,67,37,34,53,70,43,71,6,4,38,74,50,75,65,28,12]

theorem case19 : verified ⟨0,38⟩ small19 := by decide +kernel

def small20 := points 20
  [0,21,77,16,25,73,12,69,33,68,22,13,2,78,44,30,53,34,5,52,29,64,61,49,10,56,9,20,8,23,57,59,6,17,50,11,4,18,15,3,48]

theorem case20 : verified ⟨0,40⟩ small20 := by decide +kernel

def small21 := points 21
  [0,9,25,35,26,34,27,67,17,68,41,69,40,4,49,39,72,62,73,63,22,74,21,42,65,43,8,77,29,7,16,47,15,48,14,75,1,50,23,51,32,30,56]

theorem case21 : verified ⟨0,42⟩ small21 := by decide +kernel

def small22 := points 22
  [0,49,62,10,6,51,24,1,14,2,22,25,21,16,45,19,87,3,5,61,46,83,65,12,4,13,43,17,26,80,9,58,81,30,7,20,76,56,15,8,85,11,37,27,40]

theorem case22 : verified ⟨0,44⟩ small22 := by decide +kernel

def small23 := points 23
  [0,43,52,61,53,60,31,73,54,68,6,67,7,66,62,8,27,89,10,90,11,91,16,24,58,2,71,3,32,4,33,20,41,74,40,75,88,76,51,22,50,77,49,78,56,69,48]

theorem case23 : verified ⟨0,46⟩ small23 := by decide +kernel

end Cycles
