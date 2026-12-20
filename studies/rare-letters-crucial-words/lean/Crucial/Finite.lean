import Crucial.Projection

namespace Crucial

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def A : Column := ⟨1,2,4,4⟩
def B : Column := ⟨1,3,5,5⟩
def C : Column := ⟨1,3,6,6⟩

def classify (k : Nat) : Bool :=
  (table k k 0).all fun x => (table k k 1).all fun y =>
    !good x y || (table k k 2).all fun z =>
      !(good x z && good y z) || decide (k = 7 ∧ x.val = A ∧ y.val = B ∧ z.val = C)

theorem f2 : classify 2 = true := by decide +kernel
theorem f3 : classify 3 = true := by decide +kernel
theorem f4 : classify 4 = true := by decide +kernel
theorem f5 : classify 5 = true := by decide +kernel
theorem f6 : classify 6 = true := by decide +kernel
theorem f7 : classify 7 = true := by decide +kernel
theorem f8 : classify 8 = true := by decide +kernel


end Crucial
