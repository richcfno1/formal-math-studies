import Five.E45.Data
import Five.Statement

namespace Five.E45
set_option maxRecDepth 12000
set_option maxHeartbeats 0
set_option Elab.async false

def c : Code where
  H := 4420
  block i := match i.val with
    | 0 => w0
    | 1 => w1
    | 2 => w2
    | 3 => w3
    | 4 => w4
    | _ => w5
  ds := [4419, 0, 340, 680, 1020, 1360, 1700, 2040, 2380, 2720, 3060, 3400, 3740, 4080, 4054, 494, 443, 2446, 514, 2066, 457, 4143, 409, 2147, 2622, 4286, 2286, 627, 2658, 1065, 2190, 3358, 1603, 1943, 3584, 2567, 1312, 1098, 1916, 120]
  table := [
    [0,1,2,3,0],
    [0,1,4,2,0],
    [0,1,4,3,0],
    [0,2,1,4,0],
    [0,2,3,4,0],
    [0,3,1,2,0],
    [0,3,4,1,0],
    [0,3,4,2,0],
    [0,4,2,1,0],
    [0,4,3,1,0],
    [1,0,2,3,1],
    [1,0,3,4,1],
    [1,2,0,4,3,2,1,0,3,4,2,0,1,4,3,0,2,1,3,4,0,1,2,3,0,4,2,1,0,3,2,4,1,3,0,2,1,4,0,3,1,2,0,4,3,2,1,0,3,4],
    [1,2,3,0,1],
    [1,2,4,3,1],
    [1,3,0,2,1],
    [1,3,4,0,1],
    [1,4,0,3,1],
    [2,0,3,1,2],
    [2,0,4,1,2],
    [2,0,4,3,2],
    [2,1,0,3,2],
    [2,1,4,3,2],
    [2,3,0,4,2],
    [2,3,1,4,2],
    [2,3,4,1,2],
    [2,4,1,0,2],
    [2,4,3,0,2],
    [3,0,2,1,3],
    [3,1,0,2,3],
    [3,1,2,4,3],
    [3,1,4,0,3],
    [3,2,1,0,3],
    [3,2,4,1,3],
    [3,4,1,2,3],
    [4,0,1,2,4],
    [4,0,3,2,4],
    [4,1,2,0,4],
    [4,1,3,0,4],
    [4,2,0,1,4],
    [4,2,0,3,4],
    [4,2,1,3,4],
    [4,3,0,1,4],
    [4,3,2,0,4],
    [4,3,2,1,4]]

theorem length : c.table.length = 45 := by decide +kernel

theorem sizes : ∀ a, 12*c.H ≤ (c.block a).len ∧ (c.block a).len ≤ 13*c.H := by
  apply casesSix <;> decide +kernel

theorem small : ∀ d ∈ c.ds, d < c.H := by decide +kernel

theorem proper : ∀ w ∈ c.table, shape w := by decide +kernel

theorem distinct : c.table.Nodup := by decide +kernel

theorem present : ∀ a, represented (c.block a) c.table = true := by
  apply casesSix <;> decide +kernel

theorem splitCount : (c.table.filter fun w => w.length == 50).length = 1 ∧
    (c.table.filter fun w => w.length == 5).length = 44 := by decide +kernel

end Five.E45
