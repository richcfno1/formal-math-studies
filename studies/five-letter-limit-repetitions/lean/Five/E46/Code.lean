import Five.E46.Data
import Five.Statement

namespace Five.E46
set_option maxRecDepth 12000
set_option maxHeartbeats 0
set_option Elab.async false

def c : Code where
  H := 1430
  block i := match i.val with
    | 0 => w0
    | 1 => w1
    | 2 => w2
    | 3 => w3
    | 4 => w4
    | _ => w5
  ds := [1429, 0, 110, 220, 330, 440, 550, 660, 770, 880, 990, 1100, 1210, 1320, 1014, 1427, 124, 1211, 1149, 1402, 111, 612, 129, 517, 1329, 1121, 1184, 115, 1036, 103]
  table := [
    [0,1,2,3,0],
    [0,1,4,2,0],
    [0,1,4,3,0],
    [0,2,1,4,0],
    [0,2,3,1,0],
    [0,3,1,2,0],
    [0,3,4,1,0],
    [0,3,4,2,0],
    [0,4,2,1,0],
    [1,0,2,3,1],
    [1,0,3,4,1],
    [1,0,4,2,1],
    [1,2,0,4,1],
    [1,2,3,0,1],
    [1,3,0,2,1],
    [1,3,4,0,1],
    [1,4,0,3,1],
    [2,0,3,1,2],
    [2,0,4,3,2],
    [2,1,0,3,2],
    [2,1,4,0,2],
    [2,3,0,4,2],
    [2,3,1,4,2],
    [2,4,0,1,2],
    [2,4,1,0,2],
    [2,4,3,0,2],
    [3,0,2,1,3],
    [3,0,4,1,3],
    [3,1,0,4,3],
    [3,1,2,4,3],
    [3,1,4,0,3],
    [3,2,1,0,3],
    [3,2,4,0,3],
    [3,2,4,1,3],
    [3,4,0,2,3],
    [3,4,1,2,3],
    [4,0,1,2,4],
    [4,0,3,2,4],
    [4,1,2,0,4],
    [4,1,3,0,4],
    [4,1,3,2,4],
    [4,2,0,1,4],
    [4,2,0,3,4],
    [4,2,1,3,4],
    [4,3,0,1,4],
    [4,3,2,1,4]]

theorem length : c.table.length = 46 := by decide +kernel

theorem sizes : ∀ a, 12*c.H ≤ (c.block a).len ∧ (c.block a).len ≤ 13*c.H := by
  apply casesSix <;> decide +kernel

theorem small : ∀ d ∈ c.ds, d < c.H := by decide +kernel

theorem proper : ∀ w ∈ c.table, shape w := by decide +kernel

theorem distinct : c.table.Nodup := by decide +kernel

theorem present : ∀ a, represented (c.block a) c.table = true := by
  apply casesSix <;> decide +kernel

theorem shortest : ∀ w ∈ c.table, w.length = 5 := by decide +kernel

end Five.E46
