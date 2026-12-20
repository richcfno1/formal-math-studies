import Transfer

namespace GraphBell
noncomputable section

def W0 : Test
  | false, false, false => 1
  | true, false, false => 1
  | false, true, false => 1
  | true, true, false => 1
  | false, false, true => 1
  | true, false, true => 1
  | false, true, true => 1
  | true, true, true => 1

def W1 : Test
  | false, false, false => 1
  | true, false, false => 2
  | false, true, false => 2
  | true, true, false => 3
  | false, false, true => 2
  | true, false, true => 3
  | false, true, true => 3
  | true, true, true => 4

def W2 : Test
  | false, false, false => 2
  | true, false, false => 5
  | false, true, false => 5
  | true, true, false => 10
  | false, false, true => 3
  | true, false, true => 7
  | false, true, true => 7
  | true, true, true => 13

def W3 : Test
  | false, false, false => 5
  | true, false, false => 15
  | false, true, false => 10
  | true, true, false => 27
  | false, false, true => 7
  | true, false, true => 20
  | false, true, true => 13
  | true, true, true => 34

def W4 : Test
  | false, false, false => 15
  | true, false, false => 37
  | false, true, false => 27
  | true, true, false => 60
  | false, false, true => 20
  | true, false, true => 47
  | false, true, true => 34
  | true, true, true => 73

def W5 : Test
  | false, false, false => 37
  | true, false, false => 87
  | false, true, false => 67
  | true, true, false => 141
  | false, false, true => 52
  | true, false, true => 114
  | false, true, true => 87
  | true, true, true => 175

def W6 : Test
  | false, false, false => 87
  | true, false, false => 208
  | false, true, false => 166
  | true, true, false => 349
  | false, false, true => 124
  | true, false, true => 275
  | false, true, true => 218
  | true, true, true => 436

def W7 : Test
  | false, false, false => 208
  | true, false, false => 515
  | false, true, false => 399
  | true, true, false => 872
  | false, false, true => 295
  | true, false, true => 681
  | false, true, true => 523
  | true, true, true => 1090

def W8 : Test
  | false, false, false => 515
  | true, false, false => 1271
  | false, true, false => 976
  | true, true, false => 2136
  | false, false, true => 723
  | true, false, true => 1670
  | false, true, true => 1271
  | true, true, true => 2659

theorem T0 : T W0 = W1 := by
  funext x y z
  cases x <;> cases y <;> cases z <;> norm_num [T,W0,W1,wt]

theorem T1 : T W1 = W2 := by
  funext x y z
  cases x <;> cases y <;> cases z <;> norm_num [T,W1,W2,wt]

theorem T2 : T W2 = W3 := by
  funext x y z
  cases x <;> cases y <;> cases z <;> norm_num [T,W2,W3,wt]

theorem T3 : T W3 = W4 := by
  funext x y z
  cases x <;> cases y <;> cases z <;> norm_num [T,W3,W4,wt]

theorem T4 : T W4 = W5 := by
  funext x y z
  cases x <;> cases y <;> cases z <;> norm_num [T,W4,W5,wt]

theorem T5 : T W5 = W6 := by
  funext x y z
  cases x <;> cases y <;> cases z <;> norm_num [T,W5,W6,wt]

theorem T6 : T W6 = W7 := by
  funext x y z
  cases x <;> cases y <;> cases z <;> norm_num [T,W6,W7,wt]

theorem T7 : T W7 = W8 := by
  funext x y z
  cases x <;> cases y <;> cases z <;> norm_num [T,W7,W8,wt]

theorem balance (x y z : Bool) :
    W8 x y z + 3*W1 x y z + W0 x y z =
      W7 x y z + 2*W6 x y z + W5 x y z + 5*W4 x y z + 5*W3 x y z := by
  cases x <;> cases y <;> cases z <;> norm_num [W0,W1,W3,W4,W5,W6,W7,W8]
end
end GraphBell
