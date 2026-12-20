import Lift

namespace Detect
namespace Lift

def move (r : Level) (v : V) : V := (v.1,v.2.1,v.2.2+r)

theorem around : ∀ x y r : Level,
    (x+r)+y=(x+y)+r ∧ (x+r)-y=(x-y)+r := by decide

theorem jump_move (x : V) (i : Base) (r : Level) : jump (move r x) i=move r (jump x i) := by
  rcases x with ⟨s,a,u⟩
  cases s <;> simp [move,jump,offsets,(around _ _ _).1,(around _ _ _).2]

theorem move_edge {x y : V} (r : Level) (e : y ∈ net.N x) :
    move r y ∈ net.N (move r x) := by
  obtain ⟨h,q⟩ := (jump_iff x y).mp e
  apply (jump_iff _ _).mpr
  exact ⟨h,by rw [jump_move]; exact congrArg (move r) q⟩

theorem four_move {x y : V} (r : Level) (e : net.Four x y) :
    net.Four (move r x) (move r y) := by
  obtain ⟨a,z,b,m,n,t,u⟩ := e
  exact ⟨move r a,move r z,move r b,move_edge r m,move_edge r n,move_edge r t,move_edge r u⟩

theorem injective (r : Level) : Function.Injective (move r) := by
  have back (x : V) : move (0-r) (move r x)=x := by
    have a : ∀ u r : Level, u+r+(0-r)=u := by decide
    simp [move,a]
  exact Function.LeftInverse.injective (g:=move (0-r)) back

theorem zero_shift (s : Bool) (i : Base) (u : Level) :
    move (0-u) (s,i,u)=(s,i,0) := by
  have : ∀ z : Level, z+(0-z)=0 := by decide
  simp [move,this]

theorem zero_start (s : Bool) (i : Base) (u : Level) :
    move u (s,i,0)=(s,i,u) := by
  have : ∀ z : Level, 0+z=z := by decide
  simp [move,this]

theorem return_start (s : Bool) (i : Base) (u v : Level) :
    move u (s,i,v-u)=(s,i,v) := by
  simp [move,(arithmetic _ _).2]

end Lift
end Detect
