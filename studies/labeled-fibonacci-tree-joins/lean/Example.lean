import Cones

namespace FibTrees
noncomputable section
open scoped goldenRatio
open Real
variable {p q x y z : Point} {d : Bool}

def A : Point := (-1,2)
def B : Point := (-3,5)
def C : Point := (18,-10)
def D : Point := (47,-28)

def leftRay (p : Point) : ℕ → Point
| 0 => p
| n+1 => l (leftRay p n)

def entry (n : ℕ) := r (leftRay B n)
def core (n : ℕ) := L (entry n)
def starts (j : ℕ) := [false,decide (j=1),false,true,true]
def trail (n : ℕ) := List.replicate n true ++ [false]
def candidate (n : ℕ) := entry (2*n+1)

theorem address_A : A = addr [false,true,false] := by rfl

theorem B_large : cap < val B := by
  simp only [B,cap,val,Int.cast_neg,Int.cast_ofNat]
  linarith [small]

theorem above_ray (n : ℕ) : cap < val (leftRay B n) := by
  induction n with
  | zero => exact B_large
  | succ n ih =>
    have a : L (leftRay B (n+1)) = leftRay B n := down_up false _
    have b := left_gap (leftRay B (n+1))
    rw [a] at b
    nlinarith [small]

theorem core_rec (n : ℕ) : core (n+2) = r (core n) := by
  ext <;> simp only [core,entry,leftRay,L,r,l] <;> omega

theorem initial (j : ℕ) (h : j≤1) : core j=addr (starts j) := by
  rcases show j=0 ∨ j=1 by omega with rfl|rfl <;> rfl

theorem core_code (j n : ℕ) (h : j≤1) :
    core (2*n+j) = addr (starts j ++ List.replicate n true) := by
  induction n with
  | zero => simpa using initial j h
  | succ n ih =>
    rw [show 2*(n+1)+j=2*n+j+2 by omega,core_rec,ih,List.replicate_add,
      ←List.append_assoc,append_code (starts j++_) _]
    rfl

theorem entry_code (j n : ℕ) (h : j≤1) :
    entry (2*n+j) = addr (starts j ++ trail n) := by
  rw [trail,←List.append_assoc,append_code (starts j++_) _,←core_code _ _ h]
  exact (up_down false (entry (2*n+j))).symm

theorem trails {m n : ℕ} (h : (trail m).IsPrefix (trail n)) : m=n := by
  have e := h.length_le
  simp only [trail,List.length_append,List.length_replicate,List.length_cons,List.length_nil] at e
  by_contra ne
  have a : m < (List.replicate n true).length := by rw [List.length_replicate];omega
  have b : (List.replicate m true).length ≤ m := by rw [List.length_replicate]
  have k := h.getElem (i:=m) (by simp [trail])
  unfold trail at k
  rw [List.getElem_append_right b,List.getElem_append_left a,List.getElem_replicate] at k
  simp at k

theorem candidate_code (n : ℕ) : candidate n=addr (starts 1 ++ trail n) :=
  entry_code 1 n le_rfl

theorem candidate_inside (n : ℕ) : Inside (candidate n) := by
  rw [candidate_code];exact addr_inside _

theorem candidate_compare {m n : ℕ} :
    Sub (candidate m) (candidate n) ↔ m=n := by
  rw [candidate_code,candidate_code,sub_prefix,prefix_cancel]
  exact ⟨trails,by rintro rfl;exact List.prefix_refl _⟩

end
end FibTrees
