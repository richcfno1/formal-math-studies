import Finite

namespace FibTrees
noncomputable section
open scoped goldenRatio
open Real
variable {p q x y z : Point} {d : Bool}

def Band (x : Point) := -(φ+1)<val x ∧ val x<0
def rail (x : Point) : ℕ → Point
| 0 => x
| n+1 => r (rail x n)

def gate (x : Point) (n : ℕ) := l (rail x n)
def stem (x : Point) := R (l x)
def tailCode (n : ℕ) := List.replicate (2*n) false ++ [true]

theorem r_band (h : Band x) : Band (r x) := by
  have a : R (r x) = x := down_up true x
  have b := val_R (r x)
  rw [a] at b
  obtain ⟨u,v⟩ := h
  have f := small
  unfold Band
  constructor <;> nlinarith

theorem rail_band (h : Band x) (n : ℕ) : Band (rail x n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact r_band ih

theorem entrance (h : Band x) : Inside (l x) ∧ val (l x) < φ := by
  have a : L (l x) = x := down_up false x
  have b := val_L (l x)
  rw [a] at b
  obtain ⟨u,v⟩ := h
  have f := small
  have c : val (l x) < φ := by nlinarith
  exact ⟨⟨by nlinarith [goldenRatio_sq],by unfold cap;linarith⟩,c⟩

theorem stem_inside (h : Band x) : Inside (stem x) :=
  inside_R (entrance h).1 (entrance h).2

theorem shift (x : Point) : stem (r x) = l (l (stem x)) := by
  ext <;> simp only [stem,R,r,l] <;> omega

theorem stem_code {v : List Bool} (hv : stem x=addr v) (n : ℕ) :
    stem (rail x n)=addr (v++List.replicate (2*n) false) := by
  induction n with
  | zero => simpa [rail]
  | succ n ih =>
    rw [rail,shift,ih,show 2*(n+1)=2*n+2 by omega,List.replicate_add,←List.append_assoc,
      append_code (v++_) _]
    rfl

theorem gate_code {v : List Bool} (hv : stem x=addr v) (n : ℕ) :
    gate x n = addr (v++tailCode n) := by
  rw [tailCode,←List.append_assoc,append_code (v++_) _,←stem_code hv]
  exact (up_down true (l (rail x n))).symm

theorem path_rail (x : Point) (n : ℕ) : Path x (rail x n) := by
  induction n with
  | zero => exact .root _
  | succ n h => exact .more true h

theorem path_gate (x : Point) (n : ℕ) : Path x (gate x n) :=
  .more false (path_rail x n)

theorem dichotomy (h : Path x p) :
    (∃ n, p=rail x n) ∨ ∃ n, Path (gate x n) p := by
  induction h with
  | root x => exact .inl ⟨0,rfl⟩
  | @more d x p h ih =>
    rcases ih with ⟨n,rfl⟩|⟨n,a⟩
    · cases d
      · exact .inr ⟨n,.root _⟩
      · exact .inl ⟨n+1,rfl⟩
    · exact .inr ⟨n,.more d a⟩

end
end FibTrees
