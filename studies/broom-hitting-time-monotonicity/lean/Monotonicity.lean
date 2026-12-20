import Labels

/-! The path has d vertices 0,...,d-1, with each of the n-d remaining
vertices adjacent to d-1. Increasing d by one promotes vertex d. -/
namespace Broom
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {n d : ℕ}
def edge (d i j : ℕ) : Prop :=
  (i<j ∧ i+1=min d j) ∨ (j<i ∧ j+1=min d i)

def broom (n d : ℕ) : Graph (Fin n) where
  N x := univ.filter (fun y => edge d x.val y.val)
  symm := by intro x y t; simp [edge] at *;omega
  loop := by intro x; simp [edge]

theorem broom_mem (x y : Fin n) (d : ℕ) : y ∈ (broom n d).N x ↔ edge d x.val y.val :=
  by simp [broom]

def path (d : ℕ) := broom d d
theorem path_connected (d : ℕ) : Connected (path d) := by
  intro y
  refine ⟨fun x => (x.val-y.val)+(y.val-x.val),by simp,?_⟩
  intro x ne
  by_cases a : x.val < y.val
  · refine ⟨⟨x.val+1,by omega⟩,?_,?_⟩
    · rw [path,broom_mem,edge]; dsimp;omega
    · dsimp;omega
  · refine ⟨⟨x.val-1,by omega⟩,?_,?_⟩
    · rw [path,broom_mem,edge]; dsimp;omega
    · dsimp;omega

abbrev Slots (n d : ℕ) := Join (Fin d) (Fin (n-d-1))
def root (a : 2 ≤ d) : Fin d := ⟨d-1,by omega⟩
def slot (g : d < n) : Slots n d → Fin n
  | .inl x => ⟨x.val,by omega⟩
  | .inr none => ⟨d,g⟩
  | .inr (some i) => ⟨d+1+i.val,by omega⟩

def numbering (g : d < n) : Slots n d ≃ Fin n := Equiv.ofBijective (slot g) (by
  constructor
  · rintro (x|(_|i)) (y|(_|j)) eq <;>
      simp only [slot,Fin.mk.injEq] at eq <;> simp <;> omega
  intro y
  by_cases p : y.val < d
  · exact ⟨C ⟨y.val,p⟩,rfl⟩
  by_cases q : y.val=d
  · exact ⟨D,Fin.ext q.symm⟩
  exact ⟨L ⟨y.val-d-1,by omega⟩,Fin.ext (by simp [slot];omega)⟩)

theorem number (g : d < n) (x : Slots n d) : numbering g x = slot g x := rfl

theorem graft_broom (a : 2 ≤ d) (g : d < n) (b : Bool) :
    Relabel (graft (path d) (root a) (Fin (n-d-1)) b)
      (broom n (if b then d+1 else d)) (numbering g) := by
  rintro (x|(_|i)) (y|(_|j)) <;> cases b <;>
    rw [graft_mem,broom_mem] <;>
    simp [number,slot,root,link,path,broom_mem,edge,Fin.ext_iff] <;> omega

theorem broom_connected (a : 2 ≤ d) (g : d < n) : Connected (broom n d) :=
  (graft_broom a g false).connected (graft_connected (path_connected d) _ _ _)

theorem increment (a : 2 ≤ d) (g : d+1 < n) :
    ((d:ℝ)-1)*(n-d-1:ℝ) ≤ HT (broom n (d+1)) - HT (broom n d) := by
  have t := gain (path_connected d) (by simpa) (root a)
    (Fin (n-d-1)) (by rw [Fintype.card_fin];omega)
  rw [(graft_broom a (by omega : d<n) true).index,
    (graft_broom a (by omega : d<n) false).index] at t
  simp only [amp,Fintype.card_fin,↓reduceIte,Bool.false_eq_true] at t
  rwa [Nat.cast_sub (by omega : 1 ≤ n-d),Nat.cast_one,Nat.cast_sub (by omega : d ≤ n)] at t

theorem increase (a : 2 ≤ d) (g : d+1 < n) :
    HT (broom n d) < HT (broom n (d+1)) := by
  apply sub_pos.mp
  refine lt_of_lt_of_le ?_ (increment a g)
  have x : 1 < (d:ℝ) := by exact_mod_cast (show 1 < d by omega)
  have y : (d:ℝ)+1 < n := by exact_mod_cast g
  exact mul_pos (by linarith) (by linarith)

def index (n d : ℕ) := unordered (broom n d) Fin.val

theorem monotone {e : ℕ} (a : 2 ≤ d) (de : d<e) (en : e<n) : index n d < index n e := by
  unfold index
  rw [← literal_HT _ _ Fin.val_injective,← literal_HT _ _ Fin.val_injective]
  induction e with
  | zero => omega
  | succ e ih =>
    by_cases eq : d=e
    · subst e; exact increase a en
    exact lt_trans (ih (by omega) (by omega)) (increase (by omega) en)

theorem conjecture (n : ℕ) (_hn : 4 ≤ n) :
    ∀ d e : ℕ, 2 ≤ d → d < e → e ≤ n-1 → index n d < index n e := by
  intro d e a de en
  exact monotone a de (by omega)

end
end Broom
