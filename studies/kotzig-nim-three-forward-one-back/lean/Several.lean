import Domain

namespace Backward
open Finset
noncomputable section
open scoped Classical

structure Board where
  m : ℕ
  i : ℕ
  unused : Finset ℕ

def score (a : Board) := grundy (a.m+1) 3 a.m a.i a.unused

def nextBoard (a : Board) (j : ℕ) : Board := ⟨a.m,j,a.unused.erase j⟩

def jointMove (u v : List Board) : Prop :=
  ∃ l a r j, u = l ++ a :: r ∧ v = l ++ nextBoard a j :: r ∧
    Legal (a.m+1) 3 a.m a.i a.unused j

def countValue (u : List Board) (e : ℕ) := (u.map score).count e
def remaining (u : List Board) := (u.map (fun a => a.unused.card)).sum

theorem progress {u v : List Board} (h : jointMove u v) : remaining v < remaining u := by
  obtain ⟨l,a,r,j,rfl,rfl,h⟩ := h
  have k := card_erase_lt_of_mem h.1
  simp [remaining,nextBoard]
  omega

def jointLost (u : List Board) : Prop :=
  ∀ v, jointMove u v → ¬ jointLost v
termination_by remaining u
decreasing_by exact progress (by assumption)

def balanced (u : List Board) : Prop :=
  countValue u 1 % 2 = 0 ∧ countValue u 2 % 2 = 0

theorem count_split (l : List Board) (a : Board) (r : List Board) (e : ℕ) :
    countValue (l ++ a :: r) e =
      countValue l e + countValue r e + (if score a=e then 1 else 0) := by
  simp [countValue,List.count_cons,Nat.add_assoc]

theorem disrupt {u v : List Board} (h : jointMove u v) (p : balanced u) :
    ¬ balanced v := by
  obtain ⟨l,a,r,j,rfl,rfl,h⟩ := h
  have s : score a ≠ score (nextBoard a j) := (grundy_spec ..).2.1 j h
  have x : score a < 3 := (grundy_spec ..).1
  have y : score (nextBoard a j) < 3 := (grundy_spec ..).1
  unfold balanced at *
  rw [count_split,count_split] at p ⊢
  intro t
  by_cases a1 : score a = 1 <;> by_cases a2 : score a = 2 <;>
    by_cases b1 : score (nextBoard a j) = 1 <;>
    by_cases b2 : score (nextBoard a j) = 2 <;>
    simp [a1,a2,b1,b2] at p t <;> omega

theorem change_score {u : List Board} {e d : ℕ} (h : countValue u e % 2 = 1)
    (lt : d < e) :
    ∃ v, jointMove u v ∧
      countValue v 1 + (if e=1 then 1 else 0) = countValue u 1 + (if d=1 then 1 else 0) ∧
      countValue v 2 + (if e=2 then 1 else 0) = countValue u 2 + (if d=2 then 1 else 0) := by
  have pos : 0 < (u.map score).count e := by unfold countValue at h; omega
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.count_pos_iff.mp pos)
  obtain ⟨l,r,rfl⟩ := List.append_of_mem ha
  obtain ⟨j,hj,hg⟩ := (grundy_spec _ _ _ _ _).2.2 d lt
  have q : score (nextBoard a j)=d := hg.symm
  refine ⟨_,⟨l,a,r,j,rfl,rfl,hj⟩,?_,?_⟩ <;>
    rw [count_split,count_split,q] <;> omega

theorem restore {u : List Board} (h : ¬ balanced u) :
    ∃ v, jointMove u v ∧ balanced v := by
  unfold balanced at *
  by_cases y : countValue u 2 % 2 = 1
  · by_cases x : countValue u 1 % 2 = 1
    · obtain ⟨v,p,q,t⟩ := change_score y (by decide : 1 < 2)
      refine ⟨v,p,?_⟩
      simp at q t
      omega
    · obtain ⟨v,p,q,t⟩ := change_score y (by decide : 0 < 2)
      refine ⟨v,p,?_⟩
      simp at q t
      omega
  · obtain ⟨v,p,q,t⟩ := change_score (u:=u) (by omega) (by decide : 0 < 1)
    refine ⟨v,p,?_⟩
    simp at q t
    omega

theorem several (u : List Board) : jointLost u ↔ balanced u := by
  rw [jointLost]
  constructor
  · intro h
    by_contra t
    obtain ⟨v,k,b⟩ := restore t
    exact h v k ((several v).mpr b)
  · intro h v k q
    exact disrupt k h ((several v).mp q)
termination_by remaining u
decreasing_by all_goals exact progress k

end
end Backward
