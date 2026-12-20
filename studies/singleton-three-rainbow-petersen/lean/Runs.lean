import Columns
import Gaps

namespace Singleton

variable {k : ℕ} {F : ℤ → Col} {f : ℤ → ℕ}

theorem slide (p : ∀ i, f (i+k)=f i) (s : ℤ) : window k f (s+1)=window k f s := by
  have a := Finset.sum_range_succ (fun i : ℕ => f (s+i)) k
  have b := Finset.sum_range_succ' (fun i : ℕ => f (s+i)) k
  rw [b] at a
  have z : ∀ i : ℕ, s+(↑(i+1 : ℕ) : ℤ)=s+1+i := fun i => by omega
  simp only [z,Nat.cast_zero,add_zero,p] at a
  exact Nat.add_right_cancel a

theorem same (p : ∀ i, f (i+k)=f i) (s : ℤ) : window k f s=window k f 0 := by
  induction s using Int.induction_on with
  | zero => rfl
  | succ j h => rw [slide p,h]
  | pred j h =>
    rw [←slide p,sub_add_cancel,h]

theorem shift (h : Legal k F) (i : ℤ) : Legal k (fun r => F (i+r)) := by
  refine ⟨fun j => ?_,fun j => ?_⟩ <;> dsimp only
  · rw [←add_assoc,h.1]
  rw [←add_assoc,←add_sub_assoc]
  exact h.2 _

theorem budget {n : ℕ} (h : Legal k F)
    (w : window k (fun i => cost (F i)) 0 ≤ 6*k+n) {r : ℕ} (hr : r ≤ k)
    (i : ℤ) : window r (fun j => cost (F j)) i ≤ 6*r+n := by
  let f := fun j => cost (F j)
  have p : ∀ j, f (j+k)=f j := by intro j; simp [f,h.1 j,turn_cost]
  have a := (same p i).le.trans w
  have b : 6*(k-r) ≤ ∑ t ∈ Finset.range (k-r), f (i+↑(r+t)) := by
    rw [show 6*(k-r)=∑ _ ∈ Finset.range (k-r), (6:ℕ) by simp [mul_comm]]
    exact Finset.sum_le_sum fun j _ => cost_bound (h.2 _).1
  have q : window k f i=window r f i + ∑ t ∈ Finset.range (k-r), f (i+↑(r+t)) := by
    unfold window
    rw [← Finset.sum_range_add (f:=fun t : ℕ => f (i+t)),Nat.add_sub_of_le hr]
  change window r f i ≤ _
  omega

def Small (F : ℤ → Col) := ∀ i : ℤ, cost (F (i-5)) + cost (F (i-4)) + cost (F (i-3)) +
    cost (F (i-2)) + cost (F (i-1)) ≤ 32

theorem small (h : Legal k F) (hk : 5 ≤ k)
    (w : window k (fun i => cost (F i)) 0 ≤ 6*k+2) : Small F := by
  intro i
  have a := budget h w hk (i-5)
  norm_num [window,Finset.sum_range_succ] at a
  rw [show i-5+1=i-4 by omega, show i-5+2=i-3 by omega,
      show i-5+3=i-2 by omega,show i-5+4=i-1 by omega] at a
  exact a

def Good (F : ℤ → Col) (i : ℤ) := cost (F i)=6 ∧ cost (F (i+1))=6

theorem findPair (h : Legal k F) (hk : 6 ≤ k)
    (w : window k (fun i => cost (F i)) 0 ≤ 6*k+2) : ∃ i, Good F i := by
  have b := budget h w hk 0
  norm_num [window,Finset.sum_range_succ] at b
  have := cost_bound (h.2 5).1
  have := cost_bound (h.2 0).1
  have := cost_bound (h.2 1).1
  have := cost_bound (h.2 2).1
  have := cost_bound (h.2 3).1
  have := cost_bound (h.2 4).1
  by_cases c : cost (F 0)=6 ∧ cost (F 1)=6
  · exact ⟨0,c⟩
  by_cases d : cost (F 1)=6 ∧ cost (F 2)=6
  · exact ⟨1,d⟩
  by_cases e : cost (F 2)=6 ∧ cost (F 3)=6
  · exact ⟨2,e⟩
  by_cases f : cost (F 3)=6 ∧ cost (F 4)=6
  · exact ⟨3,f⟩
  exact ⟨4,by unfold Good; norm_num; omega⟩

theorem pairReady (h : Legal k F) {i : ℤ} (a : Good F i) :
    ∃ s j e, Direction e ∧ F i=tile s j ∧ F (i+1)=tile s (j+e) := by
  obtain ⟨a,b⟩ := a
  have x := inside_bound (h.2 i).1
  have y := inside_bound (h.2 (i+1)).1
  have z := (outer_bound (h.2 i).2).2
  obtain ⟨s,j,p⟩ := perfect (h.2 i).1 (by unfold cost at a b; omega) a
  obtain ⟨t,l,q⟩ := perfect (h.2 (i+1)).1 (by unfold cost at a b; omega) b
  have g := (h.2 (i+1)).2
  rw [add_sub_cancel_right,p,q] at g
  obtain ⟨rfl,e,d,r⟩ := neighbors g
  exact ⟨s,j,e,d,p,q.trans (sameTile r)⟩

end Singleton
