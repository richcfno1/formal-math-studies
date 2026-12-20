import Short
import Construction

namespace Singleton

variable {k : ℕ}

theorem cluster {F : ℤ → Col} (m : k%6=3) (h : Legal k F) :
    ∃ i, 33 ≤ window 5 (fun j => cost (F j)) i := by
  by_contra! z
  have a : Small F := by
    intro i
    have B := z (i-5)
    norm_num [window,Finset.sum_range_succ] at B
    rw [show i-5+1=i-4 by omega,show i-5+2=i-3 by omega,
      show i-5+3=i-2 by omega,show i-5+4=i-1 by omega] at B
    omega
  have G : ∃ i, Good F i := by
    by_contra! n
    have g (i : ℤ) : 13 ≤ cost (F i)+cost (F (i+1)) := by
      have := cost_bound (h.2 i).1
      have := cost_bound (h.2 (i+1)).1
      have M := n i
      unfold Good at M
      omega
    have f := z 0
    have e := z 1
    have u := g 0
    have v := g 2
    have w := g 4
    have i := g 1
    have j := g 3
    norm_num [window,Finset.sum_range_succ] at f e u v w i j
    omega
  obtain ⟨i,b⟩ := G
  have l : Small (fun r => F (i+r)) := by
    intro j
    simp only [←add_sub_assoc]
    exact a (i+j)
  apply noReturn (shift h i) l _ m
  simpa [Good] using b

theorem upper (m : k%6=3) : ∃ w, Attains k w ∧ w ≤ 6*k+6 := by
  by_cases x : k=3
  · subst k
    exact ⟨22,smallUpper,by decide⟩
  exact ⟨_,construction (by omega) m,le_rfl⟩

theorem minimum {w : ℕ} (a : Attains k w) : ∃ r, Minimum k r ∧ r ≤ w := by
  classical
  have h : ∃ r, Attains k r := ⟨w,a⟩
  exact ⟨Nat.find h,⟨Nat.find_spec h,fun _ x => Nat.find_min' h x⟩,Nat.find_min' h a⟩

theorem eighteen : ∃ r, Minimum 3 r ∧ 21 ≤ r ∧ r ≤ 22 := by
  obtain ⟨r,t,u⟩ := minimum smallUpper
  exact ⟨r,t,lower (by decide) t.1,u⟩

theorem solution : Conjecture1 := by
  intro k m
  obtain ⟨w,a,b⟩ := upper m
  obtain ⟨r,t,u⟩ := minimum a
  exact ⟨r,t,lower m t.1,u.trans b⟩

end Singleton
