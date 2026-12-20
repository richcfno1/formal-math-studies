import Petersen

namespace GP

variable {n k : ℤ} {x y : Word} {q : ℕ}

theorem reducedLocal (p : Cyclic n x) (t : Cyclic n y) (i : ℤ) :
    Local k x y i ↔ Local k x y (i%n) := by
  have h {f : Word} (s : Cyclic n f) (j : ℤ) : f (i%n+j)=f (i+j) := by
    rw [reduced s (i%n+j),Int.emod_add_emod,←reduced s]
  simp only [Local,outer,inner,sub_eq_add_neg,add_assoc,h p,h t,←reduced p i,←reduced t i]

def border (x : Word) := ∀ j : ℤ, 0 ≤ j → j ≤ 5 → x (j+4)=x j

def Block (n : ℤ) := ∃ x y, Cyclic n x ∧ Cyclic n y ∧ (∀ i, x i < 3 ∧ y i < 3) ∧
   Proper 2 x y ∧ border x ∧ border y

def drop4 (i : ℤ) := if i<4 then i else i-4

def insert4 (n : ℤ) (x : Word) : Word := fun i => x (drop4 (i%(n+4)))

theorem period4 (n : ℤ) (x : Word) : Cyclic (n+4) (insert4 n x) := by
  intro i
  simp [insert4]

theorem renew (hn : 15 ≤ n) (h : border x) : border (insert4 n x) := by
  intro j jl jr
  unfold insert4
  rw [Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt jl (by omega)]
  unfold drop4
  simp only [show ¬ j+4<4 by omega, ↓reduceIte, add_sub_cancel_right]
  split
  · rfl
  simpa using h (j-4) (by omega) (by omega)

theorem interval (hn : 15 ≤ n) (p : Cyclic n x) (h : border x)
    {i : ℤ} (l : 0 ≤ i) (r : i < n+4) (j : ℤ) (jl : 0 ≤ j) (jr : j ≤ 6) :
    insert4 n x (i+j)=x (drop4 i + j) := by
  unfold insert4
  by_cases c : i+j < n+4
  · rw [Int.emod_eq_of_lt (by omega) c]
    unfold drop4
    split <;> split
    · rfl
    · omega
    · simpa using (h (i+j-4) (by omega) (by omega)).symm
    · congr 1; omega
  have eq : (i+j)%(n+4)=i+j-(n+4) := by
    rw [←Int.sub_emod_right,Int.emod_eq_of_lt (by omega) (by omega)]
  rw [eq,show drop4 i=i-4 by unfold drop4; split <;> omega,
      show i-4+j=i+j-(n+4)+n by ring,p]
  unfold drop4
  split
  · rfl
  simpa using (h (i+j-(n+4)-4) (by omega) (by omega)).symm

theorem extend (hn : 15 ≤ n) (b : Block n) : Block (n+4) := by
  obtain ⟨x,y,p,t,c,d,u,v⟩ := b
  refine ⟨insert4 n x,insert4 n y,period4 _ _,period4 _ _,fun i => c _,?_,renew hn u,renew hn v⟩
  intro z
  let i := (z-2)%(n+4)
  have l : 0 ≤ i := Int.emod_nonneg _ (by omega)
  have r : i < n+4 := Int.emod_lt_of_pos _ (by omega)
  have e : Local 2 (insert4 n x) (insert4 n y) z ↔ Local 2 (insert4 n x) (insert4 n y) (i+2) := by
    rw [reducedLocal (period4 _ _) (period4 _ _) z,
      reducedLocal (period4 _ _) (period4 _ _) (i+2)]
    dsimp [i]
    rw [Int.emod_add_emod,sub_add_cancel]
  apply e.mpr
  have h := d (drop4 i+2)
  have a := interval hn p u l r
  have b := interval hn t v l r
  simp only [Local,outer,inner,sub_eq_add_neg,add_assoc] at h ⊢
  simp only [ a (2+ -1) (by decide) (by decide),
    a (2+1) (by decide) (by decide),
    a (2+(1+ -1)) (by decide) (by decide),
    a (2+(1+1)) (by decide) (by decide),
    a (2) (by decide) (by decide),
    a (2+2) (by decide) (by decide),
    b (2) (by decide) (by decide),
    b (2+1) (by decide) (by decide),
    b (2+ -2) (by decide) (by decide),
    b (2+2) (by decide) (by decide),
    b (2+(2+ -2)) (by decide) (by decide),
    b (2+(2+2)) (by decide) (by decide)]
  exact h

end GP
