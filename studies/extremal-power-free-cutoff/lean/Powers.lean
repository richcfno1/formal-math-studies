import Counting
namespace Powers
variable {n : ℕ} {β : Cut} {w : Word n}

/-- At least n+(n−2)|w| distinct successful extensions of a β-free word. -/
theorem many_extensions (h : 2≤n) (v : Free β w) (c : 12≤β.value) :
    n+(n-2)*w.length≤(good β w).card := by
  have r : Room β 1 := by unfold Room;norm_num;exact c
  have g := good_bound v r (by decide)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm w.length,Nat.div_one] at g
  rw [Nat.sub_mul]
  have f := Nat.mul_le_mul_right w.length h
  omega

/-- The inclusive real bound also covers 12⁺ and every larger threshold. -/
theorem no_extremal (h : 2≤n) (c : 12≤β.value) (w : Word n) : ¬Extremal β w := by
  intro a
  have g := many_extensions h a.1 c
  obtain ⟨z,e⟩ := Finset.card_pos.mp (show 0<(good β w).card by omega)
  obtain ⟨⟨_,x,y,b,u,rfl,_⟩,v⟩ := good_spec.mp e
  exact v (a.2 x y u b)

theorem cutoff (n : ℕ) (h : 2≤n) : Upper n ⟨12,false⟩ := by
  intro β e
  have c : 12≤β.value := by
    rcases e with t|⟨t,_⟩
    · exact t.le
    · exact le_of_eq t
  exact no_extremal h c

/-- Mol, Rampersad and Shallit, EJC 27(4) (2020), Conjecture 26. -/
theorem prove26 : Conjecture26 := fun n h => ⟨_,cutoff n h⟩

/-- Binary specialization, Conjecture 5 of the same paper. -/
theorem prove5 : Conjecture5 := prove26 2 (by decide)
end Powers
