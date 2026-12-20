import March

namespace ThirdTurn
open Finset
noncomputable section
open scoped Classical

set_option maxHeartbeats 1000000

structure Circuit {V : Type} (E : V → V → Prop) (c : ℕ) (w : Hue)
    (F G : ℕ → Hue → V) : Prop where
  left : Belt E c w F
  right : Belt E c (-w) G
  root : ∀ r, G 0 r = F 0 r
  turn : ∀ i ≤ c, ∀ r, G (c-i) r = F i (r-w)
  exits : ∀ r, Targets E (F 0 r) (F 1 (r+1)) (G 1 (r+1))

variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s : Finset V}
variable {c i j : ℕ} {w r t : Hue} {F G : ℕ → Hue → V}
variable [Fintype V]

theorem forward (L : Belt E c 1 F) (hc : 3 ≤ c) (hodd : c%2 = 1) :
    ¬ P E (F 2 2) (((univ.erase (F 0 0)).erase (F 1 1)).erase (F 2 2)) := by
  let u := univ.erase (F 0 0)
  have h0 : F 0 0 ∉ u := notMem_erase _ _
  have h : ∀ t, F 1 t ∈ u :=
    fun _ => mem_erase.mpr ⟨L.ne (by omega) (by omega) (Or.inl (by decide)),mem_univ _⟩
  change ¬ P E (edge F 0 (0+1+1) true) (cross F 0 (0+1) true u)
  apply three_finish L (by omega) true h0 (h _) (h _)
  intro b _
  apply protect L (by decide) (by omega) (by omega) (next_taken _ _ _ _ _ _)
  · simp [next,cross,edge,show (1:Hue)+1=2 by decide]
  · intro j hj hk t
    have hh : F j t ∈ u :=
      mem_erase.mpr ⟨L.ne hk (by omega) (.inl (by omega)),mem_univ _⟩
    apply next_far hh
    exact fun v _ _ _ => L.ne hk (by omega) (.inl (by omega))
  · have e0 : F 0 2 ≠ F 0 0 := L.ne (by omega) (by omega) (.inr (by decide))
    have e1 : ∀ t, F 0 2 ≠ F 1 t := fun _ => L.ne (by omega) (by omega) (.inl (by decide))
    have e2 : ∀ t, F 0 2 ≠ F 2 t := fun _ => L.ne (by omega) (by omega) (.inl (by decide))
    have f : F 0 2 ≠ F 0 1 := L.ne (by omega) (by omega) (.inr (by decide))
    cases b <;> simp [next,cross,edge,u,e0,e1,e2,f]
  · simp [next,cross]

theorem backward (D : Circuit E c 1 F G) (hc : 3 ≤ c) (hodd : c%2 = 1) :
    ¬ P E (F 0 2) (((univ.erase (F 0 0)).erase (F 1 1)).erase (F 0 2)) := by
  have e := D.turn 1 (by omega) 2
  rw [show (2:Hue)-1=1 by decide] at e
  rw [← D.root,← D.root,← e]
  apply march D.right (R:=c-1) (by omega) (by omega) (by omega) (notMem_erase _ _)
  · intro j hj hk t
    have a (d : Hue) : G j t ≠ G 0 d :=
      D.right.ne (by omega) (by omega) (.inl (by omega))
    have b : G j t ≠ G (c-1) 2 := D.right.ne (by omega) (by omega) (.inl (by omega))
    simp [a,b]
  · simp

theorem winning_opening (D : Circuit E c 1 F G) (hc : 3 ≤ c) (hodd : c%2 = 1) :
    wins E (F 1 1) (univ.erase (F 0 0)) := by
  refine ⟨mem_erase.mpr ⟨D.left.ne (by omega) (by omega) (.inl (by decide)),mem_univ _⟩,?_⟩
  apply branch (D.left.mid 0 (by omega) 1)
  · intro _; exact backward D hc hodd
  · intro _; exact forward D.left hc hodd

theorem losing_opening (L : Belt E c 2 F) (hc : 3 ≤ c) (hodd : c%2 = 1) :
    ¬ P E (F 1 1) ((univ.erase (F 0 0)).erase (F 1 1)) := by
  apply march L (R:=c) (by omega) (by omega) (by omega) (notMem_erase _ _)
  · intro j hj hk t
    exact mem_erase.mpr ⟨L.ne hk (by omega) (.inl (by omega)),mem_erase.mpr
      ⟨L.ne hk (by omega) (.inl (by omega)),mem_univ _⟩⟩
  · rw [L.seam,show (1:Hue)+2=0 by decide]
    simp

/-- The first two equal moves on the untwisted belt. -/
def two (F : ℕ → Hue → V) :=
  ((univ.erase (F 0 0)).erase (F 1 1)).erase (F 2 2)

def four (F : ℕ → Hue → V) := ((two F).erase (F 1 0)).erase (F 0 1)

theorem tie_behind (D : Circuit E c 0 F G) (hc : 3 ≤ c) (hodd : c%2 = 1)
    (hv : G 1 2 ∈ four F) : ¬ P E (G 1 2) ((four F).erase (G 1 2)) := by
  apply landing D.right (R:=c-2) (by omega) (by omega) (by omega) _ _ hv
  · intro j hj hk t
    have h (k : ℕ) (hm : k ≤ 2) (r : Hue) : G j t ≠ F k r := by
      have e := D.turn (c-j) (by omega) t
      rw [Nat.sub_sub_self (by omega),sub_zero] at e
      rw [e]
      exact D.left.ne (by omega) (by omega) (.inl (by omega))
    simp (disch:=omega) [four,two,h]
  · rw [D.turn 2 (by omega),sub_zero]
    simp [four,two]

theorem tie_ahead (L : Belt E c 0 F) (hc : 3 ≤ c) (hodd : c%2 = 1) :
    ¬ P E (F 1 2) ((four F).erase (F 1 2)) := by
  have a := L.fwd 1 (by omega) 2
  rw [show (2:Hue)+1=0 by decide] at a
  apply jump a
  · have e0 (r : Hue) : F 2 0 ≠ F 0 r := L.ne (by omega) (by omega) (.inl (by decide))
    have e1 (r : Hue) : F 2 0 ≠ F 1 r := L.ne (by omega) (by omega) (.inl (by decide))
    have e2 : F 2 0 ≠ F 2 2 := L.ne (by omega) (by omega) (.inr (by decide))
    simp [four,two,e0,e1,e2]
  apply branch (L.mid 1 (by omega) 0)
  · simp [four,two]
  · intro hv
    apply landing L (R:=c) (by omega) (by omega) (by omega) _ _ hv
    · intro j hj hk t
      have h (k : ℕ) (hm : k ≤ 2) (r : Hue) : F j t ≠ F k r :=
        L.ne hk (by omega) (.inl (by omega))
      simp (disch:=omega) [four,two,h]
    · rw [L.seam,add_zero]; simp [four]

theorem tied_opening (D : Circuit E c 0 F G) (hc : 3 ≤ c) (hodd : c%2 = 1) :
    ¬ P E (F 1 1) ((univ.erase (F 0 0)).erase (F 1 1)) := by
  apply jump (D.left.fwd 1 (by omega) 1)
  · exact mem_erase.mpr ⟨D.left.ne (by omega) (by omega) (.inl (by decide)),
      mem_erase.mpr ⟨D.left.ne (by omega) (by omega) (.inl (by decide)),mem_univ _⟩⟩
  change P E (F 2 2) (two F)
  have a := D.left.mid 1 (by omega) 2
  rw [show (2:Hue)+1=0 by decide] at a
  apply branch a
  · intro _
    apply jump (D.left.back 0 (by omega) 0)
    · have e (r : Hue) : F 0 1 ≠ F 1 r := D.left.ne (by omega) (by omega) (.inl (by decide))
      have f : F 0 1 ≠ F 0 0 := D.left.ne (by omega) (by omega) (.inr (by decide))
      have g : F 0 1 ≠ F 2 2 := D.left.ne (by omega) (by omega) (.inl (by decide))
      change F 0 1 ∈ (two F).erase (F 1 0)
      simp [two,e,f,g]
    change P E (F 0 1) (four F)
    apply branch (D.exits 1)
    · intro _; exact tie_ahead D.left hc hodd
    · exact tie_behind D hc hodd
  · intro hv
    apply landing D.left (R:=c) (by omega) (by omega) (by omega) _ _ hv
    · intro j hj hk t
      have h (k : ℕ) (hm : k ≤ 2) (r : Hue) : F j t ≠ F k r :=
        D.left.ne hk (by omega) (.inl (by omega))
      simp (disch:=omega) [two,h]
    · rw [D.left.seam,add_zero]; simp [two]

theorem opening_iff (D : Circuit E c w F G) (hc : 3 ≤ c) (hodd : c%2 = 1) :
    wins E (F 1 1) (univ.erase (F 0 0)) ↔ w=1 := by
  have h : ∀ r : Hue, r=0 ∨ r=1 ∨ r=2 := by decide
  rcases h w with rfl|rfl|rfl
  · exact iff_of_false (fun e => tied_opening D hc hodd e.2) (by decide)
  · exact iff_of_true (winning_opening D hc hodd) rfl
  · exact iff_of_false (fun e => losing_opening D.left hc hodd e.2) (by decide)

end
end ThirdTurn
