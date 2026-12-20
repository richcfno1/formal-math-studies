import Play

namespace HalfTurn
open Finset
noncomputable section
open scoped Classical

variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s : Finset V} {x y : V}

variable {c i : ℕ} {b w : Bool} {F : ℕ → Bool → V}

theorem forward_move (L : Ladder E c w F) (h : Front F c i b s) (u : i+1 < c) :
    Front F c (i+1) b (s.erase (F (i+1) b)) ∧
    F i (!b) ∈ s.erase (F (i+1) b) := by
  have lo := h.lo
  refine ⟨⟨by omega,u, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact mem_erase.mpr ⟨L.ne (by omega) u (.inl (by omega)), h.home⟩
  · exact fun z => h.home0 (mem_erase.mp z).2
  · exact notMem_erase _ _
  · exact mem_erase.mpr ⟨L.ne u u (.inr (by simp)),h.future _ (by omega) u _⟩
  · exact fun z => h.current (mem_erase.mp z).2
  · rw [show i+1-2=i-1 by omega]
    exact fun z => h.prev (mem_erase.mp z).2
  · intro j a d t
    exact mem_erase.mpr ⟨L.ne d u (.inl (by omega)), h.future j (by omega) d t⟩
  · exact mem_erase.mpr ⟨L.ne h.hi u (.inl (by omega)),h.twin⟩

def loop (F : ℕ → Bool → V) (i : ℕ) (b : Bool) (s : Finset V) :=
  (s.erase (F (i-1) (!b))).erase (F i (!b))

theorem loop_back (L : Ladder E c w F) (h : Front F c i b s) :
    P E (F (i-1) (!b)) (s.erase (F (i-1) (!b))) ↔
    ¬ P E (F i (!b)) (loop F i b s) := by
  have lo := h.lo
  have hi := h.hi
  have e := L.mid (i-1) (!b) (by omega) (by omega)
  rw [show i-1+1=i by omega, show i-1-1=i-2 by omega, Bool.not_not] at e
  exact forced e (mem_erase.mpr ⟨L.ne hi (by omega) (.inl (by omega)),h.twin⟩)
    (fun z => h.prev2 (mem_erase.mp z).2)

theorem loop_move (L : Ladder E c w F) (h : Front F c i b s) (u : i+1 < c) :
    let s' := loop F i b s
    Front F c (i+1) (!b) (s'.erase (F (i+1) (!b))) ∧
    F i b ∉ s'.erase (F (i+1) (!b)) ∧ F (i+1) (!b) ∈ s' := by
  have lo := h.lo
  have hi := h.hi
  have keep (j : ℕ) (a : j < c) (d : j ≠ i ∧ j ≠ i-1) (t : Bool)
      (m : F j t ∈ s) : F j t ∈ loop F i b s :=
    mem_erase.mpr ⟨L.ne a hi (.inl d.1), mem_erase.mpr ⟨L.ne a (by omega) (.inl d.2),m⟩⟩
  have stay (j : ℕ) (a : j < c) (d : j ≠ i+1 ∧ j ≠ i ∧ j ≠ i-1) (t : Bool)
      (m : F j t ∈ s) : F j t ∈ (loop F i b s).erase (F (i+1) (!b)) :=
    mem_erase.mpr ⟨L.ne a u (.inl d.1), keep j a d.2 t m⟩
  dsimp only
  refine ⟨⟨by omega,u, stay 0 (by omega) (by omega) _ h.home, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, keep _ u (by omega) _ (h.future _ (by omega) u _)⟩
  · simp only [loop,mem_erase]; exact fun z => h.home0 z.2.2.2
  · exact notMem_erase _ _
  · exact mem_erase.mpr ⟨L.ne u u (.inr (by simp)),keep _ u (by omega) _ (h.future _ (by omega) u _)⟩
  · simp [loop]
  · rw [show i+1-2=i-1 by omega]
    simp [loop]
  · intro j a d t
    exact stay _ d (by omega) t (h.future _ (by omega) d t)
  · simp only [loop,mem_erase]; exact fun z => h.current z.2.2.2

end
end HalfTurn
