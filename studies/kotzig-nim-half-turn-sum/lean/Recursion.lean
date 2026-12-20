import Front

namespace HalfTurn
open Finset
noncomputable section
open scoped Classical

variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s : Finset V} {x y : V}

variable {c i : ℕ} {b w : Bool} {F : ℕ → Bool → V}

def Target (l : ℕ) (t : Bool) (p : Prop) : Prop :=
  (l%4=0 ∧ (¬p ∨ t=true)) ∨
  (l%4=1 ∧ ¬p ∧ t=false) ∨
  (l%4=2 ∧ (¬p ∨ t=false)) ∨
  (l%4=3 ∧ ¬p ∧ t=true)

theorem target_rec (l : ℕ) (t : Bool) (p : Prop) :
    Target (l+1) t p ↔ ¬ Target l t True ∧ (p → ¬ Target l (!t) False) := by
  cases t <;> by_cases h : p <;> simp [Target,h] <;> omega

theorem last_forward (L : Ladder E c w F) (h : Front F c (c-1) b s) :
    ¬ wins E (F 0 (b ^^ w)) s := by
  have lo := h.lo
  have e := L.base (b ^^ w)
  rw [show (b ^^ w ^^ w)=b by cases b <;> cases w <;> rfl] at e
  have f := L.last (!b)
  rw [Bool.not_not] at f
  rintro ⟨m,z⟩
  apply (options e).mp z |>.2
  refine ⟨mem_erase.mpr ⟨L.ne h.hi (by omega) (.inl (by omega)), h.twin⟩,
    terminal f ?_ ?_⟩
  · have t : ((!b) ^^ w)=false := by
      have u : (b ^^ w) ≠ false := by
        intro a; rw [a] at m; exact h.home0 m
      cases b <;> cases w <;> simp_all only [Bool.xor, Bool.not] <;> grind
    rw [t]
    exact fun z => h.home0 (mem_erase.mp (mem_erase.mp z).2).2
  · rw [show c-2=c-1-1 by omega]
    exact fun z => h.prev (mem_erase.mp (mem_erase.mp z).2).2

theorem last_twin (L : Ladder E c w F) (h : Front F c (c-1) b s)
    (wall : ∀ d, F 1 d ∉ s) :
    P E (F (c-1) (!b)) (loop F (c-1) b s) ↔ (b ^^ w)=true := by
  have lo := h.lo
  have f := L.last (!b)
  rw [Bool.not_not,show c-2=c-1-1 by omega] at f
  have a : F (c-1-1) b ∉ loop F (c-1) b s :=
    fun z => h.prev (mem_erase.mp (mem_erase.mp z).2).2
  cases e : (b ^^ w) with
  | true =>
    have t : ((!b) ^^ w)=false := by cases b <;> cases w <;> first | rfl | contradiction
    rw [t] at f
    rw [eq_self]
    exact iff_true_intro (terminal f (fun z => h.home0 (mem_erase.mp (mem_erase.mp z).2).2) a)
  | false =>
    have t : ((!b) ^^ w)=true := by cases b <;> cases w <;> first | rfl | contradiction
    rw [t] at f
    have av : F 0 true ∈ loop F (c-1) b s :=
      mem_erase.mpr ⟨L.ne (by omega) (by omega) (.inl (by omega)),
        mem_erase.mpr ⟨L.ne (by omega) (by omega) (.inl (by omega)),h.home⟩⟩
    have g := L.base true
    rw [show (!(true ^^ w))=b by cases b <;> cases w <;> first | rfl | contradiction] at g
    rw [forced f av a]
    have endp : P E (F 0 true) ((loop F (c-1) b s).erase (F 0 true)) :=
      terminal g (fun z => wall _ (mem_erase.mp (mem_erase.mp (mem_erase.mp z).2).2).2)
      (fun z => h.current (mem_erase.mp (mem_erase.mp (mem_erase.mp z).2).2).2)
    simp [endp]

theorem front_value {i : ℕ} {b : Bool} {s : Finset V} (L : Ladder E c w F) (h : Front F c i b s)
    (wall : ∀ d, F 1 d ∉ s) :
    P E (F i b) s ↔ Target (c-1-i) (b ^^ w) (F (i-1) (!b) ∈ s) := by
  have lo := h.lo
  have hi := h.hi
  by_cases u : i+1 < c
  · have v := forward_move L h u
    have r := loop_move L h u
    have f := front_value L v.1 (fun d z => wall d (mem_erase.mp z).2)
    have g := front_value L r.1 (fun d z =>
      wall d (mem_erase.mp (mem_erase.mp (mem_erase.mp z).2).2).2)
    rw [Nat.add_sub_cancel, iff_true_intro v.2] at f
    rw [Nat.add_sub_cancel,Bool.not_not, iff_false_intro r.2.1,
      show ((!b) ^^ w) = !(b ^^ w) by cases b <;> cases w <;> rfl] at g
    have a : F (i-1) b ∉ loop F i b s :=
      fun z => h.prev (mem_erase.mp (mem_erase.mp z).2).2
    have e := L.mid i (!b) (by omega) u
    rw [Bool.not_not] at e
    rw [options (L.mid i b (by omega) u)]
    simp only [wins,h.future _ (by omega : i < i+1) u _,f,loop_back L h,
      forced e r.2.2 a,g,show c-1-i = c-1-(i+1)+1 by omega,target_rec]
    grind
  · have a : i=c-1 := by omega
    subst i
    rw [options (L.last b), show c-2=c-1-1 by omega]
    rw [iff_true_intro (last_forward L h)]
    simp [wins,loop_back L h,last_twin L h wall,
      Target]
    grind
termination_by c-i

/-- On alternating paths through the recursion the status of column one is immaterial. -/
theorem alternating {i : ℕ} {b : Bool} {s : Finset V}
    (L : Ladder E c w F) (h : Front F c i b s)
    (hp : F (i-1) (!b) ∈ s ↔ (c-1-i)%2=1) :
    P E (F i b) s ↔ (c-1-i)%2=0 := by
  have lo := h.lo
  have hi := h.hi
  by_cases u : i+1 < c
  · rw [options (L.mid i b (by omega) u)]
    by_cases odd : (c-1-i)%2=1
    · have r := loop_move L h u
      have g := alternating L r.1 (by
        rw [Nat.add_sub_cancel, Bool.not_not, iff_false_intro r.2.1]; simp; omega)
      have a : F (i-1) b ∉ loop F i b s :=
        fun z => h.prev (mem_erase.mp (mem_erase.mp z).2).2
      have e := L.mid i (!b) (by omega) u
      rw [Bool.not_not] at e
      have z : wins E (F (i-1) (!b)) s := by
        refine ⟨hp.mpr odd,?_⟩
        rw [loop_back L h, forced e r.2.2 a,g]
        omega
      simp [z,odd]
    · have v := forward_move L h u
      have f := alternating L v.1 (by rw [Nat.add_sub_cancel, iff_true_intro v.2]; simp; omega)
      simp [wins,hp,odd,f]
      omega
  · have a : i=c-1 := by omega
    subst i
    rw [options (L.last b), show c-2=c-1-1 by omega, iff_true_intro (last_forward L h)]
    simp [wins,hp]
termination_by c-i

end
end HalfTurn
