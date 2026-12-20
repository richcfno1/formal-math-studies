import Tape
namespace Patterns
open List
variable {α : Type}

theorem mono (s : Bool) (q : Nat) (a : α) :
    Contains s (pat q) (replicate (cap s q + 1) a) := by
  apply contains_pat.mpr
  refine ⟨[a],replicate (delta s) a,tape s q a,tape_length ..,legal_base ..,?_⟩
  rw [base_eq,replicate_succ']
  exact ⟨[],[],by simp⟩

theorem Legal.snoc {s : Bool} {ws : List (List α)} (h : Legal s ws) {w : List α}
    (e : w≠[]) (d : s=true → w∉ws) : Legal s (ws++[w]) := by
  constructor
  · intro z t
    rcases mem_append.mp t with u|u
    · exact h.1 z u
    · rwa [mem_singleton.mp u]
  · intro f
    apply nodup_append.mpr
    refine ⟨h.2 f,by simp,?_⟩
    intro x g y k t
    rw [t,mem_singleton.mp k] at g
    exact d f g

theorem inside_base {s : Bool} {t : Nat} {a b : α} {w : List α}
    (h : w ∈ base s t a) (u : b∈w) : b=a := by
  rcases mem_cons.mp h with rfl|h
  · exact mem_singleton.mp u
  rcases mem_cons.mp h with rfl|h
  · exact (mem_replicate.mp u).2
  · exact tape_letter h u

/-- A return to a after the first t tail blocks and a non-unary continuation. -/
theorem right_trap (s : Bool) (t : Nat) (a : α) {w : List α}
    (e : ∃ b∈w, b≠a) : Contains s (pat (t+1)) (replicate (cap s t) a++w++[a]) := by
  obtain ⟨b,h,v⟩ := e
  apply contains_pat.mpr
  have n : w≠[] := by intro g;rw [g] at h;contradiction
  have d : w∉base s t a := fun g => v (inside_base g h)
  refine ⟨[a],replicate (delta s) a,tape s t a++[w],by simp [tape_length],
    (legal_base s t a).snoc n (fun _ => d),?_⟩
  rw [flatten_append,flatten_cons,flatten_nil,append_nil,←append_assoc,base_eq]
  exact ⟨[],[],by simp⟩

theorem tail_head {s : Bool} {a b : α} {w : List α} (t : Nat) (ab : a≠b)
    (n : a∉w) : Legal s ([a] :: [b] :: (w++[a,a]) :: tape s t a) := by
  constructor
  · intro z m
    rcases mem_cons.mp m with rfl|m
    · simp
    rcases mem_cons.mp m with rfl|m
    · simp
    rcases mem_cons.mp m with rfl|m
    · simp
    exact (legal_base s t a).1 _ (mem_cons_of_mem _ (mem_cons_of_mem _ m))
  · intro h
    subst s
    have g : [a] ∉ tape true t a := by
      intro u
      have := tape_long u
      simp at this
    have d : [b] ∉ tape true t a := by
      intro u
      have := tape_long u
      simp at this
    have u : w++[a,a] ∉ tape true t a := by
      intro m
      cases w with
      | nil =>
        have := tape_long m
        simp at this
      | cons c w =>
        exact n (mem_cons.mpr (.inl (tape_letter m (mem_cons_self ..)).symm))
    have v (c : α) : [c]≠w++[a,a] := by
      intro h
      have := congrArg length h
      simp at this
    have m := (legal_base true t a).2 rfl
    have k := (nodup_cons.mp (nodup_cons.mp m).2).2
    simp only [nodup_cons,mem_cons,not_or]
    exact ⟨⟨fun e => ab (cons.inj e).1,v a,g⟩,⟨v b,d⟩,u,k⟩

/-- An insertion before at least two equal letters preceding its own run. -/
theorem left_trap (s : Bool) (t : Nat) {a b : α} {w : List α} (ab : a≠b)
    (n : a∉w) :
    Contains s (pat (t+1)) (a::b::b::(w++replicate (cap s (t+1)) a)) := by
  apply contains_pat.mpr
  refine ⟨[a],[b],(w++[a,a])::tape s t a,by simp [tape_length],tail_head t ab n,?_⟩
  have l : 2+width s t+1 ≤ cap s (t+1) := by
    have := cap_grows s t
    have v : 1≤delta s := by cases s <;> decide
    unfold cap at *;omega
  obtain ⟨k,h⟩ := Nat.exists_eq_add_of_le l
  refine ⟨[],replicate k a,?_⟩
  rw [flatten_cons,tape_word,h,←replicate_append_replicate,←replicate_append_replicate,
    ←replicate_append_replicate]
  simp [append_assoc,replicate_succ]
end Patterns
