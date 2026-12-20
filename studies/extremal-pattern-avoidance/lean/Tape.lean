import Lengths
namespace Patterns
open List
variable {α β : Type}

theorem distinct_of_map {f : α → β} {xs : List α} (d : (xs.map f).Nodup) : xs.Nodup := by
  rw [nodup_iff_pairwise_ne,pairwise_map] at d
  exact d.imp (fun t e => t (congrArg f e))

theorem by_lengths {s : Bool} {ws : List (List α)}
    (p : ∀ i∈ws.map length, 0<i) (n : s=true → (ws.map length).Nodup) :
    Legal s ws :=
  ⟨fun z hz => length_pos_iff.mp (p z.length (mem_map.mpr ⟨z,hz,rfl⟩)),
    fun h => distinct_of_map (n h)⟩

def tape (s : Bool) (q : Nat) (a : α) := (sizes s q).map (fun i => replicate i a)

theorem tape_length (s : Bool) (q : Nat) (a : α) : (tape s q a).length=q := by
  simp [tape,sizes]

theorem tape_sizes (s : Bool) (q : Nat) (a : α) :
    (tape s q a).map length=sizes s q := by
  simp [tape,map_map,Function.comp_def]

theorem tape_word (s : Bool) (q : Nat) (a : α) :
    (tape s q a).flatten=replicate (width s q) a := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [width_step,←replicate_append_replicate,←ih]
    simp [tape,sizes,range_succ]

theorem dims_pos {s : Bool} {q i : Nat} (p : i ∈ sizes s q) : 0<i := by
  obtain ⟨j,_,rfl⟩ := mem_map.mp p
  cases s <;> simp [sizeAt]

theorem dims_long {q i : Nat} (p : i ∈ sizes true q) : 3≤i := by
  obtain ⟨j,_,rfl⟩ := mem_map.mp p
  simp [sizeAt]

theorem dims_distinct (q : Nat) : (sizes true q).Nodup :=
  (unique_image nodup_range _).mpr (by
    intro i _ j _ e
    simpa [sizeAt] using e)

theorem tape_letter {s : Bool} {q : Nat} {a b : α} {v : List α}
    (h : v ∈ tape s q a) (g : b∈v) : b=a := by
  obtain ⟨i,_,rfl⟩ := mem_map.mp h
  exact (mem_replicate.mp g).2

theorem tape_long {q : Nat} {a : α} {v : List α}
    (h : v ∈ tape true q a) : 3≤v.length := by
  apply dims_long (q:=q)
  rw [← tape_sizes _ _ a]
  exact mem_map.mpr ⟨v,h,rfl⟩

def base (s : Bool) (q : Nat) (a : α) := [a] :: replicate (delta s) a :: tape s q a

theorem legal_base (s : Bool) (q : Nat) (a : α) : Legal s (base s q a) := by
  apply by_lengths
  · rw [base,map_cons,map_cons,tape_sizes,length_replicate]
    intro i h
    rcases mem_cons.mp h with rfl|h
    · simp
    rcases mem_cons.mp h with rfl|h
    · cases s <;> decide
    · exact dims_pos h
  · intro h
    subst s
    rw [base,map_cons,map_cons,tape_sizes,length_replicate]
    change (1::2::sizes true q).Nodup
    exact nodup_cons.mpr ⟨by
      intro h
      rcases mem_cons.mp h with u|u
      · contradiction
      · have := dims_long u;omega,
      nodup_cons.mpr ⟨fun h => by have := dims_long h;omega,dims_distinct q⟩⟩

theorem base_eq (s : Bool) (q : Nat) (a : α) :
    [a]++replicate (delta s) a++replicate (delta s) a++(tape s q a).flatten =
      replicate (cap s q) a := by
  rw [tape_word,show [a]=replicate 1 a from rfl]
  rw [replicate_append_replicate,replicate_append_replicate,replicate_append_replicate]
  congr 1
  unfold cap;omega
end Patterns
