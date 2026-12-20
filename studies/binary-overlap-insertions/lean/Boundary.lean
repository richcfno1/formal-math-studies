import Move

namespace Overlap

def forced (v : Word) : Bool :=
  headOK (false :: v) && !headOK (false :: (false :: v).take 11) &&
    !headOK (true :: (false :: v).take 11)

/-- In a long overlap, the first eleven letters occur again after a nonempty prefix. -/
theorem copy_inside {w u : Word} {a : Bool} (h : List.IsPrefix (block a u) (a::w))
    (hu : 10 ≤ u.length) : ∃ b, List.IsInfix (b :: (a::w).take 11) w := by
  obtain ⟨t,e⟩ := h
  simp [block] at e
  subst w
  cases u using List.reverseRecOn with
  | nil => simp at hu
  | append_singleton v b =>
    refine ⟨b,v,(v ++ [b]).drop 10 ++ [a] ++ t,?_⟩
    rw [List.take_succ_cons,List.take_append_of_le_length hu]
    have aux (u : Word) : u.take 10 ++ (u.drop 10 ++ (a :: t)) = u ++ (a :: t) := by
      rw [← List.append_assoc,List.take_append_drop]
    simp [aux]

theorem forced_free {w : Word} (hw : Free w) (h : forced (w.take 24) = true) :
    Free (false :: w) := by
  unfold forced at h
  rw [Bool.and_eq_true,Bool.and_eq_true] at h
  have localFree := cons_free.mpr ⟨h.1.1,free_take hw 24⟩
  have dead (b : Bool) : ¬ Free (b :: (false :: w).take 11) := by
    intro bad
    have he := (cons_free.mp bad).1
    have eq : (false::w.take 24).take 11 = (false::w).take 11 := by
      rw [List.take_succ_cons,List.take_succ_cons,List.take_take]
      rfl
    cases b with
    | false =>
      have hh := h.1.2
      rw [eq,he] at hh
      contradiction
    | true =>
      have hh := h.2
      rw [eq,he] at hh
      contradiction
  apply cons_free.mpr
  refine ⟨prefix_iff.mpr ?_,hw⟩
  intro a u hpre
  have ea : a = false := by
    obtain ⟨t,e⟩ := hpre
    simpa [block] using congrArg List.head? e
  subst a
  by_cases hu : 10 ≤ u.length
  · obtain ⟨b,hb⟩ := copy_inside hpre hu
    exact dead b (subfree hw hb)
  have len : (block false u).length ≤ 25 := by rw [block_length]; omega
  have p := hpre.take 25
  rw [List.take_of_length_le len,List.take_succ_cons] at p
  exact localFree false u p.isInfix

end Overlap
