import USP.Validity

/-!
# The language of strong uniquely solvable puzzles

A valid numeric input gives a puzzle on its row and column indices. Encoding
this puzzle in index order recovers the input exactly. This connects the
language defined by permutations of puzzle rows with the certificate language.
-/

namespace SUSP.Cert

open Family

/-- Decode the ternary alphabet. Values above two are excluded by validity. -/
def letter : ℕ → Family
  | 0 => X
  | 1 => Y
  | _ => Z

theorem code_letter {d : ℕ} (hd : d < 3) : code (letter d) = d := by
  have : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases this with rfl | rfl | rfl <;> rfl

def puzzle (x : ℕ × Table) (i : Fin x.2.length) (j : Fin x.1) : Family :=
  letter ((x.2.get i).getD j.val 0)

def StrongUSP : Set (ℕ × Table) := {x | valid x ∧ Strong (puzzle x)}

variable {x : ℕ × Table}

theorem word_puzzle (hx : valid x) :
    word (puzzle x) (List.finRange x.1) = x.2.get := by
  funext i
  obtain ⟨hlen, hd⟩ := hx.2 _ (x.2.get_mem i)
  apply List.ext_getElem (by rw [word_length, List.length_finRange, hlen])
  intro j _ hj
  simp only [word, List.getElem_map, List.getElem_finRange]
  change code (letter ((x.2.get i).getD j 0)) = (x.2.get i)[j]
  rw [List.getD_eq_getElem _ _ hj]
  exact code_letter (hd _ (List.getElem_mem hj))

theorem table_puzzle (hx : valid x) :
    table (puzzle x) (List.finRange x.2.length) (List.finRange x.1) = x.2 := by
  rw [table, word_puzzle hx, List.map_get_finRange]

theorem puzzle_injective (hx : valid x) : Function.Injective (puzzle x) := by
  intro i j h
  apply List.nodup_iff_injective_get.mp hx.1
  rw [← word_puzzle hx]
  exact congrArg (fun f => (List.finRange x.1).map fun k => code (f k)) h

theorem StrongUSP_eq : StrongUSP = badᶜ := by
  ext x
  by_cases hx : valid x
  · have h := bad_compl_table_iff (puzzle_injective hx) (List.nodup_finRange _)
      List.mem_finRange List.mem_finRange
    rw [List.length_finRange, table_puzzle hx, Prod.mk.eta] at h
    exact ⟨fun hs => h.mpr hs.2, fun hb => ⟨hx, h.mp hb⟩⟩
  · simp [StrongUSP, bad, hx]

end SUSP.Cert
