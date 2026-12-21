import Layouts

/-! # Weighted line sums and cancellation of large cells -/

namespace RectTest

def mass (L : List (ℕ × ℕ)) (f : ℕ → ℕ → ℕ) : ℕ :=
  (L.map fun z => f z.1 z.2).sum

def Lines (L M : List (ℕ × ℕ)) : Prop :=
  (∀ i : ℕ, mass L (fun a b => if a = i then 2^b else 0) =
    mass M (fun a b => if a = i then 2^b else 0)) ∧
  (∀ j : ℕ, mass L (fun a b => if b = j then 2^a else 0) =
    mass M (fun a b => if b = j then 2^a else 0)) ∧
  (∀ d : ℤ, mass L (fun a b => if (a : ℤ) - b = d then 2^b else 0) =
    mass M (fun a b => if (a : ℤ) - b = d then 2^b else 0))

/-- Total edge weight in row i and column j, counting their overlap twice. -/
def margin (L : List (ℕ × ℕ)) (i j : ℕ) : ℕ :=
  2^i * mass L (fun a b => if a = i then 2^b else 0) +
  2^j * mass L (fun a b => if b = j then 2^a else 0)

theorem margin_cons (L : List (ℕ × ℕ)) (i j a b : ℕ) :
    margin ((a,b) :: L) i j = margin L i j +
      (if a = i then 2^(a+b) else 0) + (if b = j then 2^(a+b) else 0) := by
  simp only [margin, mass, List.map_cons, List.sum_cons, mul_add, pow_add]
  by_cases ha : a = i <;> by_cases hb : b = j <;> simp [ha, hb] <;> ring

/-- Each occurrence of the cell contributes twice. All other occurrences
contribute at most their own edge weight. -/
theorem margin_bounds (L : List (ℕ × ℕ)) (i j : ℕ) :
    2 * (L.count (i,j) * 2^(i+j)) ≤ margin L i j ∧
    margin L i j ≤ edges L + L.count (i,j) * 2^(i+j) := by
  induction L with
  | nil => simp [margin, edges, mass]
  | cons z L ih =>
    obtain ⟨a, b⟩ := z
    have he : edges ((a,b) :: L) = 2^(a+b) + edges L := rfl
    simp only [margin_cons, he, List.count_cons, beq_iff_eq, Prod.mk.injEq]
    clear he
    have hpos : 0 < (2 : ℕ)^(a+b) := by positivity
    by_cases ha : a = i <;> by_cases hb : b = j <;>
      simp [ha, hb, add_mul] <;> subst_vars <;> omega

/-- One extra copy in one layout would require at least two cell weights
in the other layout to balance both margins. -/
theorem high {L M : List (ℕ × ℕ)} (h : Lines L M) (hl : edges L < 64)
    (hm : edges M < 64) (i j : ℕ) (hij : 5 ≤ i+j) :
    L.count (i,j) = M.count (i,j) := by
  have he : margin L i j = margin M i j := by
    unfold margin
    rw [h.1 i, h.2.1 j]
  have hlb := margin_bounds L i j
  have hmb := margin_bounds M i j
  have hp : 32 ≤ (2 : ℕ)^(i+j) := Nat.pow_le_pow_right (by decide : 0 < 2) hij
  rcases lt_trichotomy (L.count (i,j)) (M.count (i,j)) with hlt | heq | hgt
  · have ha := Nat.mul_le_mul_right (2^(i+j)) (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_mul] at ha
    omega
  · exact heq
  · have ha := Nat.mul_le_mul_right (2^(i+j)) (Nat.succ_le_of_lt hgt)
    rw [Nat.succ_mul] at ha
    omega

end RectTest
