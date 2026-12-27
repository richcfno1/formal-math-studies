import Init

/-! Natural-letter substitution and its finite iterates. -/

namespace Bonacci

abbrev Word := List Nat

def lift (a : Nat) (b : Word) : Word := b.map (fun x => x + a)

theorem lift_zero (b : Word) : lift 0 b = b := by simp [lift]

theorem lift_add (a c : Nat) (b : Word) :
    lift (a + c) b = lift c (lift a b) := by simp [lift, Nat.add_assoc, Function.comp_def]

theorem lift_mem {x a : Nat} {b : Word} :
    x ∈ lift a b ↔ ∃ y, y ∈ b ∧ y + a = x := List.mem_map

theorem lift_ne {b : Word} (a : Nat) (h : b ≠ []) : lift a b ≠ [] := by
  simp [lift, h]

def image (k x : Nat) : Word :=
  if x % k + 1 < k then [x - x % k, x + 1] else [x + 1]

def expand (k : Nat) : Nat → Word → Word
  | 0, w => w
  | n+1, w => expand k n (w.flatMap (image k))

def row (k n i : Nat) : Word := expand k n [i]

def word (k n : Nat) : Word := row k n 0

theorem expand_append (k n : Nat) (u v : Word) :
    expand k n (u ++ v) = expand k n u ++ expand k n v := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih => simp only [expand, List.flatMap_append, ih]

theorem image_lift (k x : Nat) : image k (x + k) = lift k (image k x) := by
  have h := Nat.mod_le x k
  unfold image
  rw [Nat.add_mod_right]
  split <;> simp [lift] <;> omega

theorem expand_lift (k n : Nat) (u : Word) :
    expand k n (lift k u) = lift k (expand k n u) := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    have h : (lift k u).flatMap (image k) = lift k (u.flatMap (image k)) := by
      simp only [lift, List.flatMap_map, List.map_flatMap, image_lift]
    rw [expand, h, ih, expand]

theorem row_step {k i : Nat} (h : i + 1 < k) (n : Nat) :
    row k (n+1) i = word k n ++ row k n (i+1) := by
  have e : image k i = [0, i+1] := by
    simp [image, Nat.mod_eq_of_lt (show i < k by omega), h]
  change expand k n ([i].flatMap (image k)) = expand k n [0] ++ expand k n [i+1]
  rw [← expand_append]
  simp [e]

theorem row_final {k i : Nat} (h : i+1 = k) (n : Nat) :
    row k (n+1) i = lift k (word k n) := by
  have e : image k i = [k] := by
    simp [image, Nat.mod_eq_of_lt (show i < k by omega), h]
  change expand k n ([i].flatMap (image k)) = lift k (expand k n [0])
  rw [← expand_lift]
  simp [e, lift]

theorem word_step {k : Nat} (hk : 2 ≤ k) (n : Nat) :
    word k (n+1) = word k n ++ row k n 1 := row_step hk n

theorem word_head {k : Nat} (hk : 2 ≤ k) (n : Nat) : ∃ u, word k n = 0 :: u := by
  induction n with
  | zero => exact ⟨[], rfl⟩
  | succ n ih =>
    obtain ⟨u, hu⟩ := ih
    exact ⟨u ++ row k n 1, by rw [word_step hk, hu]; rfl⟩

theorem row_head {k i : Nat} (hk : 2 ≤ k) (hi : i < k) (n : Nat) :
    ∃ a u, row k n i = a :: u ∧ a ≤ k ∧ (a = k → i+1 = k) ∧ (i = 0 → a = 0) ∧
      (n = 0 → a = i) := by
  cases n with
  | zero => exact ⟨i, [], rfl, by omega, by omega, fun h => h, fun _ => rfl⟩
  | succ n =>
    obtain ⟨u, hu⟩ := word_head hk n
    by_cases he : i+1 = k
    · exact ⟨k, lift k u, by simp [row_final he, hu, lift], by omega, by omega,
        by omega, by omega⟩
    · exact ⟨0, u ++ row k n (i+1), by rw [row_step (by omega), hu]; rfl,
        by omega, by omega, by omega, by omega⟩

theorem expand_last (k n a : Nat) : ∃ u, expand k n [a] = u ++ [a+n] := by
  induction n generalizing a with
  | zero => exact ⟨[], rfl⟩
  | succ n ih =>
    obtain ⟨v, hv⟩ := ih (a+1)
    obtain ⟨w, hw⟩ : ∃ w, image k a = w ++ [a+1] := by
      unfold image
      split
      · exact ⟨[_], rfl⟩
      · exact ⟨[], rfl⟩
    refine ⟨expand k n w ++ v, ?_⟩
    rw [expand, List.flatMap_cons, List.flatMap_nil, List.append_nil, hw, expand_append,
      hv, List.append_assoc, show a+1+n = a+(n+1) by omega]

theorem word_last (k n : Nat) : ∃ u, word k n = u ++ [n] := by
  simpa [word, row] using expand_last k n 0

theorem expand_max (k n a : Nat) (u : Word) (hu : ∀ x ∈ u, x ≤ a) :
    ∀ x ∈ expand k n u, x ≤ a+n := by
  induction n generalizing a u with
  | zero => exact hu
  | succ n ih =>
    rw [expand, show a+(n+1)=a+1+n by omega]
    apply ih
    intro x hx
    obtain ⟨y, hy, he⟩ := List.mem_flatMap.mp hx
    specialize hu y hy
    unfold image at he
    split at he <;> simp at he <;> omega

theorem word_max (k n : Nat) : ∀ x ∈ word k n, x ≤ n := by
  simpa [word, row] using expand_max k n 0 [0] (by simp)

end Bonacci
