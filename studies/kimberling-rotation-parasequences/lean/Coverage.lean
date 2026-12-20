import Greedy

namespace Para
open Finset

def Shield (R : Relation) (m u : ℕ) :=
  0 < u ∧ R u m ∧ ∀ x y, R x y → R y u ∨ R x u ∨ R x m

def Reserve (R : Relation) (m M : ℕ) :=
  ∃ g : ℕ → ℕ, Set.InjOn g ↑(range (m+1)) ∧
    ∀ j ≤ m, Shield R m (g j) ∧ g j ≤ M

variable {R : Relation} {m M P : ℕ} {r : ℕ → ℕ}

theorem Run.spare (hr : Run R r) (hm : 0 < m) (h : Reserve R m M)
    (f : Free r (P+2) m) : ∃ u, Shield R m u ∧ u ≤ M ∧ Free r P u := by
  obtain ⟨g,hg,ha⟩ := h
  by_contra! bad
  have he (j : ℕ) : ∃ i, j ≤ m → i < P ∧ r i = g j := by
    by_cases hj : j ≤ m
    · obtain ⟨hu,hb⟩ := ha j hj
      have hx := bad (g j) hu hb
      unfold Free at hx
      push Not at hx
      obtain ⟨i,h1,h2⟩ := hx
      exact ⟨i,fun _ => ⟨h1,h2⟩⟩
    · exact ⟨0,fun hp => (hj hp).elim⟩
  choose a ha' using he
  have hj (j : ℕ) (h : j ≤ m) : r (a j+2) ≤ m := by
    obtain ⟨hb,hu⟩ := ha' j h
    apply hr.least (by omega) hm
    · rw [Nat.add_sub_cancel,hu]
      exact (ha j h).1.2.1
    · exact fun i hi => f i (by omega)
  have c : #(range (m+1)) ≤ #(range m) := by
    apply card_le_card_of_injOn (fun j => r (a j+2)-1)
    · intro j hh
      have h := hj j (Nat.le_of_lt_succ (mem_range.mp hh))
      exact mem_range.mpr (by omega : r (a j+2)-1 < m)
    · intro i hi j hj he
      change r (a i+2)-1=r (a j+2)-1 at he
      have h1 := hr.pos (a i+2)
      have h2 := hr.pos (a j+2)
      have e : a i=a j := Nat.add_right_cancel (hr.injective (by omega : r (a i+2)=r (a j+2)))
      apply hg hi hj
      rw [← (ha' i (Nat.le_of_lt_succ (mem_range.mp hi))).2,
        ← (ha' j (Nat.le_of_lt_succ (mem_range.mp hj))).2,e]
  rw [card_range,card_range] at c
  omega

theorem Run.pair_bound (hr : Run R r) (hm : 0 < m) (hb : m ≤ M)
    (f : Free r (P+2) m) {u : ℕ} (hu : Shield R m u) (hu' : u ≤ M) (fu : Free r P u)
    {i : ℕ} (hi : 3 ≤ i) (hi' : i < P) : r i ≤ M ∨ r (i-2) ≤ M := by
  rcases hu.2.2 _ _ (hr.edge (by omega : 0 < i-2)) with h | h | h
  · exact Or.inl ((hr.least (by omega) hu.1 h (fun j hj => fu j (by omega))).trans hu')
  · exact Or.inr ((hr.least (by omega) hu.1 h (fun j hj => fu j (by omega))).trans hu')
  · exact Or.inr ((hr.least (by omega) hm h (fun j hj => f j (by omega))).trans hb)

theorem Run.cover (hr : Run R r) (hm : 0 < m) (hb : m ≤ M) (h : Reserve R m M) :
    ∃ i < 2*M+6, r i = m := by
  by_contra! bad
  have f : Free r (2*M+4+2) m := bad
  obtain ⟨u,hu,hu',fu⟩ := hr.spare hm h f
  let J (j : ℕ) := if r (j+3) ≤ M then r (j+3)-1 else M+(r (j+1)-1)
  have c : #(range (2*M+1)) ≤ #(range (2*M)) := by
    apply card_le_card_of_injOn J
    · intro j hj
      have hj' := mem_range.mp hj
      have he := hr.pair_bound hm hb f hu hu' fu (by omega : 3 ≤ j+3) (by omega)
      rw [show j+3-2=j+1 by omega] at he
      apply mem_range.mpr
      unfold J
      split <;> omega
    · intro i _ j _ e
      have hi1 := hr.pos (i+1)
      have hj1 := hr.pos (j+1)
      have hi3 := hr.pos (i+3)
      have hj3 := hr.pos (j+3)
      unfold J at e
      split at e <;> split at e
      · exact Nat.add_right_cancel (hr.injective (by omega : r (i+3) = r (j+3)))
      · omega
      · omega
      · exact Nat.add_right_cancel (hr.injective (by omega : r (i+1) = r (j+1)))
  rw [card_range,card_range] at c
  omega

theorem unbounded_reserve (hm : 0 < m)
    (h : ∀ B, ∃ u, B < u ∧ Shield R m u) :
    ∃ M, m ≤ M ∧ Reserve R m M := by
  classical
  let g := Nat.rec (motive:=fun _ => ℕ) (Classical.choose (h m))
    (fun _ a => Classical.choose (h a))
  have hs (i : ℕ) : g i < g (i+1) := (Classical.choose_spec (h (g i))).1
  have hh : StrictMono g := strictMono_nat_of_lt_succ hs
  have h0 : m < g 0 := (Classical.choose_spec (h m)).1
  refine ⟨g m,h0.le.trans (hh.monotone hm.le),g,hh.injective.injOn,fun j hj => ?_⟩
  refine ⟨?_,hh.monotone hj⟩
  cases j with
  | zero => exact (Classical.choose_spec (h m)).2
  | succ j => exact (Classical.choose_spec (h (g j))).2

end Para
