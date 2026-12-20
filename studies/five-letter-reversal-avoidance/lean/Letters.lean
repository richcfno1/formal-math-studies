import Layout

namespace Reversal

def Matches (r s : ℕ) := r = s ∨ (2 ≤ r ∧ 2 ≤ s)

theorem aligned {a b : Fin 3} {r s : ℕ} (h : emit a r = emit b s) : Matches r s := by
  have e := congrArg Fin.val h
  unfold emit at e
  unfold Matches
  split_ifs at e <;> simp only at e <;> omega

theorem same {a b : Fin 3} {r : ℕ} (hr : 2 ≤ r)
    (h : emit a r = emit b r) : a = b := by
  have e := congrArg Fin.val h
  unfold emit at e
  split_ifs at e <;> simp only at e <;> omega

def Link (a b : Fin 5) : Prop :=
  let x := a.val
  let y := b.val
  (x = 0 ∧ y = 1) ∨ (x = 1 ∧ 2 ≤ y) ∨ (2 ≤ x ∧ y = 0) ∨
    (2 ≤ x ∧ y = (x-1)%3+2)

theorem linked {a b : Fin 3} {r s : ℕ} (adj : Adj r s)
    (e : r = 2 → s = 3 → a = b) : Link (emit a r) (emit b s) := by
  unfold Adj at adj
  rcases adj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩
  all_goals simp_all [Link,emit]

theorem directed (a b : Fin 5) (h : Link a b) (g : Link b a) : False := by
  unfold Link at *
  dsimp only at *
  omega

theorem forward (L : Layout) (u : ℕ → Fin 3) (i : ℕ) : Link (code L u i) (code L u (i+1)) := by
  unfold code
  apply linked (circle L i)
  intro _ h3
  have hm := Nat.mod_lt i (pos L)
  have eq := Nat.mod_add_div i (width L)
  rw [← Nat.mod_add_mod] at h3
  have lt : i % width L + 1 < width L := by
    by_contra! bad
    rw [show i % width L + 1 = width L by omega,Nat.mod_self,slot_first] at h3
    contradiction
  rw [show i+1 = i % width L + 1 + width L * (i/width L) by omega,
      Nat.add_mul_div_left _ _ (pos L),Nat.div_eq_of_lt lt,zero_add]

theorem mirror_impossible (L : Layout) (u : ℕ → Fin 3) (i j : ℕ)
    (h : code L u i = code L u (j+1)) (k : code L u (i+1) = code L u j) : False := by
  have a := forward L u i
  rw [h,k] at a
  exact directed _ _ a (forward L u j)

end Reversal
