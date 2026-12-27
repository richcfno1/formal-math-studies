import Criterion

/-! The long transient is sharp at every factor length from two on. -/

namespace Bonacci

theorem word_prefix {k : Nat} (hk : 2 ≤ k) {m n : Nat} (h : m ≤ n) :
    word k m <+: word k n := by
  induction h with
  | refl => exact List.prefix_rfl
  | step _ ih => rw [word_step hk]; exact List.prefix_append_of_prefix ih

theorem word_length {k : Nat} (hk : 2 ≤ k) (n : Nat) : n+1 ≤ (word k n).length := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    obtain ⟨x, v, he, _⟩ := row_head hk (show 1 < k by omega) n
    rw [word_step hk, he, List.length_append, List.length_cons]
    omega

theorem tail_factor {k a : Nat} {t : Word} (hk : 3 ≤ k) (ha : 0 < a)
    (ht : t <+: word k (a-1)) : Appears k (a :: t) := by
  obtain ⟨u, hu⟩ := word_last k a
  have hl : row k a 1 = word k (a-1) ++ row k (a-1) 2 := by
    simpa [show a-1+1=a by omega] using row_step (k := k) (i := 1) (by omega) (a-1)
  obtain ⟨v, hv⟩ := ht
  refine ⟨a+1, u, v ++ row k (a-1) 2, ?_⟩
  rw [word_step (by omega), hu, hl, ← hv]
  simp

theorem tail_cross {k a : Nat} {t : Word} (hk : 2 ≤ k)
    (ht : t <+: word k (a-1)) (hn : t ≠ []) :
    Crosses (lift k (a :: t)) (word k (a+k)) (lift k (word k (a+k-1))) := by
  obtain ⟨u, hu⟩ := word_last k (a+k)
  have hm : t <+: word k (a+k-1) := ht.trans (word_prefix hk (by omega))
  refine ⟨[a+k], by simp, ⟨u, hu.symm⟩, ?_, ?_⟩
  · exact List.cons_prefix_cons.mpr ⟨rfl, List.IsPrefix.map (fun x => x+k) hm⟩
  · simp [lift, List.cons_prefix_cons, List.prefix_nil, hn]

def witness (k a m : Nat) : Word := a :: (word k (a-1)).take m

theorem sharp_all_lengths {k a m : Nat} (hk : 3 ≤ k) (hm : 0 < m) (ha : m ≤ a) (j : Nat) :
    let b := raised k (witness k a m) (j+1)
    b.length = m+1 ∧ floorLetter b = (j+1)*k ∧ ceilingLetter b = a+(j+1)*k ∧
      Appears k b ∧ Exact k (counts k b) (j+2) ∧
      Degree (power (D k) (j+2) ⊛ counts k b) (ceilingLetter b + 2*k-2) := by
  have hk' : 2 ≤ k := by omega
  let t := (word k (a-1)).take m
  have ht : t <+: word k (a-1) := List.take_prefix _ _
  have len : t.length = m := by
    have := word_length hk' (a-1)
    rw [show t=(word k (a-1)).take m by rfl, List.length_take]
    omega
  have hn : t ≠ [] := List.length_pos_iff.mp (by omega)
  have hz : 0 ∈ t := by
    obtain ⟨u, hu⟩ := word_head hk' (a-1)
    cases m with
    | zero => omega
    | succ i => simp [t, hu]
  have hl : Low k (a :: t) := ⟨0, List.mem_cons_of_mem a hz, by omega⟩
  have hu : ∀ x ∈ a :: t, x ≤ a := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.le_refl _
    · have := word_max k (a-1) x (ht.subset hx)
      omega
  have hf := tail_factor hk (by omega) ht
  have hc := (transient_iff hk' hl hu j).mpr (tail_cross hk' ht hn)
  have he := top_exact hk' (tower_full hk' hl hf (j+1))
  let b := raised k (a :: t) (j+1)
  have hlen : b.length = m+1 := by simp [b, raised, lift, len]
  have hb : b ≠ [] := raised_ne k _ (low_ne hl)
  have hmin : floorLetter b = (j+1)*k := by
    obtain ⟨hf', hle⟩ := floor_spec hb
    obtain ⟨x, _, hx⟩ := lift_mem.mp hf'
    have := hle (0+(j+1)*k) (lift_mem.mpr ⟨0, List.mem_cons_of_mem a hz, rfl⟩)
    omega
  have hmax : ceilingLetter b = a+(j+1)*k := by
    obtain ⟨hf', hle⟩ := ceiling_spec hb
    obtain ⟨x, hx, hx'⟩ := lift_mem.mp hf'
    have := hle (a+(j+1)*k) (lift_mem.mpr ⟨a, by simp, rfl⟩)
    have := hu x hx
    omega
  refine ⟨hlen, hmin, hmax, (appears_level hk' (low_ne hl) j).mpr
    (appears_up hk' (low_ne hl) hf), he, ?_⟩
  rw [show ceilingLetter (raised k (witness k a m) (j+1)) = _ from hmax]
  exact hc

end Bonacci
