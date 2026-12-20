import Lower
import AllMarkers
namespace Minimum

theorem construction {b : ℕ} (hb : 3≤b) (m : ℕ) :
    Crucial (stack b m (b+1)).reverse (b+1) (m+3) ∧
    (stack b m (b+1)).reverse.length=Target (b+1) (m+3) := by
  refine ⟨⟨?_,free_forward.mp ?_,fun _ hx ux => extensions hb hx ux⟩,?_⟩
  · intro x
    rw [List.mem_reverse]
    exact alphabet hb m x
  · rw [Free,List.reverse_reverse]
    exact no_runs (stack_clear hb m) (by omega)
  · rw [List.length_reverse,total_length hb]

theorem upper_bound {k n : ℕ} (hk : 4≤k) (hn : 3≤n) :
    ∃ w, Crucial w k n ∧ w.length=Target k n := by
  obtain ⟨b,e⟩ := Nat.exists_eq_add_of_le (show 1≤k by omega)
  obtain ⟨m,f⟩ := Nat.exists_eq_add_of_le hn
  rw [e,Nat.add_comm 1,f,Nat.add_comm 3]
  exact ⟨_,construction (by omega) m⟩

theorem explicit_minimum (k n : ℕ) (hk : 4≤k) (hn : 100*k*k≤n) : Attained k n := by
  exact ⟨upper_bound hk (by nlinarith),fun _ h => lower_bound hk hn h.2.2⟩

/-- Glen, Halldórsson and Kitaev, DMTCS 12(5), p. 94, Conjecture 1. -/
theorem glen_halldorsson_kitaev : Conjecture :=
  fun k hk => ⟨100*k*k,fun n hn => explicit_minimum k n hk hn⟩
end Minimum
