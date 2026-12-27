import Lengths

/-! Sharp finite column tests and explicit failure witnesses. -/
namespace WeylWalk

open Step

variable {p i k N : ℕ}

theorem target_up (n i : ℕ) : target (ups n) i = i+n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [show ups (n+1) = U :: ups n from List.replicate_succ ..,target,next,ih]
    omega

theorem live_ups (hp : p.Prime) (h : N = 0 ∨ i+k < N) :
    Alive p N (ups k) i := by
  induction k generalizing i with
  | zero => simp [Alive,ups,gain,hp.not_dvd_one]
  | succ k ih =>
    have hh : ¬N ∣ i+1 := by
      rcases h with rfl|h
      · simp
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (by omega)
    rw [show ups (k+1) = U :: ups k from List.replicate_succ .., alive_cons hp, next,
      weight,ite_eq_right hh]
    exact ⟨hp.not_dvd_one,ih (by omega)⟩

theorem pred_residue (hp : 0 < p) (h : i % p ≠ 0) : (i-1)%p+1 = i%p := by
  obtain _|j := i
  · simp at h
  have hh := Nat.mod_lt j hp
  rcases (show j%p+1 ≤ p by omega).eq_or_lt with he|he
  · rw [←Nat.mod_add_mod,he,Nat.mod_self] at h
    contradiction
  rw [Nat.add_sub_cancel,← Nat.mod_add_mod j p 1,Nat.mod_eq_of_lt he]

theorem live_downs (hp : p.Prime) (N i k : ℕ) :
    Alive p N (downs k) i ↔ k ≤ i%p := by
  induction k generalizing i with
  | zero => simp [Alive,downs,gain,hp.not_dvd_one]
  | succ k ih =>
    rw [show downs (k+1) = D :: downs k from List.replicate_succ ..,alive_cons hp,
      weight,next,ih,Nat.dvd_iff_mod_eq_zero]
    by_cases h : i % p = 0
    · simp [h]
    have := pred_residue hp.pos h
    omega

theorem kill (hp : p.Prime) (N i : ℕ) : ¬ Alive p N (downs p) i :=
  fun h => (Nat.mod_lt i hp.pos).not_ge ((live_downs hp _ _ _).mp h)

theorem act_down {R : Type} [Ring R] (u d : R) (n : ℕ) :
    act u d (downs n) = d^n := by
  induction n with
  | zero => simp [downs,act]
  | succ n ih => rw [show downs (n+1) = D :: downs n from List.replicate_succ ..,
      act,operator,ih,pow_succ]

theorem zero_iff (K : Type) [Field K] [CharP K p] (hp : p.Prime) (h : p ∣ N) (w : Word) :
    image K N p w = 0 ↔ ∀ i < p, ¬Alive p N w i := by
  have hz : image K N p (downs p) = 0 := (act_down _ _ _).trans (rel_down K N p hp.ne_zero)
  rw [←hz,word_tests K p N hp.pos h]
  exact ⟨fun e i hi a => kill hp N i ((agree_live (e i hi)).mp a),
    fun f i hi => agree_dead (f i hi) (kill hp N i)⟩

def isolate (p i : ℕ) : Word := ups (p-1-i) ++ downs (p-1)

theorem isolate_iff (hp : p.Prime) (h : p ∣ N) (hi : i < p) {j : ℕ} (hj : j < p) :
    Alive p N (isolate p i) j ↔ j = i := by
  have hp0 := hp.pos
  rw [isolate,alive_append hp,target_up,live_downs hp]
  constructor
  · rintro ⟨_,he⟩
    by_cases ha : j+(p-1-i) < p
    · rw [Nat.mod_eq_of_lt ha] at he
      omega
    rw [Nat.mod_eq_sub_mod (by omega : j+(p-1-i) ≥ p), Nat.mod_eq_of_lt (by omega)] at he
    omega
  rintro rfl
  refine ⟨live_ups hp ?_,?_⟩
  · by_cases e : N = 0
    · exact Or.inl e
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero e) h
    omega
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- Removing any column makes the equality test unsound, already on short words. -/
theorem indispensable (K : Type) [Field K] [CharP K p] (hp : p.Prime)
    (h : p ∣ N) (hi : i < p) :
    image K N p (isolate p i) ≠ image K N p (downs p) ∧
    (∀ j < p, j ≠ i → Agree p N (isolate p i) (downs p) j) ∧
    (isolate p i).length = 2*(p-1)-i := by
  refine ⟨?_,fun j hj ne => agree_dead (mt (isolate_iff hp h hi hj).mp ne) (kill hp _ _),?_⟩
  · intro e
    have eh := (word_tests K p N hp.pos h _ _).mp e
    exact kill hp N i ((agree_live (eh i hi)).mp ((isolate_iff hp h hi hi).mpr rfl))
  simp only [isolate,ups,downs,List.length_append,List.length_replicate]
  omega

theorem active_image (K : Type) [Field K] [CharP K p] (hp : p.Prime) (w : Word) :
    image K p p w ≠ 0 ↔ dip w + rise w < p := by
  rw [←active_iff hp, ne_eq,zero_iff K hp (dvd_refl _)]
  unfold Active
  push Not
  rfl

end WeylWalk
