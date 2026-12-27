import LossCount

/-! Arbitrary patterns of zero columns at every sufficiently large displacement. -/
namespace WeylWalk
open Step Finset

def trap (E : Finset ℕ) (j : ℕ) : Word := if j ∈ E then [D,U] else []

def weave (E : Finset ℕ) : ℕ → Word
  | 0 => []
  | k+1 => U :: (trap E (k+1) ++ weave E k)

def sweep (E : Finset ℕ) (p : ℕ) : Word := trap E 0 ++ weave E (p-1)

def pattern (E : Finset ℕ) (p s : ℕ) : Word := sweep E p ++ ups (s-(p-1))

theorem trap_net (E : Finset ℕ) (i : ℕ) : net (trap E i) = 0 := by
  unfold trap; split <;> simp [net,delta]

theorem weave_net (E : Finset ℕ) (k : ℕ) : net (weave E k) = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [weave,net,delta,net_append,trap_net,ih];omega

theorem weave_length (E : Finset ℕ) (k : ℕ) :
    (trap E 0).length + (weave E k).length =
    k + 2 * (E.filter (· ≤ k)).card := by
  induction k with
  | zero =>
    by_cases h : 0 ∈ E
    · have he : E.filter (· ≤ 0) = {0} := by
        ext i
        simp only [mem_filter,mem_singleton,Nat.le_zero]
        exact ⟨fun t => t.2,fun t => ⟨t.symm ▸ h,t⟩⟩
      rw [he]; simp [weave,trap,h]
    · have he : E.filter (· ≤ 0) = ∅ := by
        ext i
        simp only [mem_filter,notMem_empty,iff_false,Nat.le_zero]
        rintro ⟨hi,rfl⟩
        exact h hi
      rw [he]; simp [weave,trap,h]
  | succ k ih =>
    rw [weave,List.length_cons,List.length_append]
    by_cases h : k+1 ∈ E
    · have he : E.filter (· ≤ k+1) = insert (k+1) (E.filter (· ≤ k)) := by
        ext j
        simp only [mem_filter,mem_insert]
        by_cases hj : j = k+1
        · simp [hj,h]
        have ht : j ≤ k+1 ↔ j ≤ k := by omega
        simp [hj,ht]
      have hn : k+1 ∉ E.filter (· ≤ k) := by simp
      rw [he,card_insert_of_notMem hn,show (trap E (k+1)).length = 2 by simp [trap,h]]
      omega
    have he : E.filter (· ≤ k+1) = E.filter (· ≤ k) := by
      ext j
      simp only [mem_filter]
      by_cases hj : j = k+1
      · simp [hj,h]
      rw [show j ≤ k+1 ↔ j ≤ k by omega]
    rw [he,show (trap E (k+1)).length = 0 by simp [trap,h]]
    omega

variable {p i : ℕ} {E : Finset ℕ}

theorem trap_live (hp : p.Prime) (E : Finset ℕ) (j n : ℕ) :
    Alive p 0 (trap E j) n ↔ j ∉ E ∨ ¬p ∣ n := by
  by_cases h : j ∈ E
  · simp only [trap,h,ite_true,alive_cons hp,next,weight]
    simp [Alive,gain,hp.not_dvd_one]
  simp [trap,h,Alive,gain,hp.not_dvd_one]

theorem trap_append (hp : p.Prime) (E : Finset ℕ) (j n : ℕ) (w : Word) :
    Alive p 0 (trap E j ++ w) n ↔ (j ∉ E ∨ ¬p ∣ n) ∧ Alive p 0 w n := by
  rw [alive_append hp]
  have h (a : Alive p 0 (trap E j) n) : target (trap E j) n = n := by
    have e := live_target hp a
    rw [trap_net] at e
    omega
  constructor
  · rintro ⟨a,b⟩
    rw [h a] at b
    exact ⟨(trap_live hp _ _ _).mp a,b⟩
  rintro ⟨a,b⟩
  have v := (trap_live hp _ _ _).mpr a
  exact ⟨v,by rwa [h v]⟩

theorem match_level (hi : i < p) {n j : ℕ} (hj : j < p) (hn : n+j = i+p) :
    p ∣ n ↔ i = j := by
  constructor
  · intro h
    by_cases he : n < p
    · have hw : n = 0 := by
        by_contra! ht
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero ht) h
        omega
      omega
    have ht := Nat.mod_eq_zero_of_dvd h
    rw [Nat.mod_eq_sub_mod (by omega : n ≥ p),Nat.mod_eq_of_lt (by omega)] at ht
    omega
  rintro rfl
  rw [show n = p by omega]

theorem weave_live (hp : p.Prime) (hi : i < p) (E : Finset ℕ)
    {k n : ℕ} (hk : k < p) (hn : n+k+1 = i+p) :
    Alive p 0 (weave E k) n ↔ (1 ≤ i → i ≤ k → i ∉ E) := by
  induction k generalizing n with
  | zero => simp [weave,Alive,gain,hp.not_dvd_one];omega
  | succ k ih =>
    rw [weave,alive_cons hp,weight,next,trap_append hp,match_level (n := n+1) hi hk (by omega),
      ih (by omega) (by omega)]
    have h : ¬ p ∣ (if 0 ∣ n+1 then 0 else 1) := by simp [hp.not_dvd_one]
    by_cases he : i = k+1
    · subst i; simp [hp.not_dvd_one]
    exact ⟨fun t a b => t.2.2 a (by omega),fun t =>
      ⟨h,Or.inr he,fun a b => t a (by omega)⟩⟩

theorem sweep_live (hp : p.Prime) (hi : i < p) (E : Finset ℕ) :
    Alive p 0 (sweep E p) i ↔ i ∉ E := by
  rw [sweep,trap_append hp,weave_live hp hi _ (by omega) (by omega)]
  rcases Nat.eq_zero_or_pos i with rfl|h
  · simp
  simp [Nat.not_dvd_of_pos_of_lt h hi,show 1 ≤ i from h,show i ≤ p-1 by omega]

theorem pattern_data (hp : p.Prime) (he : E ⊆ range p) {s : ℕ} (hs : p-1 ≤ s) :
    net (pattern E p s) = s ∧ excluded p (pattern E p s) = E ∧
      (pattern E p s).length = s + 2 * E.card := by
  have he' : E.filter (· ≤ p-1) = E := filter_true_of_mem (fun i hi => by
    have := mem_range.mp (he hi); omega)
  refine ⟨?_,?_,?_⟩
  · rw [pattern,net_append,sweep,net_append,trap_net,weave_net,(up_shape _).2.2]
    omega
  · ext i
    rw [excluded_iff,pattern,alive_append hp]
    by_cases hi : i < p
    · have hj := live_ups (i := target (sweep E p) i) (k := s-(p-1)) hp (Or.inl rfl)
      simp [sweep_live hp hi,hj,hi]
    have h : i ∉ E := fun h => hi (mem_range.mp (he h))
    simp [hi,h]
  rw [pattern,List.length_append,sweep,List.length_append,weave_length,he',ups,
    List.length_replicate]
  omega

theorem least_pattern (hp : p.Prime) (he : E ⊆ range p) {s : ℕ} (hs : p-1 ≤ s) :
    IsLeast {n : ℕ | ∃ w : Word, net w = s ∧ excluded p w = E ∧ w.length = n}
      (s + 2 * E.card) := by
  obtain ⟨a,b,c⟩ := pattern_data hp he hs
  refine ⟨⟨_,a,b,c⟩,?_⟩
  rintro n ⟨w,h1,h2,rfl⟩
  have := minimum_mask hp w
  rw [h1,h2] at this
  omega

end WeylWalk
