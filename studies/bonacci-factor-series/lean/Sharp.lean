import Language

/-! Both exponent choices occur in every positive generation. The recognition
window is attained along an infinite family at every k. -/

namespace Bonacci

def First (k : Nat) (b : Word) (t : Nat) : Prop :=
  (∀ n, n < t → counts k b n = 0) ∧ counts k b t ≠ 0

theorem first_iff {k t : Nat} {b : Word} (hk : 2 ≤ k) (hb : b ≠ []) (ht : First k b t)
    (n : Nat) : b <:+: word k n ↔ t ≤ n := by
  rw [← occ_pos hb]
  change 0 < counts k b n ↔ _
  constructor
  · exact fun h => Nat.le_of_not_lt (fun he => (Int.ne_of_gt h) (ht.1 n he))
  · intro hn
    have h := counts_mono hk b hn
    have h' : 0 ≤ counts k b t := occ_nonneg _ _
    have := ht.2
    omega

theorem first_lift {k t : Nat} {b : Word} (hk : 2 ≤ k) (hb : b ≠ []) (ht : First k b t)
    (h : ∀ x ∈ b, 0 < x) : First k (lift k b) (t+k) := by
  have hz : ∀ n, n < t+k → counts k (lift k b) n = 0 := by
    apply D_initial_rev hk
    rw [count_lift_high hk hb h]
    intro n hn
    unfold delay
    split
    · rfl
    · exact ht.1 _ (by omega)
  refine ⟨hz, fun he => ht.2 ?_⟩
  apply zero_down (L := t+1) hk _ t (by omega)
  intro n hn
  by_cases hn' : n = t+k
  · exact hn'.symm ▸ he
  · exact hz n (by omega)

theorem zero_pair {k : Nat} (hk : 2 ≤ k) : ¬ Appears k [0,0] := by
  have hf : ∀ n, counts k [0,0] n = 0 := by
    apply D_clear hk
    rw [count_low (x := 0) (by simp) (by omega)]
    intro n
    apply defect_zero hk
    constructor
    · intro _
      simp [occ, List.cons_prefix_cons, List.prefix_nil]
    · intro j m y _ _ _ _ _ hy
      simp
      omega
  exact fun h => (occurs_iff (by simp)).mp h |>.elim fun n hn => hn (hf n)

theorem pair_block {k : Nat} (hk : 2 ≤ k) (i n : Nat) (hi : i+1 < k)
    (he : i+n = 2*k-1) : [k,k] <:+: row k n i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [row_step hi]
    by_cases h : i+2 = k
    · have hen : n = k := by omega
      obtain ⟨u, hu⟩ := word_last k n
      obtain ⟨v, hv⟩ := word_head hk (k-1)
      have hr : row k n (i+1) = lift k (word k (k-1)) := by
        rw [show n=k-1+1 by omega, row_final h]
      rw [hu, hr, hv, hen]
      exact ⟨u, lift k v, by simp [lift]⟩
    · exact (ih (i+1) (by omega) (by omega)).trans (List.suffix_append _ _).isInfix

theorem pair_first {k : Nat} (hk : 2 ≤ k) : First k [k,k] (2*k-1) := by
  refine ⟨?_, Int.ne_of_gt ((occ_pos (by simp : [k,k] ≠ [])).mpr
    (pair_block hk 0 _ (by omega) (by omega)))⟩
  apply D_initial_rev hk
  have he : lift k [0,0] = [k,k] := by simp [lift]
  have hz : ∀ n, counts k [0,0] n = 0 := by
    intro n
    apply Classical.byContradiction
    exact fun hn => zero_pair hk ((occurs_iff (by simp)).mpr ⟨n, hn⟩)
  rw [← he, count_lift, he]
  intro n hn
  have ht : Separated k [k,k] n := by
    constructor
    · intro _
      simp [occ, List.cons_prefix_cons, List.prefix_nil]
    · intro j m y _ _ _ _ hy _
      simp
      omega
  simp [plus, defect_zero hk ht, delay, hz]

theorem doubles {k : Nat} (hk : 2 ≤ k) (j : Nat) :
    let a := (j+1)*k
    First k [a,a] (a+k-1) ∧ Exact k (counts k [a,a]) (j+1) := by
  have ht : First k [(j+1)*k,(j+1)*k] ((j+1)*k+k-1) := by
    induction j with
    | zero =>
      rw [Nat.one_mul, show k+k-1=2*k-1 by omega]
      exact pair_first hk
    | succ j ih =>
      have hp : 0 < (j+1)*k := Nat.mul_pos (by omega) (by omega)
      have hl := first_lift hk (by simp) ih (by simp [hp])
      rw [Nat.succ_mul (j+1), show (j+1)*k+k+k-1=(j+1)*k+k-1+k by omega]
      simpa [lift] using hl
  have ha : Appears k (lift k [0,0]) := by
    have h : lift k [0,0] = [k,k] := by simp [lift]
    rw [h]
    exact ⟨_, pair_block hk 0 (2*k-1) (by omega) (by omega)⟩
  have he := top_exact hk (tower_reduced hk (by simp) (zero_pair hk) ha j)
  exact ⟨ht, by simpa [tower, raised, lift] using he⟩

theorem singles {k : Nat} (hk : 2 ≤ k) (j : Nat) :
    First k [j*k] (j*k) ∧ Exact k (counts k [j*k]) (j+1) := by
  have ha : Appears k [0] := ⟨0, List.infix_refl _⟩
  have hl : Low k [0] := ⟨0, by simp, by omega⟩
  have he := top_exact hk (tower_full hk hl ha j)
  refine ⟨⟨?_, ?_⟩, by simpa [tower, raised, lift] using he⟩
  · intro n hn
    apply occ_exclude (x := j*k) (by simp)
    intro h
    have := word_max k n _ h
    omega
  · obtain ⟨u, hu⟩ := word_last k (j*k)
    unfold counts
    rw [hu]
    exact Int.ne_of_gt ((occ_pos (by simp)).mpr (List.suffix_append _ _).isInfix)

end Bonacci
