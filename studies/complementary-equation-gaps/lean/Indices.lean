import Equation

namespace Complementary

structure Indices (a r : ℕ → ℕ) : Prop where
  increasing : StrictMono r
  exact_set : ∀ n, (∃ i, r i = n) ↔ a n = 7*n+4

def Gaps (r : ℕ → ℕ) := Set.range (fun n => r (n+1)-r n)

theorem hits (n : ℕ) : bit (9*n+1) = true ∧ bit (9*n+5) = true := by
  rw [show 9*n+1=3*(3*n)+1 by omega,one,zero,
    show 9*n+5=3*(3*n+1)+2 by omega,two,show 2*(3*n+1)+1=3*(2*n+1) by omega,zero]
  decide

theorem bounded_wait (n : ℕ) : ∃ j, n < j ∧ j ≤ n+5 ∧ bit j = true := by
  let k := n/9
  have u : 9*k ≤ n ∧ n < 9*k+9 := by unfold k; omega
  by_cases h : n < 9*k+1
  · exact ⟨_,h,by omega,(hits k).1⟩
  by_cases g : n < 9*k+5
  · exact ⟨_,g,by omega,(hits k).2⟩
  exact ⟨9*(k+1)+1,by omega,by omega,(hits (k+1)).1⟩

theorem next_hit (n : ℕ) : ∃ j, n < j ∧ bit j = true := by
  obtain ⟨j,h,_,g⟩ := bounded_wait n
  exact ⟨j,h,g⟩

noncomputable def R : ℕ → ℕ
  | 0 => 1
  | n+1 => Nat.find (next_hit (R n))

theorem R_mono : StrictMono R := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [R]
  exact (Nat.find_spec (next_hit (R i))).1

theorem R_bit (n : ℕ) : bit (R n) = true := by
  cases n with
  | zero => rw [R]; simpa [show bit 0 = false from zero 0] using one 0
  | succ n =>
    rw [R]
    exact (Nat.find_spec (next_hit (R n))).2

theorem enumeration : Indices A R := by
  refine ⟨R_mono,fun n => ?_⟩
  rw [mark solution]
  constructor
  · rintro ⟨i,rfl⟩
    exact R_bit i
  intro h
  have hi : ∃ i, n ≤ R i := ⟨n,R_mono.id_le n⟩
  refine ⟨Nat.find hi, Nat.le_antisymm ?_ (Nat.find_spec hi)⟩
  generalize e : Nat.find hi = j
  cases j with
  | zero =>
    have h0 : n ≠ 0 := by
      intro he
      subst n
      have t : bit 0 = false := zero 0
      simp [t] at h
    rw [R]
    omega
  | succ j =>
    have k : R j < n := lt_of_not_ge (Nat.find_min hi (show j < Nat.find hi by omega))
    rw [R]
    exact Nat.find_min' (next_hit (R j)) ⟨k,h⟩

variable {a b r : ℕ → ℕ}

theorem marks (p : Pair a b) (q : Indices a r) (n : ℕ) :
    (∃ i, r i=n) ↔ bit n = true := (q.exact_set n).trans (mark p n)

theorem gap_le (p : Pair a b) (q : Indices a r) (i : ℕ) : r (i+1)-r i ≤ 5 := by
  obtain ⟨j,h,g,f⟩ := bounded_wait (r i)
  obtain ⟨k,rfl⟩ := (marks p q _).mpr f
  have hk : i+1 ≤ k := q.increasing.lt_iff_lt.mp h
  have := q.increasing.monotone hk
  omega

theorem realized (p : Pair a b) (q : Indices a r) {n d : ℕ} (hd : 1 ≤ d)
    (h : bit n = true) (g : bit (n+d) = true)
    (empty : ∀ t : ℕ, 0<t → t<d → bit (n+t) = false) : d ∈ Gaps r := by
  obtain ⟨i,rfl⟩ := (marks p q _).mpr h
  obtain ⟨j,hj⟩ := (marks p q _).mpr g
  have hij : i+1 ≤ j := q.increasing.lt_iff_lt.mp (by omega)
  have ei : i+1 = j := by
    by_contra hn
    have z := q.increasing (show i+1 < j by omega)
    have y := q.increasing (show i < i+1 by omega)
    have v := empty (r (i+1)-r i) (by omega) (by omega)
    rw [Nat.add_sub_of_le y.le] at v
    have w := (marks p q _).mp ⟨i+1,rfl⟩
    simp [w] at v
  exact ⟨i,by dsimp; rw [ei,hj]; omega⟩

def approx : ℕ → ℕ → Bool
  | 0, _ => false
  | k+1, n =>
    if n%3 = 0 then false else if n%3 = 1 then !(approx k (n/3)) else !(approx k (2*(n/3)+1))

theorem approx_eq (k n : ℕ) (h : n < k) : bit n = approx k n := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [bit,approx]
    split
    · rfl
    split
    · rw [ih _ (by omega)]
    rw [ih _ (by omega)]

theorem gap_set (p : Pair a b) (q : Indices a r) : Gaps r = {1,2,3,4,5} := by
  ext d
  constructor
  · rintro ⟨i,rfl⟩
    have g := gap_le p q i
    have l := q.increasing (show i < i+1 by omega)
    simp
    omega
  intro h
  simp at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · apply realized p q (n:=13) (by decide)
    · rw [approx_eq 75 _ (by decide)]; decide
    · rw [approx_eq 75 _ (by decide)]; decide
    intro t ht ht'
    omega
  · apply realized p q (n:=5) (by decide)
    · rw [approx_eq 75 _ (by decide)]; decide
    · rw [approx_eq 75 _ (by decide)]; decide
    intro t ht ht'
    interval_cases t; rw [approx_eq 75 _ (by decide)]; decide
  · apply realized p q (n:=7) (by decide)
    · rw [approx_eq 75 _ (by decide)]; decide
    · rw [approx_eq 75 _ (by decide)]; decide
    intro t ht ht'
    interval_cases t <;> rw [approx_eq 75 _ (by decide)] <;> decide
  · apply realized p q (n:=1) (by decide)
    · rw [approx_eq 75 _ (by decide)]; decide
    · rw [approx_eq 75 _ (by decide)]; decide
    intro t ht ht'
    interval_cases t <;> rw [approx_eq 75 _ (by decide)] <;> decide
  · apply realized p q (n:=68) (by decide)
    · rw [approx_eq 75 _ (by decide)]; decide
    · rw [approx_eq 75 _ (by decide)]; decide
    intro t ht ht'
    interval_cases t <;> rw [approx_eq 75 _ (by decide)] <;> decide

end Complementary
