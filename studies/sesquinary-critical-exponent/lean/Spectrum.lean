import Blocks

namespace SQ

def TBound (p m : ℕ) : Prop :=
  (p = 1 ∧ m ≤ 4) ∨
  (p = 2 ∧ m ≤ 3) ∨
  (p = 3 ∧ m ≤ 5) ∨
  (p = 4 ∧ m ≤ 5) ∨
  (p = 5 ∧ m ≤ 6) ∨
  (p = 6 ∧ m ≤ 8) ∨
  (p = 7 ∧ m ≤ 7) ∨
  (p = 9 ∧ m ≤ 12)

def XBound (p m : ℕ) : Prop :=
  (p = 1 ∧ m ≤ 1) ∨
  (p = 2 ∧ m ≤ 7) ∨
  (p = 3 ∧ m ≤ 12) ∨
  (p = 4 ∧ m ≤ 5) ∨
  (p = 5 ∧ m ≤ 5) ∨
  (p = 6 ∧ m ≤ 9) ∨
  (p = 7 ∧ m ≤ 7) ∨
  (p = 9 ∧ m ≤ 15) ∨
  (p = 12 ∧ m ≤ 15) ∨
  (p = 15 ∧ m ≤ 18) ∨
  (p = 18 ∧ m ≤ 24) ∨
  (p = 21 ∧ m ≤ 21) ∨
  (p = 27 ∧ m ≤ 36)

theorem t_bound {i p m : ℕ} (h : Agree t i p m) (hp : 0 < p) (hs : p ≤ m) :
    TBound p m := by
  induction p using Nat.strong_induction_on generalizing i m with
  | ind p ih =>
    by_cases d : p%3=0
    · obtain ⟨r,rfl⟩ := Nat.dvd_of_mod_eq_zero d
      have e := ih (2*r) (by omega) (t_down h) (by omega) (by omega)
      unfold TBound at e
      rcases e with ⟨z,u⟩|⟨z,u⟩|⟨z,u⟩|⟨z,u⟩|⟨z,u⟩|⟨z,u⟩|⟨z,u⟩|⟨z,u⟩
      · omega
      · have : r=1 := by omega
        subst r; norm_num [TBound]; omega
      · omega
      · have : r=2 := by omega
        subst r; norm_num [TBound]; omega
      · omega
      · have : r=3 := by omega
        subst r; norm_num [TBound]; omega
      · omega
      · omega
    · have j := t_short h d
      have small : p = 1 ∨ p = 2 ∨ p = 4 ∨ p = 5 ∨ p = 7 ∨ p = 8 := by omega
      unfold TBound
      rcases small with rfl|rfl|rfl|rfl|rfl|rfl
      · have := t1 h; norm_num; omega
      · have := t2 h; norm_num; omega
      · have := t4 h; norm_num; omega
      · have := t5 h; norm_num; omega
      · have := t7 h; norm_num; omega
      · have := t8 h; exfalso; omega

theorem x_bound {i p m : ℕ} (h : Agree X i p m) (hp : 0 < p) (hs : p ≤ m) :
    XBound p m := by
  by_cases d : p%3=0
  · obtain ⟨r,rfl⟩ := Nat.dvd_of_mod_eq_zero d
    have e := t_bound (x_down h) (by omega) (by omega)
    unfold TBound at e
    rcases e with ⟨rfl,u⟩|⟨rfl,u⟩|⟨rfl,u⟩|⟨rfl,u⟩|⟨rfl,u⟩|⟨rfl,u⟩|⟨rfl,u⟩|⟨rfl,u⟩ <;> norm_num [XBound] <;> omega
  · have j := x_short h d
    have small : p = 1 ∨ p = 2 ∨ p = 4 ∨ p = 5 ∨ p = 7 ∨ p = 8 := by omega
    unfold XBound
    rcases small with rfl|rfl|rfl|rfl|rfl|rfl
    · have := x1 h; norm_num; omega
    · have := x2 h; norm_num; omega
    · have := x4 h; norm_num; omega
    · have := x5 h; norm_num; omega
    · have := x7 h; norm_num; omega
    · have := x8 h; exfalso; omega

def certify (w : Word) (i p m : ℕ) : Bool :=
  (List.range m).all (fun j => w (i+j) == w (i+j+p))

theorem witness {w : Word} {i p m : ℕ} (c : certify w i p m = true) : Agree w i p m := by
  intro j hj
  exact eq_of_beq (List.all_eq_true.mp c _ (List.mem_range.mpr hj))

theorem t_spectrum {p m : ℕ} (hp : 0 < p) (hs : p ≤ m) :
    (∃ i, Agree t i p m) ↔ TBound p m := by
  constructor
  · rintro ⟨i,h⟩
    exact t_bound h hp hs
  · unfold TBound
    rintro (⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩)
    · exact ⟨6,(witness (by decide +kernel : certify t 6 1 4 = true)).cut h⟩
    · exact ⟨6,(witness (by decide +kernel : certify t 6 2 3 = true)).cut h⟩
    · exact ⟨9,(witness (by decide +kernel : certify t 9 3 5 = true)).cut h⟩
    · exact ⟨61,(witness (by decide +kernel : certify t 61 4 5 = true)).cut h⟩
    · exact ⟨49,(witness (by decide +kernel : certify t 49 5 6 = true)).cut h⟩
    · exact ⟨177,(witness (by decide +kernel : certify t 177 6 8 = true)).cut h⟩
    · exact ⟨33,(witness (by decide +kernel : certify t 33 7 7 = true)).cut h⟩
    · exact ⟨266,(witness (by decide +kernel : certify t 266 9 12 = true)).cut h⟩

theorem x_spectrum {p m : ℕ} (hp : 0 < p) (hs : p ≤ m) :
    (∃ i, Agree X i p m) ↔ XBound p m := by
  constructor
  · rintro ⟨i,h⟩
    exact x_bound h hp hs
  · unfold XBound
    rintro (⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩)
    · exact ⟨2,(witness (by decide +kernel : certify X 2 1 1 = true)).cut h⟩
    · exact ⟨12,(witness (by decide +kernel : certify X 12 2 7 = true)).cut h⟩
    · exact ⟨18,(witness (by decide +kernel : certify X 18 3 12 = true)).cut h⟩
    · exact ⟨12,(witness (by decide +kernel : certify X 12 4 5 = true)).cut h⟩
    · exact ⟨34,(witness (by decide +kernel : certify X 34 5 5 = true)).cut h⟩
    · exact ⟨18,(witness (by decide +kernel : certify X 18 6 9 = true)).cut h⟩
    · exact ⟨32,(witness (by decide +kernel : certify X 32 7 7 = true)).cut h⟩
    · exact ⟨27,(witness (by decide +kernel : certify X 27 9 15 = true)).cut h⟩
    · exact ⟨183,(witness (by decide +kernel : certify X 183 12 15 = true)).cut h⟩
    · exact ⟨147,(witness (by decide +kernel : certify X 147 15 18 = true)).cut h⟩
    · exact ⟨531,(witness (by decide +kernel : certify X 531 18 24 = true)).cut h⟩
    · exact ⟨99,(witness (by decide +kernel : certify X 99 21 21 = true)).cut h⟩
    · exact ⟨798,(witness (by decide +kernel : certify X 798 27 36 = true)).cut h⟩

end SQ
