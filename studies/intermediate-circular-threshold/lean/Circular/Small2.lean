import Std

/-!
# The binary weak circular threshold

Iterate the Thue–Morse substitution on the periodic word 01. At odd
distances a long match forces three equal consecutive source letters.
At even distances retaining just every second comparison gives a source
match. The four-letter lower bound is checked separately.
-/

namespace Small
namespace Binary

/-- Two windows of length p+1 cannot agree at distance p below the period. -/
def Safe (m : Nat) (w : Nat → Fin 2) : Prop :=
  ∀ i p, 0 < p → p < m → (∀ j, j ≤ p → w (i+j) = w (i+p+j)) → False

def flip (a : Fin 2) : Fin 2 := if a = 0 then 1 else 0

theorem flip_inj : ∀ a b, flip a = flip b → a = b := by decide
theorem flip_ne : ∀ a, flip a ≠ a := by decide

def expand (w : Nat → Fin 2) (i : Nat) : Fin 2 :=
  if i % 2 = 0 then w (i / 2) else flip (w (i / 2))

theorem periodic {w : Nat → Fin 2} {m : Nat} (h : ∀ i, w (i+m) = w i) :
    ∀ i, expand w (i+2*m) = expand w i := by
  intro i
  unfold expand
  rw [show (i+2*m) % 2 = i % 2 by omega,
    show (i+2*m) / 2 = i / 2 + m by omega, h]

theorem even_pair (w : Nat → Fin 2) (i : Nat) (hi : i % 2 = 0) :
    expand w (i+1) = flip (expand w i) := by
  unfold expand
  rw [ite_eq_right (show (i+1) % 2 ≠ 0 by omega), ite_eq_left hi,
    show (i+1)/2 = i/2 by omega]

theorem odd_pair (w : Nat → Fin 2) (i : Nat) (hi : i % 2 = 1)
    (he : expand w (i+1) = flip (expand w i)) : w (i/2) = w (i/2+1) := by
  have invol : ∀ a, flip (flip a) = a := by decide
  unfold expand at he
  rw [ite_eq_left (show (i+1) % 2 = 0 by omega), ite_eq_right (show i % 2 ≠ 0 by omega),
    invol, show (i+1)/2 = i/2+1 by omega] at he
  exact he.symm

/-- A four-letter match at opposite parities is impossible. -/
theorem opposite {m : Nat} {w : Nat → Fin 2} (hm : 2 ≤ m) (hs : Safe m w)
    (a b : Nat) (ha : a % 2 = 1) (hb : b % 2 = 0)
    (he : ∀ j, j ≤ 3 → expand w (a+j) = expand w (b+j)) : False := by
  have pair (k : Nat) (hk : k = 0 ∨ k = 2) : w ((a+k)/2) = w ((a+k)/2+1) := by
    apply odd_pair w (a+k) (by omega)
    rw [Nat.add_assoc, he (k+1) (by omega), he k (by omega), ← Nat.add_assoc]
    exact even_pair w (b+k) (by omega)
  have first := pair 0 (.inl rfl)
  have second := pair 2 (.inr rfl)
  rw [show (a+2)/2 = a/2+1 by omega] at second
  apply hs (a/2) 1 (by decide) (by omega)
  intro j hj
  have : j = 0 ∨ j = 1 := by omega
  rcases this with rfl | rfl
  · exact first
  · exact second

theorem preserve {m : Nat} {w : Nat → Fin 2} (hm : 2 ≤ m) (hs : Safe m w) :
    Safe (2*m) (expand w) := by
  intro i p hp hlt he
  by_cases h : p % 2 = 0
  · apply hs (i/2) (p/2) (by omega) (by omega)
    intro j hj
    have e := he (2*j) (by omega)
    unfold expand at e
    rw [show (i+2*j) % 2 = i % 2 by omega,
      show (i+p+2*j) % 2 = i % 2 by omega,
      show (i+2*j)/2 = i/2+j by omega,
      show (i+p+2*j)/2 = i/2+p/2+j by omega] at e
    split at e
    · exact e
    · exact flip_inj _ _ e
  by_cases one : p = 1
  · subst p
    have e₀ := he 0 (by decide)
    have e₁ := he 1 (by decide)
    by_cases hi : i % 2 = 0
    · exact flip_ne _ ((even_pair w i hi).symm.trans e₀.symm)
    · exact flip_ne _ ((even_pair w (i+1) (by omega)).symm.trans e₁.symm)
  by_cases hi : i % 2 = 1
  · exact opposite hm hs i (i+p) hi (by omega) (fun j hj => he j (by omega))
  · exact opposite hm hs (i+p) i (by omega) (by omega) (fun j hj => (he j (by omega)).symm)

theorem build (k : Nat) :
    ∃ m, 2 ≤ m ∧ k ≤ m ∧ ∃ w : Nat → Fin 2, (∀ i, w (i+m) = w i) ∧ Safe m w := by
  induction k with
  | zero =>
    refine ⟨2, by decide, by decide, fun i => ⟨i%2, by omega⟩, ?_, ?_⟩
    · intro i
      apply Fin.ext
      change (i+2)%2 = i%2
      omega
    · intro i p hp hlt he
      have e := congrArg Fin.val (he 0 (by omega))
      change i%2 = (i+p)%2 at e
      omega
  | succ k ih =>
    obtain ⟨m,hm,hk,w,per,hs⟩ := ih
    exact ⟨2*m, by omega, by omega, expand w, periodic per, preserve hm hs⟩

end Binary

theorem upper2 (N : Nat) :
    ∃ m, N ≤ m ∧ ∃ w : Nat → Fin 2, (∀ i, w (i+m) = w i) ∧
      ∀ i r p : Nat, r ≤ m → 0 < p → p ≤ r →
        (∀ j, j+p < r → w (i+j) = w (i+p+j)) → 1*r ≤ 2*p := by
  obtain ⟨m,_,hm,w,per,hs⟩ := Binary.build N
  refine ⟨m,hm,w,per,?_⟩
  intro i r p hr hp _ he
  apply Nat.le_of_not_lt
  intro bad
  exact hs i p hp (by omega) (fun j hj => he j (by omega))

theorem lower2 (w : Nat → Fin 2) :
    ∃ i r p : Nat, i+r ≤ 4 ∧ 0 < p ∧ p ≤ r ∧
      (∀ j, j+p < r → w (i+j) = w (i+p+j)) ∧ 2*p ≤ 1*r := by
  by_cases h : ∃ i, i ≤ 2 ∧ w i = w (i+1)
  · obtain ⟨i,hi,e⟩ := h
    refine ⟨i,2,1,by omega,by decide,by decide,?_,by decide⟩
    intro j hj
    rw [show j = 0 by omega]
    exact e
  refine ⟨0,4,2,by decide,by decide,by decide,?_,by decide⟩
  intro j hj
  have alt : ∀ a b c : Fin 2, a ≠ b → b ≠ c → a = c := by decide
  have diff (i : Nat) (hi : i ≤ 2) : w i ≠ w (i+1) := fun e => h ⟨i,hi,e⟩
  rw [show 0+j = j by omega, show 0+2+j = j+1+1 by omega]
  exact alt _ _ _ (diff j (by omega)) (diff (j+1) (by omega))

end Small
