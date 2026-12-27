import Minimum

open Polynomial
noncomputable section
namespace Herald
open scoped Classical
variable {ι : Type*}

abbrev Reading := ℝ → ℕ → ℝ
def display (p : Signal) : Reading := fun a k => (taylor a p).coeff k

def fits (s : Station) (p : Signal) (y : Reading) :=
  (∀ a : ℝ, ∀ k < s.count a, display p a k = y a k) ∨
  (∀ a : ℝ, ∀ k < s.count a, display p a k = -y a k)

theorem shares {s : Station} {p q : Signal} {y : Reading}
    (hp : fits s p y) (hq : fits s q y) : reads s p q := by
  rw [interpretation]
  rcases hp with hp|hp <;> rcases hq with hq|hq
  · exact .inl fun a k hk => (hp a k hk).trans (hq a k hk).symm
  · right
    intro a k hk
    change display p a k = -display q a k
    rw [hp a k hk,hq a k hk,neg_neg]
  · right
    intro a k hk
    change display p a k = -display q a k
    rw [hp a k hk,hq a k hk]
  exact .inl fun a k hk => (hp a k hk).trans (hq a k hk).symm

theorem exact_report {s : Station} {p q : Signal} :
    fits s p (display q) ↔ reads s p q := (interpretation ..).symm

theorem self_report (s : Station) (p : Signal) : fits s p (display p) :=
  .inl fun _ _ _ => rfl

theorem split_loss (D : Finset ι) {r e : ℕ} (hc : D.card ≤ r+2*e) :
    ∃ U A B : Finset ι, U.card ≤ r ∧ A.card ≤ e ∧ B.card ≤ e ∧
      Disjoint A B ∧ D = U ∪ A ∪ B := by
  obtain ⟨U,hu,he⟩ := Finset.exists_subset_card_eq (min_le_right r D.card)
  obtain ⟨A,ha,hf⟩ := Finset.exists_subset_card_eq (min_le_right e (D \ U).card)
  have hi := Finset.card_sdiff_of_subset hu
  have hj := Finset.card_sdiff_of_subset ha
  refine ⟨U,A,(D \ U) \ A,by omega,by omega,by omega,?_,?_⟩
  · exact Finset.disjoint_left.mpr fun i h h' => (Finset.mem_sdiff.mp h').2 h
  rw [Finset.union_assoc,Finset.union_sdiff_of_subset ha,Finset.union_sdiff_of_subset hu]

end Herald
