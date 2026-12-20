import Law
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace Permutations

/-- Two orders have a labelling injective along every common chain. -/
def Coded {A : Type} (r s : A → ℕ) (m : ℕ) : Prop :=
  ∃ c : A → Fin m, ∀ x y, r x ≤ r y → s x ≤ s y → c x = c y → x = y

/-- A finite ensemble with average code size at most m in every row. -/
def Rated (n m : ℕ) : Prop :=
  ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B),
    Nonempty B ∧ Fintype.card A = n ∧
    ∃ (r : B → A → ℕ) (c : B → B → ℕ),
      (∀ b, Function.Injective (r b)) ∧ (∀ b d, Coded (r b) (r d) (c b d)) ∧
      ∀ b, ∑ d, c b d ≤ m * Fintype.card B

theorem code_from {A X : Type} [Fintype X] {r s : A → ℕ} {m : ℕ}
    (label : A → X) (card : Fintype.card X ≤ m)
    (sep : ∀ x y, r x ≤ r y → s x ≤ s y → label x = label y → x = y) :
    Coded r s m := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card X ≤ Fintype.card (Fin m) by simpa using card)
  exact ⟨e ∘ label, fun x y h h' eq => sep x y h h' (e.injective eq)⟩

theorem lex_first {x y s t M : ℕ} (ht : t < M) (h : M*x+s ≤ M*y+t) : x ≤ y := by
  by_contra! he
  have a := Nat.mul_le_mul_left M (Nat.succ_le_of_lt he)
  rw [Nat.mul_succ] at a
  omega

theorem lex_second {x y s t M : ℕ} (h : M*x+s ≤ M*y+t) (e : x = y) : s ≤ t := by
  subst y
  exact Nat.le_of_add_le_add_left h

theorem row_product {B D : Type} [Fintype B] [Fintype D] {f : B → ℕ} {g : D → ℕ}
    {m l : ℕ} (hf : ∑ b, f b ≤ m * Fintype.card B)
    (hg : ∑ d, g d ≤ l * Fintype.card D) :
    ∑ x : B × D, f x.1 * g x.2 ≤ m*l * Fintype.card (B × D) := by
  rw [Fintype.sum_prod_type, Fintype.card_prod]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  refine (Nat.mul_le_mul hf hg).trans_eq ?_
  ring

theorem rated_mul {n m k l : ℕ} (h : Rated n m) (h' : Rated k l) :
    Rated (n*k) (m*l) := by
  obtain ⟨A,B,ia,ib,hb,ha,r,c,ri,rc,rw⟩ := h
  obtain ⟨U,V,iu,iv,hv,hu,s,d,si,sd,sw⟩ := h'
  let M := (Finset.univ.sup fun b => Finset.univ.sup (s b)) + 1
  have bd (v : V) (u : U) : s v u < M := by
    apply Nat.lt_succ_of_le
    exact (Finset.le_sup (f := s v) (Finset.mem_univ u)).trans
      (Finset.le_sup (f := fun b => Finset.univ.sup (s b)) (Finset.mem_univ v))
  let R (z : B × V) (x : A × U) := M * r z.1 x.1 + s z.2 x.2
  let C (z w : B × V) := c z.1 w.1 * d z.2 w.2
  refine ⟨A × U,B × V,inferInstance,inferInstance,inferInstance,?_,R,C,?_,?_,?_⟩
  · rw [Fintype.card_prod,ha,hu]
  · intro z x y eq
    have he := le_antisymm (lex_first (bd z.2 y.2) eq.le)
      (lex_first (bd z.2 x.2) eq.ge)
    exact Prod.ext (ri _ he)
      (si _ (le_antisymm (lex_second eq.le he) (lex_second eq.ge he.symm)))
  · intro z w
    obtain ⟨e,he⟩ := rc z.1 w.1
    obtain ⟨f,hf⟩ := sd z.2 w.2
    apply code_from (fun x => (e x.1, f x.2)) (by simp [C])
    intro x y hz hw eq
    have ex := he x.1 y.1 (lex_first (bd z.2 y.2) hz)
      (lex_first (bd w.2 y.2) hw) (congrArg Prod.fst eq)
    exact Prod.ext ex (hf _ _ (lex_second hz (congrArg (r z.1) ex))
      (lex_second hw (congrArg (r w.1) ex)) (congrArg Prod.snd eq))
  · exact fun z => row_product (rw z.1) (sw z.2)

theorem singleton_rated : Rated 1 1 := by
  refine ⟨Unit,Unit,inferInstance,inferInstance,inferInstance,by simp,
    fun _ _ => 0,fun _ _ => 1,?_,?_,?_⟩
  · exact fun _ _ _ _ => Subsingleton.elim _ _
  · exact fun _ _ => ⟨fun _ => 0,fun _ _ _ _ _ => Subsingleton.elim _ _⟩
  · simp

theorem rated_power {n m : ℕ} (h : Rated n m) (k : ℕ) : Rated (n^k) (m^k) := by
  induction k with
  | zero => exact singleton_rated
  | succ k ih => rw [pow_succ,pow_succ]; exact rated_mul ih h

end Permutations
