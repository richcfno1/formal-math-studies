import Model

/-! Restrict to any two colors. On an F₅ the three weights are either
all one or include a zero. -/
namespace ColoredF5
open Finset

abbrev Weight (V : Type) := Finset V → ℕ

def legal (a b c : ℕ) := a = 0 ∨ b = 0 ∨ c = 0 ∨ a = 1 ∧ b = 1 ∧ c = 1
variable {V C : Type} [DecidableEq V] [DecidableEq C]

structure Good (w : Weight V) : Prop where
  bound : ∀ e, w e ≤ 2
  rule : ∀ a b c d x : V, distinct a b c d x →
    legal (w {a,b,c}) (w {a,b,d}) (w {c,d,x})

def bit (H : Family V C) (i : C) (e : Finset V) : ℕ := if e ∈ H i then 1 else 0
def pair (H : Family V C) (i j : C) : Weight V := fun e => bit H i e + bit H j e
def mass (w : Weight V) (S : Finset V) := ∑ e ∈ triples S, w e
def Repeat (w : Weight V) (S : Finset V) := ∃ e ∈ triples S, w e = 2
def doubled (w : Weight V) (S : Finset V) :=
  ∃ v ∈ S, ∀ e ∈ triples S, w e = if v ∈ e then 2 else 0
def plain (w : Weight V) (S : Finset V) := ∀ e ∈ triples S, w e = 1

variable {S : Finset V} {I : Finset C} {H : Family V C} {i j : C} {w : Weight V}

omit [DecidableEq C] in
theorem pair_bound (H : Family V C) (i j : C) (e) : pair H i j e ≤ 2 := by
  simp only [pair,bit]
  split_ifs <;> decide

theorem Valid.good (h : Valid S I H) (a : i ∈ I) (b : j ∈ I) (d : i ≠ j) :
    Good (pair H i j) := by
  refine ⟨pair_bound _ _ _,?_⟩
  intro u v x y z q
  have g := h.2 u v x y z q
  have c₁ := g i a i a j b
  have c₂ := g i a j b i a
  have c₃ := g j b i a i a
  have c₄ := g j b j b i a
  have c₅ := g j b i a j b
  have c₆ := g i a j b j b
  simp [d,d.symm,card_insert_of_notMem] at c₁ c₂ c₃ c₄ c₅ c₆
  simp only [pair,bit,legal]
  split_ifs <;> first | decide | grind

omit [DecidableEq C] in
theorem bit_mass (h : H i ⊆ triples S) : mass (bit H i) S = #(H i) := by
  simp [mass,bit,inter_eq_right.mpr h]

theorem Valid.pair_mass (h : Valid S I H) (a : i ∈ I) (b : j ∈ I) :
    mass (pair H i j) S = #(H i) + #(H j) := by
  simp only [pair,mass,sum_add_distrib]
  exact congrArg₂ (·+·) (bit_mass (h.1 _ a)) (bit_mass (h.1 _ b))

theorem Good.light (h : Good w) (r : ¬ Repeat w S) :
    mass w S ≤ S.card.choose 3 ∧ (mass w S = S.card.choose 3 → plain w S) := by
  have x : ∀ e ∈ triples S, w e ≤ 1 := by
    intro e he
    have := h.bound e
    have : w e ≠ 2 := fun t => r ⟨e,he,t⟩
    omega
  have y : ∑ _e ∈ triples S, (1:ℕ) = S.card.choose 3 := by simp [triples]
  rw [← y,mass]
  exact ⟨sum_le_sum x,(sum_eq_sum_iff_of_le x).mp⟩

theorem erase_triples (S : Finset V) (v : V) :
    triples (S.erase v) = (triples S).filter (v ∉ ·) := by
  ext e
  simp only [triples,mem_powersetCard,mem_filter,subset_erase]
  tauto

theorem Good.doubled_of_erase (h : Good w) {v : V} (hv : v ∈ S)
    (eq : mass w S = (S.card-1).choose 2 * 2) (z : mass w (S.erase v) = 0) :
    doubled w S := by
  rw [mass,erase_triples] at z
  have a := sum_filter_add_sum_filter_not (triples S) (v ∈ ·) w
  rw [z,add_zero] at a
  have b : ∑ e ∈ star S v, w e = ∑ _e ∈ star S v, (2:ℕ) := by
    rw [sum_const,card_star hv,nsmul_eq_mul,Nat.cast_id,← eq]
    exact a
  refine ⟨v,hv,?_⟩
  intro e he
  split
  · rename_i hv'
    exact (sum_eq_sum_iff_of_le (fun e _ => h.bound e)).mp b e (mem_filter.mpr ⟨he,hv'⟩)
  · rename_i hv'
    exact (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp z e
      (mem_filter.mpr ⟨he,hv'⟩)

end ColoredF5
