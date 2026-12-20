import Graph

namespace Avoid

variable {V E : Type} {G : Graph V E} {m : ℕ} {v : V} {f g : ℕ → V}

def skip (b i : ℕ) := if i < b then i else i+1

theorem skip_pre {m b i : ℕ} (hb : b < m) (hi : i < m) (h : i ≠ b) :
    ∃ k : Fin (m-1), skip b k.val = i := by
  by_cases lt : i < b
  · exact ⟨⟨i,by omega⟩,by simp [skip,lt]⟩
  · refine ⟨⟨i-1,by omega⟩,?_⟩
    change skip b (i-1) = i
    unfold skip
    split <;> omega

theorem only_one [Fintype V] (hf : Circuit G m v f) (bd : m ≤ Fintype.card V + 1)
    {a b : ℕ} (ha : a < b) (hb : b < m) (he : f a = f b) {i j : ℕ}
    (hi : i < m) (hj : j < m) (hib : i ≠ b) (hjb : j ≠ b) (eq : f i = f j) : i = j := by
  let p : Fin (m-1) → V := fun t => f (skip b t.val)
  have sur : Function.Surjective p := by
    intro x
    obtain ⟨r,hr,rfl⟩ := hf.visits x
    by_cases h : r = b
    · subst r
      obtain ⟨t,ht⟩ := skip_pre hb (i := a) (by omega) (by omega)
      exact ⟨t,by unfold p; rw [ht,he]⟩
    obtain ⟨t,ht⟩ := skip_pre hb hr h
    exact ⟨t,by unfold p; rw [ht]⟩
  have lo := Fintype.card_le_of_surjective p sur
  rw [Fintype.card_fin] at lo
  have inj := ((Fintype.bijective_iff_surjective_and_card p).mpr
    ⟨sur,by rw [Fintype.card_fin]; omega⟩).1
  obtain ⟨u,hu⟩ := skip_pre hb hi hib
  obtain ⟨w,hw⟩ := skip_pre hb hj hjb
  have e : u = w := inj (by unfold p; rw [hu,hw,eq])
  rw [← hu, ← hw, e]

structure Loop (m : ℕ) (f : ℕ → V) (a b : ℕ) : Prop where
  size : a+2 ≤ b
  last : b ≤ m
  closes : f a = f b
  alone : ∀ i, a < i → i < b → ∀ j, j ≤ m → f i = f j → i = j

theorem get_loop [Fintype V] (hf : Circuit G m v f) (bd : m ≤ Fintype.card V + 1) :
    ∃ a b, Loop m f a b := by
  obtain ⟨k,hk,_⟩ := hf.visits v
  have close := hf.first.trans hf.last.symm
  have unique : ∀ i, 0 < i → i < m → (∀ j, j < m → f i = f j → i = j) →
      ∀ j, j ≤ m → f i = f j → i = j := by
    intro i hi _ h j hj eq
    rcases hj.eq_or_lt with rfl|lt
    · have := h 0 (by omega) (eq.trans close.symm)
      omega
    · exact h j lt eq
  by_cases dup : ∃ a b, a < b ∧ b < m ∧ f a = f b
  · obtain ⟨a,b,ha,hb,he⟩ := dup
    have diff : b ≠ a+1 := by
      rintro rfl
      exact separate (hf.step a (by omega)) he
    refine ⟨a,b,⟨by omega,hb.le,he,?_⟩⟩
    intro i hi hi'
    refine unique i (by omega) (by omega) ?_
    intro j hj eq
    by_cases e : j = b
    · subst j
      have := only_one (i := i) (j := a) hf bd ha hb he (by omega) (by omega)
        (by omega) (by omega) (eq.trans he.symm)
      omega
    · exact only_one hf bd ha hb he (by omega) hj (by omega) e eq
  · have diff : m ≠ 1 := by
      rintro rfl
      exact separate (hf.step 0 (by decide)) close
    refine ⟨0,m,⟨by omega,le_rfl,close,?_⟩⟩
    intro i hi hi'
    refine unique i hi hi' ?_
    intro j hj eq
    rcases lt_trichotomy i j with lt|e|gt
    · exact False.elim (dup ⟨i,j,lt,hj,eq⟩)
    · exact e
    · exact False.elim (dup ⟨j,i,gt,hi',eq.symm⟩)

variable {a b : ℕ}

theorem two_choices (hf : Circuit G m v f) (w : Loop m f a b) {i : ℕ}
    (hi : a < i) (hu : i < b) {y : V} (hy : G.Adj (f i) y) :
    y = f (i-1) ∨ y = f (i+1) := by
  obtain ⟨j,hj,⟨e,rfl⟩|⟨rfl,e⟩⟩ := hf.exits hy
  · have := w.alone i hi hu j hj.le e.symm
    subst j
    exact Or.inr rfl
  · have := w.alone i hi hu (j+1) hj e.symm
    left
    rw [show i-1 = j by omega]

theorem progress {x : V} (hg : Circuit G m x g) (p : ℕ → V) {d : ℕ}
    (hd : d < m) (h0 : g 0 = p 0) (h1 : g 1 = p 1)
    (choices : ∀ i, 0 < i → i < d → ∀ y, G.Adj (p i) y → y = p (i-1) ∨ y = p (i+1)) :
    g d = p d := by
  suffices ∀ i ≤ d, g i = p i from this _ le_rfl
  intro i
  induction i using Nat.twoStepInduction with
  | zero => exact fun _ => h0
  | one => exact fun _ => h1
  | more i hi hj =>
    intro le
    have prev := hi (by omega)
    have cur := hj (by omega)
    have ng := hg.step (i+1) (by omega)
    rw [cur] at ng
    rcases choices (i+1) (by omega) (by omega) _ ng with no|ok
    · exact False.elim (hg.no_return (i := i) (by omega) (prev.trans no.symm))
    · exact ok

end Avoid
