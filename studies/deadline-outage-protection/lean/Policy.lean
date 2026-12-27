import Dispatch

/-! Agreement through a date uses only availability and priority comparisons so far. -/
namespace Outage

open Finset

variable {J : Type} [Fintype J] {W : J → Finset ℕ} {H E : Finset ℕ} {b : ℕ}

variable {P Q f g : J → ℕ} {Y : J → Finset ℕ} {F : Finset ℕ} {n : ℕ}

def SamePast (E F : Finset ℕ) (n : ℕ) : Prop := ∀ t < n, t ∈ E ↔ t ∈ F

def SameInput (W Y : J → Finset ℕ) (P Q : J → ℕ) (E F : Finset ℕ) (n : ℕ) : Prop :=
  SamePast E F n ∧ (∀ j, SamePast (W j) (Y j) n) ∧
  ∀ i j t, t < n → t ∈ W i → t ∈ W j → (P i < P j ↔ Q i < Q j)

omit [Fintype J] in
theorem same_flip (h : SameInput W Y P Q E F n) : SameInput Y W Q P F E n :=
  ⟨fun _ e => (h.1 _ e).symm, fun j _ e => (h.2.1 j _ e).symm,
    fun i j t e a c => (h.2.2 i j t e ((h.2.1 i t e).mpr a) ((h.2.1 j t e).mpr c)).symm⟩

omit [Fintype J] in
theorem next_action (h : SameInput W Y P Q E F n) (s : Greedy W E P f) (z : Greedy Y F Q g)
    {t : ℕ} (ht : t < n) (prev : ∀ j, ∀ a < t, f j = a ↔ g j = a)
    (j : J) (eq : f j = t) : g j = t := by
  subst t
  have le : f j ≤ g j := le_of_not_gt fun v => v.ne (by rw [(prev j _ v).mpr rfl])
  by_contra ne
  have lt := lt_of_le_of_ne le (Ne.symm ne)
  have a := (s.1.2 j).1
  have c := (s.1.2 j).2
  obtain ⟨i,e,pi⟩ := z.2 j _ ((h.2.1 j _ ht).mp a) (fun d => c ((h.1 _ ht).mpr d)) lt
  have ai := (h.2.1 i _ ht).mpr (e ▸ (z.1.2 i).1)
  have lij : P j < P i := (h.2.2 j i _ ht a ai).mpr pi
  have ilt : f j < f i := by
    rcases lt_trichotomy (f j) (f i) with l|l|l
    · exact l
    · exact (lij.ne (congrArg P (s.1.1 l))).elim
    exact (l.ne (((prev i _ l).mp rfl).symm.trans e)).elim
  obtain ⟨k,ke,pk⟩ := s.2 i _ ai c ilt
  exact pk.not_ge (by rw [s.1.1 ke]; exact lij.le)

omit [Fintype J] in
theorem causal (h : SameInput W Y P Q E F n) (s : Greedy W E P f) (z : Greedy Y F Q g) :
    ∀ t < n, ∀ j, f j = t ↔ g j = t := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro lt j
    have prev := fun j a (e : a < t) => ih a e (e.trans lt) j
    exact ⟨next_action h s z lt prev j,
      next_action (same_flip h) z s lt (fun i a e => (prev i a e).symm) j⟩

def Admissible (H : Finset ℕ) (b : ℕ) (E : Finset ℕ) := Disjoint E H ∧ E.card ≤ b

def Policy (W : J → Finset ℕ) (H : Finset ℕ) (b : ℕ) (P : J → ℕ)
    (act : Finset ℕ → J → ℕ) : Prop :=
  (∀ E, Admissible H b E → Greedy W E P (act E)) ∧
  ∀ E F, Admissible H b E → Admissible H b F → ∀ n, SamePast E F n →
    ∀ t < n, ∀ j, act E j = t ↔ act F j = t

theorem online (hw : Windows W) (hp : Priority W P) :
    Robust W H b ↔ ∃ act, Policy W H b P act := by
  classical
  constructor
  · intro h
    have hh : ∀ E, ∃ f, Admissible H b E → Greedy W E P f := by
      intro E
      by_cases a : Admissible H b E
      · obtain ⟨f,hf⟩ := (edf hw hp).mp (h E a.1 a.2)
        exact ⟨f,fun _ => hf⟩
      exact ⟨fun _ => 0, fun e => (a e).elim⟩
    choose act ha using hh
    refine ⟨act,ha,?_⟩
    intro E F e f n s
    exact causal ⟨s,fun _ _ _ => Iff.rfl,fun _ _ _ _ _ _ => Iff.rfl⟩ (ha E e) (ha F f)
  rintro ⟨act,h,_⟩ E d c
  exact ⟨_,(h E ⟨d,c⟩).1⟩

end Outage
