import Columns

namespace Amplify

open Finset
noncomputable section

def Frankl : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (F : Finset (Finset V)),
    2 ≤ F.card → UC F → ∃ v, F.card ≤ 2 * (F.filter fun x => v ∈ x).card

def Below (q k : ℕ) : Prop :=
  ∀ (α B : Type) [Fintype α] [Fintype B] [DecidableEq α] [DecidableEq B]
    (A : Finset (Finset α)) (g : α → B),
    Fintype.card B ≤ k → UC A → Rare A g → A.card ^ q < 2 ^ (k*k)

def Subquadratic : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → Below q k

theorem rare_strict {α B : Type} [DecidableEq α] [DecidableEq B]
    {A : Finset (Finset α)} {g : α → B} (h : Rare A g) : Strict A := by
  intro a
  have hsub : (A.filter fun x => a ∈ x) ⊆ (A.filter fun x => g a ∈ x.image g) := by
    intro x hx
    obtain ⟨hx,ha⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,mem_image_of_mem g ha⟩
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (card_le_card hsub)) (h (g a))

theorem frankl_below (hf : Frankl) (q k : ℕ) (hk : 1 ≤ k) : Below q k := by
  intro α B _ _ _ _ A g _ hc hr
  have h : A.card ≤ 1 := by
    by_contra! hn
    obtain ⟨a,ha⟩ := hf α A hn hc
    exact Nat.not_lt_of_le ha (rare_strict hr a)
  have h1 : A.card ^ q ≤ 1 := by simpa using Nat.pow_le_pow_left h q
  exact lt_of_le_of_lt h1 (one_lt_pow₀ (by decide) (Nat.mul_pos hk hk).ne')

theorem counterexample_scales (h : ¬Frankl) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → Large (C*n) (2 ^ (n*n)) := by
  unfold Frankl at h
  push Not at h
  obtain ⟨V, fv, dv, F, hf, hc, hz⟩ := h
  exact ⟨cost F.card (Fintype.card V),cost_pos _ _,amplify F hf hc hz⟩

/-- Any counterexample forces quadratic growth for every large enough budget. -/
theorem quadratic_growth (h : ¬Frankl) :
    ∃ q K : ℕ, 1 ≤ q ∧ 1 ≤ K ∧ ∀ k : ℕ, K ≤ k → ¬ Below q k := by
  obtain ⟨C,hc,hg⟩ := counterexample_scales h
  refine ⟨(2*C)*(2*C),C,Nat.mul_pos (by omega) (by omega),hc,?_⟩
  intro k hk hb
  let n := k / C
  have hn : 1 ≤ n := (Nat.le_div_iff_mul_le hc).mpr (by simpa)
  have hnk : C * n ≤ k := Nat.mul_div_le k C
  have hu : k ≤ n * (2*C) := by
    have ht := Nat.div_add_mod k C
    have ha := Nat.mod_lt k hc
    change C*n + _ = _ at ht
    have hmul := Nat.mul_le_mul_left C hn
    nlinarith
  obtain ⟨α,B,fa,fb,da,db,A,g,bd,u,p,sz⟩ := hg n hn
  have hx := hb α B A g (bd.trans hnk) u p
  apply (Nat.not_le_of_lt hx)
  apply le_trans _ (Nat.pow_le_pow_left sz _)
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  exact (Nat.mul_le_mul hu hu).trans_eq (by ring)

theorem frankl_iff_sparse_scales :
    Frankl ↔ ∀ q : ℕ, 1 ≤ q → ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ Below q k := by
  constructor
  · intro hf q _ K
    exact ⟨K+1, by omega, frankl_below hf q _ (by omega)⟩
  · intro h
    by_contra hn
    obtain ⟨q,K,hq,_,hb⟩ := quadratic_growth hn
    obtain ⟨k,hk,hx⟩ := h q hq K
    exact hb k hk hx

theorem frankl_iff_subquadratic : Frankl ↔ Subquadratic := by
  constructor
  · intro hf q _
    exact ⟨1,frankl_below hf q⟩
  · intro h
    apply frankl_iff_sparse_scales.mpr
    intro q hq K
    obtain ⟨n, hn⟩ := h q hq
    exact ⟨max K n, le_max_left _ _, hn _ (le_max_right _ _)⟩

theorem frankl_iff_one_scale :
    Frankl ↔ ∀ C : ℕ, 0 < C → ∃ n : ℕ, 1 ≤ n ∧ ¬ Large (C*n) (2 ^ (n*n)) := by
  constructor
  · intro h C _
    refine ⟨1,le_rfl,?_⟩
    rintro ⟨α,B,fa,fb,da,db,A,g,_,u,p,sz⟩
    obtain ⟨a,ha⟩ := h α A sz u
    exact Nat.not_lt_of_le ha (rare_strict p a)
  · intro h
    by_contra hn
    obtain ⟨C,hc,hg⟩ := counterexample_scales hn
    obtain ⟨n,hp,hb⟩ := h C hc
    exact hb (hg n hp)

theorem frankl_iff_column_test :
    Frankl ↔ ∀ C : ℕ, 0 < C → ∃ n : ℕ, 1 ≤ n ∧ ¬ Many (C*n) (2 ^ (n*n)) := by
  simp only [← large_iff_many, frankl_iff_one_scale]

/-- Equality at one half does not pass the strict hypothesis.
Two points with identical columns count only once. -/
theorem strict_sanity :
    let F : Finset (Finset (Fin 2)) := {∅, univ}
    F.card = 2 ∧ UC F ∧ (leaders F).card = 1 ∧ ¬Strict F ∧ ¬Rare F id := by
  dsimp only [UC,Strict,Rare]
  decide

/-- A degenerate, nonempty strict family exists if the size cutoff is dropped. -/
theorem singleton_sanity :
    let F : Finset (Finset (Fin 1)) := {∅}
    F.card = 1 ∧ UC F ∧ Strict F ∧ Rare F id := by
  dsimp only [UC,Strict,Rare]
  decide

end
end Amplify
