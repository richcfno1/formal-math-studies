import RankBudget
import Mathlib.Tactic.FinCases

namespace IdealWidth

abbrev Four := Vec (Fin 4)

def sample : Set ℕ := {n | ∃ a b c d : ℕ, n = 5*a+11*b+17*c+18*d}

def law (x : Four) :=
  x 0 ≤ 2 ∧ x 1 ≤ 3 ∧ x 2 ≤ 3 ∧ x 3 ≤ 5 ∧
  x 1 ≤ x 0+2 ∧ x 3 ≤ x 0+3 ∧ x 2 ≤ x 1+2 ∧ x 3 ≤ x 1+3 ∧ x 3 ≤ x 2+2

def residue (x : Four) (n : ℕ) :=
  n%5 = 0 ∨ (n%5=1 ∧ 5*x 0+1 ≤ n) ∨ (n%5=2 ∧ 5*x 1+2 ≤ n) ∨
  (n%5=3 ∧ 5*x 2+3 ≤ n) ∨ (n%5=4 ∧ 5*x 3+4 ≤ n)

theorem sample_mem (x : Four) (n : ℕ) : n ∈ expand x ↔ residue x n := by
  rcases decompose 4 n with h | ⟨i,q,rfl⟩
  · exact iff_of_true (Or.inl h) (Or.inl (Nat.mod_eq_zero_of_dvd h))
  · rw [expand_code,residue]
    fin_cases i <;> simp only [code,Fin.reduceFinMk,Nat.reduceAdd] <;> omega

theorem test_generators (I : Set ℕ) (h₀ : 0 ∈ I) :
    Normal sample I ↔ ∀ n ∈ I, n+5 ∈ I ∧ n+11 ∈ I ∧ n+17 ∈ I ∧ n+18 ∈ I := by
  constructor
  · intro h n hn
    exact ⟨h.2 n hn _ ⟨1,0,0,0,rfl⟩,h.2 n hn _ ⟨0,1,0,0,rfl⟩,
      h.2 n hn _ ⟨0,0,1,0,rfl⟩,h.2 n hn _ ⟨0,0,0,1,rfl⟩⟩
  · intro h
    refine ⟨h₀,?_⟩
    rintro n hn _ ⟨a,b,c,d,rfl⟩
    induction d with
    | succ d ih =>
      rw [show n+(5*a+11*b+17*c+18*(d+1)) = n+(5*a+11*b+17*c+18*d)+18 by omega]
      exact (h _ ih).2.2.2
    | zero =>
      simp only [mul_zero,add_zero]
      induction c with
      | succ c ih =>
        rw [show n+(5*a+11*b+17*(c+1)) = n+(5*a+11*b+17*c)+17 by omega]
        exact (h _ ih).2.2.1
      | zero =>
        simp only [mul_zero,add_zero]
        induction b with
        | succ b ih =>
          rw [show n+(5*a+11*(b+1)) = n+(5*a+11*b)+11 by omega]
          exact (h _ ih).2.1
        | zero =>
          simp only [mul_zero,add_zero]
          induction a with
          | zero => simpa
          | succ a ih =>
            rw [show n+5*(a+1)=n+5*a+5 by omega]
            exact (h _ ih).1

theorem sample_iff (x : Four) : Normal sample (expand x) ↔ law x := by
  constructor
  · intro hi
    have h := (test_generators _ hi.1).mp hi
    have ha (i : Fin 4) := (expand_code x i (x i)).mpr le_rfl
    have h₁ := (h _ hi.1).2
    have h₂ := (h _ (ha 0)).2
    have h₃ := (h _ (ha 1)).2
    have h₄ := (h _ (ha 2)).2.1
    have h₅ := contains hi (show 29 ∈ sample from ⟨0,1,0,1,rfl⟩)
    simp only [sample_mem,residue,code,Fin.val_zero,Fin.val_one,
      Nat.reduceAdd,Nat.reduceMod] at h₁ h₂ h₃ h₄ h₅
    unfold law
    omega
  · intro h
    apply (test_generators _ (expand_closed x).1).mpr
    intro n hn
    refine ⟨(expand_closed x).2.1 n hn,?_⟩
    simp only [sample_mem,residue] at hn ⊢
    unfold law at h
    rcases hn with h'|h'|h'|h'|h' <;> omega

def heights (i : Fin 4) : ℕ := if i = 0 then 2 else if i = 3 then 5 else 3

theorem sample_eq : sample = expand heights := by
  refine Set.Subset.antisymm (contains ((sample_iff heights).mpr (by unfold law heights; decide))) ?_
  rintro n (hm|⟨i,a,ha,rfl⟩)
  · obtain ⟨b,rfl⟩ := hm
    exact ⟨b,0,0,0,rfl⟩
  · fin_cases i
    · change 2 ≤ a at ha
      exact ⟨a-2,1,0,0,by simp [code]; omega⟩
    · change 3 ≤ a at ha
      exact ⟨a-3,0,1,0,by simp [code]; omega⟩
    · change 3 ≤ a at ha
      exact ⟨a-3,0,0,1,by simp [code]; omega⟩
    · change 5 ≤ a at ha
      exact ⟨a-5,1,0,1,by simp [code]; omega⟩

theorem sample_numerical : Numerical 4 sample := by
  have he : Normal sample sample := by
    have hx := (sample_iff heights).mpr (by unfold law heights; decide)
    rwa [← sample_eq] at hx
  refine ⟨he.1,⟨1,0,0,0,rfl⟩,he.2,?_,?_⟩
  · rintro n ⟨a,b,c,d,rfl⟩ h
    have : a+b+c+d ≥ 1 := by omega
    omega
  · rw [sample_eq]
    exact (expand_closed _).2.2

theorem sample_genus : genus sample = 13 := by
  rw [sample_eq,genus_sum (expand_closed _),expand_exact]
  simp [wt,Fin.sum_univ_succ,heights]

end IdealWidth
