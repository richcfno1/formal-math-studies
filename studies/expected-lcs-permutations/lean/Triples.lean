import Law
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.Tuple.Basic

namespace Permutations

variable {n m : ℕ}

/-- A sequence entirely preceding x in the two orders. -/
def Prefix (π τ : Perm n) (x : Fin n) (m : ℕ) : Prop :=
  ∃ f : Fin m → Fin n, StrictMono (π.symm ∘ f) ∧ StrictMono (τ.symm ∘ f) ∧
    ∀ i, π.symm (f i) < π.symm x ∧ τ.symm (f i) < τ.symm x

theorem into_common {π τ : Perm n} {f : Fin m → Fin n} (h : StrictMono (π.symm ∘ f))
    (k : StrictMono (τ.symm ∘ f)) : Common π τ m :=
  ⟨_,_,h,k,by simp⟩

open scoped Classical in
noncomputable def past (π τ : Perm n) (x : Fin n) :=
  (Finset.range (n+1)).filter (Prefix π τ x)

theorem mem_past {π τ : Perm n} {x : Fin n} : m ∈ past π τ x ↔ Prefix π τ x m := by
  classical
  rw [past, Finset.mem_filter, Finset.mem_range]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨_,hf,hg,_⟩ := h
  exact Nat.lt_succ_of_le (common_bounded (into_common hf hg))

noncomputable def height (π τ : Perm n) (x : Fin n) := (past π τ x).sup id

theorem prefix_exists (π τ : Perm n) (x : Fin n) : Prefix π τ x (height π τ x) := by
  have h : 0 ∈ past π τ x := mem_past.mpr
    ⟨Fin.elim0,fun {i} => Fin.elim0 i,fun {i} => Fin.elim0 i,fun i => Fin.elim0 i⟩
  obtain ⟨b,hb,e⟩ := Finset.exists_mem_eq_sup (past π τ x) ⟨0,h⟩ id
  rw [height,e]
  exact mem_past.mp hb

def appendSymbol (f : Fin m → Fin n) (x : Fin n) :=
  Fin.snoc (α := fun _ : Fin (m+1) => Fin n) f x

theorem append_strict {f : Fin m → Fin n} {x : Fin n} {p : Fin n → Fin n}
    (h : StrictMono (p ∘ f)) (le : ∀ i, p (f i) < p x) :
    StrictMono (p ∘ appendSymbol f x) := by
  intro i j hij
  cases i using Fin.lastCases with
  | last => exact False.elim ((Fin.le_last j).not_gt hij)
  | cast i =>
    cases j using Fin.lastCases with
    | last => simpa [appendSymbol] using le i
    | cast j =>
      simpa [appendSymbol] using h (Fin.castSucc_lt_castSucc_iff.mp hij)

theorem height_lt (π τ : Perm n) (x : Fin n) : height π τ x < lcs π τ := by
  obtain ⟨_,hf,hg,e⟩ := prefix_exists π τ x
  exact lcs_le.mp le_rfl _ (into_common (append_strict hf (fun i => (e i).1))
    (append_strict hg (fun i => (e i).2)))

theorem rises {π τ : Perm n} {x y : Fin n} (h : π.symm x < π.symm y)
    (k : τ.symm x < τ.symm y) : height π τ x < height π τ y := by
  obtain ⟨f,hf,hg,e⟩ := prefix_exists π τ x
  have ht : Prefix π τ y (height π τ x + 1) := by
    refine ⟨appendSymbol f x,append_strict hf (fun i => (e i).1),
      append_strict hg (fun i => (e i).2),?_⟩
    intro i
    cases i using Fin.lastCases with
    | last => simpa [appendSymbol] using And.intro h k
    | cast i => simpa [appendSymbol] using And.intro ((e i).1.trans h) ((e i).2.trans k)
  exact Finset.le_sup (f := id) (mem_past.mpr ht)

noncomputable def levels (π τ : Perm n) (x : Fin n) : Fin (lcs π τ) :=
  ⟨height π τ x,height_lt π τ x⟩

theorem disagree {π τ : Perm n} {x y : Fin n} (h : π.symm x < π.symm y)
    (e : levels π τ x = levels π τ y) : τ.symm y < τ.symm x := by
  rcases lt_trichotomy (τ.symm y) (τ.symm x) with a|a|a
  · exact a
  · exact False.elim (h.ne (congrArg π.symm (τ.symm.injective a).symm))
  · exact False.elim ((rises (π := π) (τ := τ) h a).ne (congrArg Fin.val e))

theorem triple (π τ σ : Perm n) : n ≤ lcs π τ * (lcs π σ * lcs τ σ) := by
  let code (x : Fin n) := (levels π τ x, levels π σ x, levels τ σ x)
  have one {x y : Fin n} (h : π.symm x < π.symm y) (e : code x = code y) : False := by
    have hg := disagree (π := π) (τ := τ) h (congrArg Prod.fst e)
    have hk := disagree (π := π) (τ := σ) h (congrArg (fun a => a.2.1) e)
    exact (rises (π := τ) (τ := σ) hg hk).ne (congrArg (fun a => a.2.2.val) e.symm)
  have inj : Function.Injective code := by
    intro x y e
    rcases lt_trichotomy (π.symm x) (π.symm y) with a|a|a
    · exact (one a e).elim
    · exact π.symm.injective a
    · exact (one a e.symm).elim
  simpa using Fintype.card_le_of_injective _ inj

end Permutations
