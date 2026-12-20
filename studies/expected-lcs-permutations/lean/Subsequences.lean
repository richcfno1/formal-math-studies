import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Range

namespace Permutations

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

variable {n : ℕ}

/-- Permutations are words, evaluated at positions starting with 0. -/
def Common (π τ : Perm n) (m : ℕ) : Prop :=
  ∃ f g : Fin m → Fin n, StrictMono f ∧ StrictMono g ∧ ∀ i, π (f i) = τ (g i)

theorem common_bounded {π τ : Perm n} {m : ℕ} (h : Common π τ m) : m ≤ n := by
  obtain ⟨f,_,hf,_,_⟩ := h
  simpa using Fintype.card_le_of_injective f hf.injective

open scoped Classical in
noncomputable def lengths (π τ : Perm n) :=
  (Finset.range (n+1)).filter (Common π τ)

theorem mem_lengths {π τ : Perm n} {m : ℕ} : m ∈ lengths π τ ↔ Common π τ m := by
  classical
  rw [lengths, Finset.mem_filter, Finset.mem_range]
  exact ⟨And.right, fun h => ⟨Nat.lt_succ_of_le (common_bounded h),h⟩⟩

noncomputable def lcs (π τ : Perm n) := (lengths π τ).sup id

theorem lcs_le {π τ : Perm n} {b : ℕ} :
    lcs π τ ≤ b ↔ ∀ m, Common π τ m → m ≤ b := by
  simp only [lcs, Finset.sup_le_iff, mem_lengths, id_eq]

theorem lcs_attained (π τ : Perm n) : Common π τ (lcs π τ) := by
  have h : 0 ∈ lengths π τ := mem_lengths.mpr
    ⟨Fin.elim0,Fin.elim0,fun {i} => Fin.elim0 i,fun {i} => Fin.elim0 i,fun i => Fin.elim0 i⟩
  have ht := Finset.exists_mem_eq_sup (s := lengths π τ) ⟨0,h⟩ id
  obtain ⟨b,hb,eq⟩ := ht
  rw [lcs,eq]
  exact mem_lengths.mp hb

/-- Sorting an injective key on a finite set gives an actual permutation. -/
theorem exists_sorted (k : Fin n → ℕ) (hk : Function.Injective k) :
    ∃ π : Perm n, StrictMono (k ∘ π) := by
  let S := Finset.univ.image k
  have hs : S.card = n := by
    simp [S, Finset.card_image_of_injective _ hk]
  let h : Fin n → S := fun x => ⟨k x, Finset.mem_image_of_mem k (Finset.mem_univ _)⟩
  have hb : Function.Bijective h := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨fun _ _ eq => hk (congrArg Subtype.val eq), by simp [hs]⟩
  let e := Equiv.ofBijective h hb
  let a := S.orderIsoOfFin hs
  refine ⟨a.toEquiv.trans e.symm,?_⟩
  intro x y hxy
  change (e (e.symm (a x))).val < (e (e.symm (a y))).val
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact a.strictMono hxy

end Permutations
