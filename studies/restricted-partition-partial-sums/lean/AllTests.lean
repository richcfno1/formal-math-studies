import Carry
open Finset
namespace PartialSums
variable {ι : Type} {b p : ℕ} {s t : Finset ι} {K : ι → ℕ}

def Test (b p : ℕ) (s : Finset ι) (K : ι → ℕ) :=
  ∀ t ⊆ s, Allowed b p (t.sum K)

def Short (b p : ℕ) (s : Finset ι) (K : ι → ℕ) (r : ℕ) :=
  ∀ t ⊆ s, t.card ≤ r → Allowed b p (t.sum K)

theorem Test.sub (h : Test b p s K) (ht : t ⊆ s) : Test b p t K :=
  fun _ hu => h _ (hu.trans ht)

theorem Test.rows (h : Test b p s K) : Rows b p s K := by
  intro i hi
  simpa using h {i} (singleton_subset_iff.mpr hi)

theorem Clear.passes (hp : 2 ≤ p) (hpb : p ≤ b) (hc : Clear b p s K) : Test b p s K :=
  fun _ ht => totalOK (hp.trans hpb) hpb (hc.sub ht)

theorem addOne [DecidableEq ι] (hp : 2 ≤ p) (hpb : 2*p ≤ b+1) {i : ι} (hi : i ∉ s)
    (hr : Allowed b p (K i)) (hc : Clear b p s K) (ht : Allowed b p ((insert i s).sum K)) :
    Clear b p (insert i s) K := by
  have hall : Clear b b (insert i s) K := by
    intro j
    rw [sum_insert hi]
    have hu := hr j
    have hv := hc j
    omega
  intro j
  rw [← columnEq (by omega) le_rfl hall j]
  exact ht j

theorem passed (hp : 2 ≤ p) (hpb : 2*p ≤ b+1) (ht : Test b p s K) : Clear b p s K := by
  classical
  induction s using Finset.induction_on with
  | empty => intro j; simp; omega
  | @insert i s hi ih =>
    exact addOne hp hpb hi (ht.rows i (mem_insert_self _ _)) (ih (ht.sub (subset_insert _ _)))
      (ht _ (Subset.refl _))

theorem all_iff (hp : p.Prime) (hpb : 2*p ≤ b+1) (hr : Rows b p s K) :
    Survives b p s K ↔ Test b p s K := by
  have hm := hp.two_le
  rw [criterion (by omega) hp hr]
  exact ⟨Clear.passes hm (by omega),passed hm hpb⟩

end PartialSums
