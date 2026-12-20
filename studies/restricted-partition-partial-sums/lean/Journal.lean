import Binary
open Finset
namespace PartialSums

def Indexed (b m : ℕ) :=
  ∀ (n : ℕ) (V T K : Tuple m), validV V → validT T → admissible b n V K →
    (modified b K = 1 ↔ Test b 2 univ K)

def Conjecture :=
  ∀ b ≥ 2, ∀ m ≥ 1, Indexed b m

def M (b : ℕ) := {k | ∀ j : ℕ, k / b^j % b = 0 ∨ k / b^j % b = 1}

theorem journalSet (b k : ℕ) : k ∈ M b ↔ Allowed b 2 k := by
  change (∀ j, k / b^j % b = 0 ∨ k / b^j % b = 1) ↔ ∀ j, digit b k j < 2
  apply forall_congr'
  intro j
  unfold digit
  omega

theorem residue {m b : ℕ} (K : Tuple m) : modified b K = 1 ↔ Survives b 2 univ K := by
  unfold modified Survives
  omega

theorem corrected {m b : ℕ} (hb : 3 ≤ b) : Indexed b m := by
  intro n V T K _ _ hk
  exact (residue K).trans (all_iff Nat.prime_two (by omega) hk.1)

theorem originalTerms {m b n : ℕ} {V K : Tuple m} (hb : 3 ≤ b) (h : admissible b n V K) :
    modified b K = 1 ↔ ∀ t : Finset (Fin m), (∑ i ∈ t, K i) ∈ M b := by
  rw [residue,all_iff Nat.prime_two (by omega) h.1]
  exact ⟨fun ht t => (journalSet _ _).mpr (ht t (subset_univ _)),
    fun hu t _ => (journalSet _ _).mp (hu t)⟩

theorem binaryIndexed {m : ℕ} (hm : 2 ≤ m) : ¬Indexed 2 m := by
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,hm⟩
  have h : i < j := by show (0:ℕ)<1; decide
  obtain ⟨V,hv,_⟩ := weights h (le_refl 2)
  let K := pair i j 1 1
  have ht : Test 2 2 univ K := fun _ _ => monotoneBase le_rfl (by decide)
  intro hc
  have hz := (hc (weight V K) V (fun _ => 2) K hv (by intro; exact Nat.zero_lt_succ _)
    ⟨ht.rows,rfl⟩).mpr ht
  exact onesFail le_rfl h.ne ((residue K).mp hz)

theorem indexed_iff {b m : ℕ} (hb : 2 ≤ b) (hm : 2 ≤ m) :
    Indexed b m ↔ 3 ≤ b :=
  ⟨fun h => by
    by_contra! hu
    have he : b = 2 := by omega
    subst b
    exact binaryIndexed hm h,corrected⟩

theorem singleEntry {b m : ℕ} (h : m ≤ 1) (hb : 2 ≤ b) : Indexed b m := by
  intro n V T K _ _ hk
  have hc : Clear b 2 univ K := by
    intro j
    have hl : (∑ i, digit b (K i) j) ≤ ∑ _i : Fin m, 1 :=
      sum_le_sum (fun k _ => Nat.le_of_lt_succ (hk.1 k (mem_univ _) j))
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at hl
    omega
  exact iff_of_true ((residue K).mpr ((criterion hb Nat.prime_two hk.1).mpr hc))
    (hc.passes (by decide) hb)

theorem dilcherEricksen : ¬Conjecture :=
  fun h => binaryIndexed (le_refl 2) (h 2 le_rfl 2 (by decide))

end PartialSums
