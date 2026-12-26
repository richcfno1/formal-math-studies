import Gas

open Finset
open scoped Classical
noncomputable section
namespace Shearer
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {p : V → ℝ} {S T : Finset V}

omit [DecidableEq V] in
theorem away_sub (G : SimpleGraph V) (S : Finset V) (v : V) : away G S v ⊆ S :=
  filter_subset _ _

theorem free_insert {v : V} :
    Free G (insert v S) ↔ Free G S ∧ (∀ i ∈ S, ¬ G.Adj v i) := by
  constructor
  · intro h
    exact ⟨fun i hi j hj => h i (mem_insert_of_mem hi) j (mem_insert_of_mem hj),
      fun i hi => h v (mem_insert_self _ _) i (mem_insert_of_mem hi)⟩
  · rintro ⟨h, ha⟩ i hi j hj
    rcases mem_insert.mp hi with rfl | hiS <;> rcases mem_insert.mp hj with rfl | hj
    · exact G.loopless.irrefl _
    · exact ha _ hj
    · exact fun e => ha _ hiS e.symm
    · exact h _ hiS _ hj

omit [DecidableEq V] in
theorem Z_empty {R : Type*} [CommRing R] (G : SimpleGraph V) (p : V → R) :
    Z G p ∅ = 1 := by simp [Z, Free]

theorem Z_insert {R : Type*} [CommRing R] (G : SimpleGraph V) (p : V → R)
    {v : V} {S : Finset V} (hv : v ∉ S) :
    Z G p (insert v S) = Z G p S - p v * Z G p (away G S v) := by
  unfold Z
  rw [sum_powerset_insert hv, sub_eq_add_neg, ← neg_mul, mul_sum]
  congr 1
  refine Eq.trans (sum_subset (powerset_mono.mpr (away_sub G S v)) ?_).symm ?_
  · intro I hI hI'
    refine ite_eq_right fun hf => hI' (mem_powerset.mpr fun i hi => ?_)
    exact mem_filter.mpr ⟨mem_powerset.mp hI hi, (free_insert.mp hf).2 i hi⟩
  · refine sum_congr rfl fun I hI => ?_
    have hsub := mem_powerset.mp hI
    have hn : v ∉ I := fun hv' => hv (away_sub G S v (hsub hv'))
    have ha : ∀ i ∈ I, ¬ G.Adj v i := fun _ hi => (mem_filter.mp (hsub hi)).2
    have he : Free G (insert v I) ↔ Free G I := free_insert.trans (and_iff_left ha)
    simp [prod_insert hn, he]

theorem Z_anti (hp : ∀ i, 0 ≤ p i) (hS : Closed G p S) (h : T ⊆ S) :
    Z G p S ≤ Z G p T := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases eq_or_ssubset_of_subset h with he | hs
    · exact le_of_eq (congrArg (Z G p) he.symm)
    obtain ⟨v, hv, hn⟩ := exists_of_ssubset hs
    have ht := ih (S.erase v) (erase_ssubset hv)
      (fun _ hs => hS _ (hs.trans (erase_subset _ _))) (subset_erase.mpr ⟨h,hn⟩)
    refine le_trans ?_ ht
    have hrec := Z_insert G p (notMem_erase v S)
    rw [insert_erase hv] at hrec
    rw [hrec]
    exact sub_le_self _ (mul_nonneg (hp v) (hS _ ((away_sub _ _ _).trans (erase_subset _ _))))

end Shearer
