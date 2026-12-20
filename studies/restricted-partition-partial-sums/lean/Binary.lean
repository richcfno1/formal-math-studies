import Support
open Finset
namespace PartialSums
variable {m b n : ℕ} {V T : Tuple m} {i j : Fin m}

def Flat (b : ℕ) (T : Tuple m) :=
  ∀ (n : ℕ) (V K : Tuple m), validV V → admissible b n V K →
   (0 < coefficient b n V T (exponent b T K) ↔ Test b 2 univ K)

theorem onesFail (hb : 2 ≤ b) (h : i ≠ j) : ¬Survives b 2 univ (pair i j 1 1) := by
  intro ha
  have hr : Allowed b 2 1 := validLow hb (by decide)
  have he := (pair_clear h 1 1).mp ((criterion hb Nat.prime_two (pair_rows h hr hr)).mp ha) 0
  simp [Nat.mod_eq_of_lt hb] at he

theorem binaryTrick (hv : validV V) (h : i ≠ j) (T : Tuple m) :
    coefficient 2 (weight V (pair i j 1 1)) V T (exponent 2 T (pair i j 1 1)) = 0 := by
  let K := pair i j 1 1
  by_contra hz
  obtain ⟨L,hl,he,hu⟩ := (collected hv _).mp (Nat.pos_of_ne_zero hz)
  have hkl : ∀ k, K k ≤ L k := by
    intro k
    have hx : read 2 (T k) (L k) = read 2 (T k) (K k) := congrFun he k
    have h0 : K k ≤ 1 := by
      unfold K pair
      split <;> split <;> omega
    rw [readSmall le_rfl (by omega : K k < 2)] at hx
    by_cases heq : L k = 0
    · rw [heq,read_zero] at hx
      omega
    omega
  have hi : K = L := by
    funext k
    by_contra ht
    have hh : weight V K < weight V L :=
      sum_lt_sum (fun l _ => Nat.mul_le_mul_left _ (hkl l))
        ⟨k,mem_univ k,Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne (hkl k) ht) (hv.1 k)⟩
    exact (ne_of_lt hh) hl.2.symm
  exact onesFail le_rfl h (hi.symm ▸ hu : Survives 2 2 univ K)

theorem binaryFails (hm : 2 ≤ m) (T : Tuple m) : ¬Flat 2 T := by
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,hm⟩
  have h : i < j := by show (0:ℕ)<1; decide
  obtain ⟨V,hv,_⟩ := weights h (le_refl 2)
  let K := pair i j 1 1
  have ht : Test 2 2 univ K := fun _ _ => monotoneBase le_rfl (by decide)
  intro hf
  have hz := (hf (weight V K) V K hv ⟨ht.rows,rfl⟩).mpr ht
  exact (ne_of_gt hz) (binaryTrick hv h.ne T)

theorem flat_iff (hb : 3 ≤ b) (ht : validT T) :
    Flat b T ↔ injectiveT T := by
  rw [← parameterClassification (by omega : 2 ≤ b) ht]
  unfold Flat Faithful
  refine ⟨fun h n V K hv hk => ?_,fun h n V K hv hk => ?_⟩
  · exact (h n V K hv hk).trans (all_iff Nat.prime_two (by omega) hk.1).symm
  · exact (h n V K hv hk).trans (all_iff Nat.prime_two (by omega) hk.1)

theorem support_iff (hb : 2 ≤ b) (hm : 2 ≤ m) (ht : validT T) :
    Flat b T ↔ 3 ≤ b ∧ injectiveT T := by
  by_cases he : b = 2
  · subst b
    simp [binaryFails hm T]
  · rw [flat_iff (by omega) ht]
    exact (and_iff_right (by omega)).symm

end PartialSums
