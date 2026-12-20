import Pairs
open Finset
namespace PartialSums
variable {m b : ℕ} {i j : Fin m} {T : Tuple m}

def Faithful (b : ℕ) (T : Tuple m) :=
  ∀ (n : ℕ) (V K : Tuple m), validV V → admissible b n V K →
   (0 < coefficient b n V T (exponent b T K) ↔ Survives b 2 univ K)

theorem goodParameters (hb : 2 ≤ b) (ht : validT T) (h : injectiveT T) : Faithful b T := by
  intro n V K hv hk
  rw [collected hv]
  constructor
  · rintro ⟨L,hl,he,hu⟩
    rw [readUnique hb ht hv h hl hk he] at hu
    exact hu
  · exact fun hu => ⟨K,hk,rfl,hu⟩

theorem hiddenSurvivor (hb : 2 ≤ b) (hi : T i = 1) (hj : T j = 1) (h : i < j) :
    ¬Faithful b T := by
  obtain ⟨V,hv,he⟩ := weights h hb
  let K := pair i j b b
  let L := pair i j (b*b) 1
  let n := weight V K
  have hk : admissible b n V K :=
    ⟨pair_rows h.ne (radix_ok le_rfl hb) (radix_ok le_rfl hb),rfl⟩
  have hc : Clear b 2 univ L := squareClear hb h.ne
  have hl : admissible b n V L := by
    refine ⟨(hc.passes le_rfl hb).rows,?_⟩
    unfold n weight L K
    rw [pair_sum h.ne _ _ (fun k x => V k * x) (by simp),
      pair_sum h.ne _ _ (fun k x => V k * x) (by simp),he]
    ring
  have hx : exponent b T L = exponent b T K := by
    have h1 : read b 1 1 = 1 := readSmall hb hb _
    have h2 : read b 1 b = 1 := by
      simpa only [mul_one,one_mul,h1] using readMul hb 1 1
    funext k
    by_cases hki : k=i
    · subst k
      simp [exponent,K,L,pair,h.ne,hi,readMul hb,h2]
    by_cases hkj : k=j
    · subst k
      simp [exponent,K,L,pair,h.ne',hj,h2,h1]
    simp [exponent,K,L,pair,hki,hkj]
  intro hf
  apply twinFails hb h.ne
  apply (hf n V K hv hk).mp
  exact (collected hv _).mpr ⟨L,hl,hx,(criterion hb Nat.prime_two hl.1).mpr hc⟩

theorem parameterClassification (hb : 2 ≤ b) (ht : validT T) :
    Faithful b T ↔ injectiveT T := by
  refine ⟨?_,goodParameters hb ht⟩
  intro hf i j hi hj
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (hiddenSurvivor hb hi hj h hf)
  · exact h
  · exact False.elim (hiddenSurvivor hb hj hi h hf)

end PartialSums
