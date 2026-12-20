import USP.Permutation
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Log

/-!
# A dyadic specialization of the puzzle tensor

The local positive integral tensor has entries 1 and 2^q. Restrict every slot
of its column-wise tensor power to the puzzle words. Its ordinary support is
full. Reduction modulo 2^q recovers precisely the surviving triples.

The off-diagonal permanent of this restriction recovers the number of
alternative matchings exactly once 2^q exceeds the archimedean bound (r!)².
The count is unchanged by replacing any of the 27 entries by a congruent
integer, including negative representatives.
-/
namespace SUSP
namespace Arithmetic
noncomputable section
open Family
open scoped Classical

variable {R C I : Type} {q : ℕ}

abbrev Tensor (I : Type) := I → I → I → ℤ

def radix (q : ℕ) : ℤ := 2 ^ q

/-- A single positive integral tensor on three letters. -/
def localTensor (q : ℕ) : Tensor Family := fun x y z =>
  if good (x = X) (y = Y) (z = Z) then 1 else radix q

def IsLift (q : ℕ) (T : Tensor Family) : Prop :=
  ∀ x y z, T x y z ≡ localTensor q x y z [ZMOD radix q]

theorem localTensor_isLift (q : ℕ) : IsLift q (localTensor q) :=
  fun _ _ _ => Int.ModEq.refl _

/-- Each entry may be shifted by an arbitrary signed multiple of the radix. -/
theorem shifted_isLift (q : ℕ) (D : Tensor Family) :
    IsLift q (fun x y z => localTensor q x y z + radix q * D x y z) :=
  fun _ _ _ => Int.add_mul_emod_self_left _ _ _

theorem localTensor_pos (q : ℕ) (x y z : Family) : 0 < localTensor q x y z := by
  unfold localTensor
  split
  · exact zero_lt_one
  · exact Int.pow_pos (by decide : (0 : ℤ) < 2)

/-- Pull back the tensor power along the row-word map in each of its three slots. -/
def restrictedPower [Fintype C] (T : Tensor Family) (p : R → C → Family) : Tensor R :=
  fun a b c => ∏ v, T (p a v) (p b v) (p c v)

theorem restrictedPower_pos [Fintype C] (q : ℕ) (p : R → C → Family) (a b c : R) :
    0 < restrictedPower (localTensor q) p a b c :=
  Finset.prod_pos fun _ _ => localTensor_pos _ _ _ _

theorem mod_prod {B : ℤ} {f g : I → ℤ} (s : Finset I)
    (h : ∀ i, f i ≡ g i [ZMOD B]) :
    (∏ i ∈ s, f i) ≡ (∏ i ∈ s, g i) [ZMOD B] := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact Int.ModEq.refl _
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i).mul ih

theorem mod_sum {B : ℤ} {f g : I → ℤ} (s : Finset I)
    (h : ∀ i, f i ≡ g i [ZMOD B]) :
    (∑ i ∈ s, f i) ≡ (∑ i ∈ s, g i) [ZMOD B] := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Int.ModEq.refl _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i).add ih

def bit (P : Prop) : ℤ := if P then 1 else 0

theorem mod_bit_prod [Fintype I] {B : ℤ} (f : I → ℤ) (P : I → Prop)
    (h : ∀ i, f i ≡ bit (P i) [ZMOD B]) :
    (∏ i, f i) ≡ bit (∀ i, P i) [ZMOD B] := by
  have e : (∏ i, bit (P i)) = bit (∀ i, P i) := by
    by_cases hp : ∀ i, P i
    · rw [Finset.prod_eq_one (fun i _ => by simp [bit, hp i])]
      simp [bit, hp]
    · have he := not_forall.mp hp
      obtain ⟨i, hi⟩ := he
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [bit, hi])]
      simp [bit, hp]
  rw [← e]
  exact mod_prod _ h

variable {T : Tensor Family}

theorem restrictedPower_modEq [Fintype C] (hT : IsLift q T)
    (p : R → C → Family) (a b c : R) :
    restrictedPower T p a b c ≡ bit (survives p a b c) [ZMOD radix q] := by
  unfold restrictedPower survives
  apply mod_bit_prod
  intro i
  apply (hT _ _ _).trans
  unfold localTensor bit
  split
  · exact Int.ModEq.refl _
  · exact Int.modEq_zero_iff_dvd.mpr (dvd_refl _)

/-- Exactly the surviving triples remain in the support of the reduction. -/
theorem residue_support [Fintype C] (hq : 1 < radix q) (hT : IsLift q T)
    (p : R → C → Family) (a b c : R) :
    restrictedPower T p a b c % radix q ≠ 0 ↔ survives p a b c := by
  have h : restrictedPower T p a b c % radix q = bit (survives p a b c) % radix q :=
    restrictedPower_modEq hT p a b c
  rw [h]
  by_cases he : survives p a b c
  · simp [bit, he, Int.emod_eq_of_lt zero_le_one hq]
  · simp [bit, he]

abbrev Pair (R : Type) := Equiv.Perm R × Equiv.Perm R

def diagonal (R : Type) : Pair R := (Equiv.refl R, Equiv.refl R)

variable [Fintype R]

def nonDiag (R : Type) [Fintype R] : Finset (Pair R) := Finset.univ.erase (diagonal R)

/-- The first permutation is fixed to the identity, so there is no factor r!. -/
def offPermanent (A : Tensor R) : ℤ :=
  ∑ e ∈ nonDiag R, ∏ i, A i (e.1 i) (e.2 i)

def admitted (E : Edges R) (e : Pair R) : Prop := ∀ i, E i (e.1 i) (e.2 i)

def witnesses (E : Edges R) : Finset (Pair R) := (nonDiag R).filter (admitted E)

theorem mem_witnesses (E : Edges R) (e : Pair R) :
    e ∈ witnesses E ↔ e ≠ diagonal R ∧ admitted E e := by
  simp [witnesses, nonDiag]

theorem witness_bound (E : Edges R) : (witnesses E).card ≤ (Fintype.card R).factorial ^ 2 := by
  apply (Finset.card_le_univ (witnesses E)).trans
  unfold Pair
  rw [Fintype.card_prod, Fintype.card_perm, pow_two]

theorem offPermanent_modEq [Fintype C] (hT : IsLift q T) (p : R → C → Family) :
    offPermanent (restrictedPower T p) ≡ ((witnesses (survives p)).card : ℤ)
      [ZMOD radix q] := by
  unfold offPermanent witnesses
  rw [← Finset.sum_boole]
  apply mod_sum
  intro e
  exact mod_bit_prod _ (fun i => survives p i (e.1 i) (e.2 i))
    (fun i => restrictedPower_modEq hT p i (e.1 i) (e.2 i))

def Wide (R : Type) [Fintype R] (q : ℕ) : Prop := (Fintype.card R).factorial ^ 2 < 2 ^ q

def precision (R : Type) [Fintype R] : ℕ := Nat.log 2 ((Fintype.card R).factorial ^ 2) + 1

theorem precision_wide (R : Type) [Fintype R] : Wide R (precision R) :=
  Nat.lt_pow_succ_log_self (by decide : 1 < 2) _

theorem Wide.one_lt (hq : Wide R q) : 1 < radix q := by
  have hp : 0 < (Fintype.card R).factorial ^ 2 := Nat.pow_pos (Nat.factorial_pos _)
  have h : 1 < (2 : ℕ)^q := lt_of_le_of_lt hp hq
  simpa [radix] using (Int.ofNat_lt.mpr h)

/-- The finite-place congruence and real-place bound together recover the
exact count, without any wraparound. -/
theorem residue_count [Fintype C] (hq : Wide R q) (hT : IsLift q T)
    (p : R → C → Family) :
    offPermanent (restrictedPower T p) % radix q = ((witnesses (survives p)).card : ℤ) := by
  have hc : (witnesses (survives p)).card < 2 ^ q :=
    lt_of_le_of_lt (witness_bound _) hq
  have hlt : ((witnesses (survives p)).card : ℤ) < radix q := by
    simpa [radix] using Int.ofNat_lt.mpr hc
  exact Eq.trans (offPermanent_modEq hT p) (Int.emod_eq_of_lt (Int.natCast_nonneg _) hlt)

/-- Non-diagonal perfect matchings as edge sets, with no ordering on the edges. -/
abbrev Alternative (E : Edges R) :=
  {M : Edges R // Perfect E M ∧ ∃ x y z, M x y z ∧ ¬ (x = y ∧ y = z)}

def graph (e : Pair R) : Edges R := fun x y z => e.1 x = y ∧ e.2 x = z

private def witnessMatching (E : Edges R) (e : ↥(witnesses E)) : Alternative E := by
  obtain ⟨hn, he⟩ := (mem_witnesses E e.val).mp e.property
  refine ⟨graph e.val, ?_, ?_⟩
  · constructor
    · rintro _ _ _ ⟨rfl, rfl⟩
      exact he _
    · exact fun x => ⟨_, _, rfl, rfl⟩
    · intro y
      obtain ⟨x,rfl⟩ := e.val.1.surjective y
      exact ⟨x,_,rfl,rfl⟩
    · intro z
      obtain ⟨x,rfl⟩ := e.val.2.surjective z
      exact ⟨x,_,rfl,rfl⟩
    · rintro _ _ _ _ _ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
      exact ⟨rfl,rfl⟩
    · rintro x _ _ x' _ ⟨rfl,rfl⟩ ⟨h,rfl⟩
      obtain rfl := e.val.1.injective h
      exact ⟨rfl,rfl⟩
    · rintro x _ _ x' _ ⟨rfl,rfl⟩ ⟨rfl,h⟩
      obtain rfl := e.val.2.injective h
      exact ⟨rfl,rfl⟩
  · by_contra! hall
    have hf (x : R) := hall x _ _ ⟨rfl,rfl⟩
    exact hn (Prod.ext (Equiv.ext fun x => (hf x).1.symm)
      (Equiv.ext fun x => ((hf x).1.trans (hf x).2).symm))

/-- Each normalized permutation pair represents one matching and vice versa. -/
def matchingEquiv (E : Edges R) : ↥(witnesses E) ≃ Alternative E := by
  apply Equiv.ofBijective (witnessMatching E)
  constructor
  · intro e d h
    have hG : graph e.val = graph d.val := congrArg Subtype.val h
    have hp (x : R) : graph d.val x (e.val.1 x) (e.val.2 x) := by
      rw [← hG]
      exact ⟨rfl,rfl⟩
    exact Subtype.ext (Prod.ext (Equiv.ext fun x => (hp x).1.symm)
      (Equiv.ext fun x => (hp x).2.symm))
  · rintro ⟨M, H, x, y, z, hxyz, hn⟩
    choose g h hg using H.coverX
    have bg : Function.Bijective g := by
      constructor
      · intro i j hij
        have hi := hg i
        rw [hij] at hi
        exact (H.uniqY hi (hg j)).1
      · intro b
        obtain ⟨i,k,hi⟩ := H.coverY b
        exact ⟨i,(H.uniqX (hg i) hi).1⟩
    have bh : Function.Bijective h := by
      constructor
      · intro i j hij
        have hi := hg i
        rw [hij] at hi
        exact (H.uniqZ hi (hg j)).1
      · intro c
        obtain ⟨i,j,hi⟩ := H.coverZ c
        exact ⟨i,(H.uniqX (hg i) hi).2⟩
    let e : Pair R := (Equiv.ofBijective g bg, Equiv.ofBijective h bh)
    have he : e ∈ witnesses E := by
      refine (mem_witnesses E e).mpr ⟨?_, fun i => H.sub (hg i)⟩
      intro hdiag
      obtain ⟨hy,hz⟩ := H.uniqX (hg x) hxyz
      have h1 : g x = x := Equiv.congr_fun (congrArg Prod.fst hdiag) x
      have h2 : h x = x := Equiv.congr_fun (congrArg Prod.snd hdiag) x
      exact hn ⟨h1.symm.trans hy, (hy.symm.trans h1).trans (h2.symm.trans hz)⟩
    refine ⟨⟨e,he⟩, Subtype.ext ?_⟩
    change graph e = M
    funext i j k
    apply propext
    constructor
    · rintro ⟨rfl,rfl⟩
      exact hg i
    · exact H.uniqX (hg i)

/-- Recovery of the number of alternative perfect matchings as edge sets. -/
theorem residue_eq_matching_count [Fintype C] (hq : Wide R q) (hT : IsLift q T)
    (p : R → C → Family) :
    offPermanent (restrictedPower T p) % radix q = (Nat.card (Alternative (survives p)) : ℤ) := by
  rw [← Nat.card_congr (matchingEquiv _), Nat.card_eq_fintype_card, Fintype.card_coe]
  exact residue_count hq hT p

/-- Read a block of q bits starting at position b, rounding the lower b
bits to the nearest integer before reduction. -/
def readBlock (q b : ℕ) (a : ℤ) : ℤ :=
  ((2 * a + radix b) / (2 * radix b)) % radix q

/-- The count can be read from a middle block even in the presence of
arbitrary high digits k and signed error smaller than half a low unit.
The observed integer is scaled by 2^b. -/
theorem readBlock_count [Fintype C] (hq : Wide R q) (hT : IsLift q T)
    (p : R → C → Family) (b : ℕ) (k err : ℤ) (herr : |2 * err| < radix b) :
    readBlock q b (radix b * (offPermanent (restrictedPower T p) + radix q * k) + err)
      = (Nat.card (Alternative (survives p)) : ℤ) := by
  have hb : 0 < radix b := Int.pow_pos (by decide : (0 : ℤ) < 2)
  obtain ⟨hl,hu⟩ := abs_lt.mp herr
  have round (s : ℤ) : (2 * (radix b * s + err) + radix b) / (2 * radix b) = s := by
    rw [mul_add, ← mul_assoc, add_assoc, Int.mul_add_ediv_left _ _ (by omega),
        Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]
  rw [readBlock, round, Int.add_mul_emod_self_left, residue_eq_matching_count hq hT]

theorem residue_zero_iff [Fintype C] (hq : Wide R q) (hT : IsLift q T)
    (p : R → C → Family) :
    offPermanent (restrictedPower T p) % radix q = 0 ↔ ¬ HasAlt (survives p) := by
  rw [residue_count hq hT p, Int.natCast_eq_zero, ← Nat.le_zero, ← Nat.not_lt, Finset.card_pos]
  apply not_congr
  constructor
  · rintro ⟨e,he⟩
    obtain ⟨M,hM⟩ := matchingEquiv _ ⟨e,he⟩
    exact ⟨M,hM⟩
  · rintro ⟨M,hM⟩
    obtain ⟨e,he⟩ := (matchingEquiv _).symm ⟨M,hM⟩
    exact ⟨e,he⟩

theorem compatible {a b c : Prop} : good a b c ↔ ¬ exactlyTwo a b c := by
  unfold good exactlyTwo
  tauto

/-- Starting directly from the three-permutation definition, normalize the
first permutation, and test the integral tensor by one modular comparison. -/
theorem strong_iff_residue [Fintype C] (hq : Wide R q) (hT : IsLift q T)
    (p : R → C → Family) :
    Strong p ↔ offPermanent (restrictedPower T p) % radix q = 0 := by
  rw [residue_count hq hT p, Int.natCast_eq_zero, ← Nat.le_zero, ← Nat.not_lt, Finset.card_pos]
  constructor
  · rintro hp ⟨e,he⟩
    obtain ⟨hn, hall⟩ := (mem_witnesses _ _).mp he
    rcases hp (Equiv.refl R) e.1 e.2 with ⟨h₁,h₂⟩ | ⟨i,v,hi⟩
    · exact hn (Prod.ext h₁.symm (h₁.trans h₂).symm)
    · exact compatible.mp (hall i v) hi
  · intro hempty f g h
    by_cases hall : f = g ∧ g = h
    · exact Or.inl hall
    right
    by_contra! hn
    let e : Pair R := (f.symm.trans g, f.symm.trans h)
    apply hempty
    refine ⟨e, (mem_witnesses _ _).mpr ⟨?_, ?_⟩⟩
    · intro hdiag
      have hg : f = g := Equiv.ext fun i => by
        simpa [e, diagonal] using (Equiv.congr_fun (congrArg Prod.fst hdiag) (f i)).symm
      have hh : f = h := Equiv.ext fun i => by
        simpa [e, diagonal] using (Equiv.congr_fun (congrArg Prod.snd hdiag) (f i)).symm
      exact hall ⟨hg, hg.symm.trans hh⟩
    · intro i v
      apply compatible.mpr
      simpa [e] using hn (f.symm i) v

end
end Arithmetic

open Arithmetic

/-- Arithmetic proof of the puzzle criterion by recovery of an integer count. -/
theorem arithmetic_iff {R C : Type} (p : R → C → Family) [Fintype R] [Fintype C] :
    Strong p ↔ ¬ HasAlt (survives p) :=
  (strong_iff_residue (precision_wide R) (localTensor_isLift _) p).trans
    (residue_zero_iff (precision_wide R) (localTensor_isLift _) p)

end SUSP
