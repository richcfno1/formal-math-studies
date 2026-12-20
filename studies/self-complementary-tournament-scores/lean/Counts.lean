import Reflection
namespace Score
noncomputable section
open Finset

abbrev Bin (n k : ℕ) := {w : W // w.length = n ∧ dn w = k}
abbrev Slice (P : W → Prop) (n : ℕ) := {w : W // w.length = 2*n ∧ Bal w ∧ P w}
def AnyWalk (_ : W) := True
def count (P : W → Prop) (n : ℕ) := Nat.card (Slice P n)

instance binFinite (n k : ℕ) : Finite (Bin n k) :=
  Finite.of_injective (β:=List.Vector Bool n) (fun w => (⟨w.1,w.2.1⟩ : List.Vector Bool n))
    (fun _ _ h => Subtype.ext (congrArg List.Vector.toList h))

instance sliceFinite (P : W → Prop) (n : ℕ) : Finite (Slice P n) :=
  Finite.of_injective (β:=List.Vector Bool (2*n)) (fun w => (⟨w.1,w.2.1⟩ : List.Vector Bool (2*n)))
    (fun _ _ h => Subtype.ext (congrArg List.Vector.toList h))

theorem bin_succ (n k : ℕ) :
    Nat.card (Bin (n+1) (k+1)) = Nat.card (Bin n k) + Nat.card (Bin n (k+1)) := by
  let f : Bin n k ⊕ Bin n (k+1) → Bin (n+1) (k+1)
    | .inl x => ⟨false::x.1,by simp [dn,x.2.1,x.2.2]⟩
    | .inr x => ⟨true::x.1,by simp [dn,x.2.1,x.2.2]⟩
  have h : Function.Bijective f := by
    constructor
    · rintro (x|x) (y|y) h <;> simp [f,Subtype.ext_iff] at *
      all_goals assumption
    · rintro ⟨_ | ⟨(_|_),w⟩,h⟩
      · simp at h
      · exact ⟨.inl ⟨w,by simpa [dn] using h⟩,rfl⟩
      · exact ⟨.inr ⟨w,by simpa [dn] using h⟩,rfl⟩
  rw [← Nat.card_sum]
  exact Nat.card_congr (Equiv.ofBijective f h).symm

theorem bin_zero (n : ℕ) : Nat.card (Bin n 0) = 1 := by
  have h (w : W) (h : dn w = 0) : w = List.replicate w.length true := by
    induction w with
    | nil => rfl
    | cons a w ih =>
      cases a
      · simp [dn] at h
      · rw [List.length_cons,List.replicate_succ,← ih h]
  have r : dn (List.replicate n true) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ]; exact ih
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨?_⟩,⟨⟨_,List.length_replicate,r⟩⟩⟩
  intro x y
  apply Subtype.ext
  exact (h x.1 x.2.2).trans (by rw [x.2.1.trans y.2.1.symm];exact (h y.1 y.2.2).symm)

theorem bin_count (n k : ℕ) : Nat.card (Bin n k) = n.choose k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact bin_zero 0
    | succ k =>
      have : IsEmpty (Bin 0 (k+1)) := ⟨by rintro ⟨w,p,q⟩; simp at p; simp [p,dn] at q⟩
      simp
  | succ n ih =>
    cases k with
    | zero => rw [bin_zero,Nat.choose_zero_right]
    | succ k => rw [bin_succ,ih,ih,Nat.choose_succ_succ]

theorem any_count (n : ℕ) : count AnyWalk n = B n := by
  have e : Slice AnyWalk n = Bin (2*n) n := by
    have p : (fun w : W => w.length = 2*n ∧ Bal w ∧ AnyWalk w) =
        fun w : W => w.length = 2*n ∧ dn w = n := by
      funext w
      have q := measure w
      simp only [Bal, AnyWalk,and_true]
      exact propext (by omega)
    exact congrArg Subtype p
  unfold count B Nat.centralBinom
  rw [e,bin_count]

theorem card_pairs (s t : ℕ → Type) [∀ i, Finite (s i)] [∀ i, Finite (t i)] (n : ℕ) :
    Nat.card (Σ j : Fin (n+1), s j × t (n-j)) =
    conv (fun i => Nat.card (s i)) (fun i => Nat.card (t i)) n := by
  rw [Nat.card_sigma,conv,Finset.sum_range]
  simp only [Nat.card_prod]

theorem slice_index {w : W} (bw : Bal w) {n : ℕ} (p : w.length = 2*n) : dn w = n := by
  have := bw.len
  omega

end
end Score
