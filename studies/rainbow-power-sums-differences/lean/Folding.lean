import Plateau

noncomputable section
namespace Rainbow
open scoped Classical
open Function


variable {n r : ℕ} {L : Type}

def last (n : ℕ) : ℕ := (n-1)/2

def foldIndex (x : ZMod n) : ℕ := min (-x).val (x-1).val

def readPath (c : ZMod n → L) (i : ℕ) : L := c (-(i : ZMod n))

def Covers (w : ℕ → L) (m : ℕ) : Prop := ∀ a, ∃ i, i ≤ m ∧ w i = a

def Allowed (w : ℕ → L) (m : ℕ) : Prop :=
  ∀ i, i < m → Repeat (w i) (w (i+1)) (w 0)

theorem fold_zero : foldIndex (0 : ZMod n) = 0 := by
  simp [foldIndex]

theorem fold_mirror (x : ZMod n) : foldIndex (1-x) = foldIndex x := by
  rw [foldIndex,foldIndex,neg_sub,show 1-x-1 = -x by ring,min_comm]

theorem Mirror.fold {c : ZMod n → L} (h : Mirror c) (x : ZMod n) [NeZero n] :
    readPath c (foldIndex x) = c x := by
  rw [readPath,foldIndex]
  rcases le_total (-x).val (x-1).val with he|he
  · rw [min_eq_left he,ZMod.natCast_zmod_val,neg_neg]
  rw [min_eq_right he,ZMod.natCast_zmod_val,neg_sub]
  exact h x

theorem Avoid.steps {c : ZMod n → L} (ha : Avoid c) (hm : Mirror c) (m : ℕ) :
    Allowed (readPath c) m := by
  intro i _
  unfold readPath
  rw [Nat.cast_zero,neg_zero,Nat.cast_succ]
  have hu := ha ((i:ZMod n)+1)
  have he := hm ((i:ZMod n)+1)
  rw [show 1-((i:ZMod n)+1) = -i by ring] at he
  rw [he]
  exact hu

theorem Repeat.flip {a b d : L} (h : Repeat a b d) : Repeat b a d :=
  h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)

theorem Allowed.close {w : ℕ → L} {m i j : ℕ} (ha : Allowed w m)
    (hi : i ≤ m) (hj : j ≤ m) (hu : i ≤ j+1) (hv : j ≤ i+1) :
    Repeat (w i) (w j) (w 0) := by
  rcases (show i=j ∨ i+1=j ∨ j+1=i by omega) with h|h|h
  · exact Or.inl (congrArg w h)
  · subst j;exact ha i (by omega)
  · subst i;exact (ha j (by omega)).flip

variable [NeZero n]

theorem fold_sum (x : ZMod n) : (-x).val + (x-1).val = n-1 := by
  by_cases hx : x=0
  · subst x
    cases n with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n => simp only [neg_zero,ZMod.val_zero,zero_add,zero_sub];exact ZMod.val_neg_one n
  have hu := ZMod.val_lt x
  have h0 := (ZMod.val_eq_zero x).not.mpr hx
  have : Fact (1<n) := ⟨by omega⟩
  rw [ZMod.neg_val,ite_eq_right hx,ZMod.val_sub (by rw [ZMod.val_one];omega),ZMod.val_one]
  omega

theorem fold_le (x : ZMod n) : foldIndex x ≤ last n := by
  have := fold_sum x
  unfold last foldIndex
  omega

theorem fold_neg {i : ℕ} (hi : i ≤ last n) : foldIndex (-(i:ZMod n)) = i := by
  have h := fold_sum (-(i:ZMod n))
  have hn : 0<n := Nat.pos_of_ne_zero (NeZero.ne _)
  unfold last at hi
  unfold foldIndex
  rw [neg_neg,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)] at h ⊢
  omega

theorem fold_edge (x : ZMod n) :
    foldIndex x ≤ foldIndex (-x)+1 ∧ foldIndex (-x) ≤ foldIndex x+1 := by
  by_cases hx : x=0
  · subst x;simp
  have hu := fold_sum x
  have hv := fold_sum (-x)
  have hw := ZMod.val_lt x
  unfold foldIndex
  rw [neg_neg] at hv ⊢
  rw [ZMod.neg_val,ite_eq_right hx] at hu ⊢
  omega

theorem Mirror.covers {c : ZMod n → L} (hm : Mirror c) (hs : Surjective c) :
    Covers (readPath c) (last n) := by
  intro a
  obtain ⟨x,hx⟩ := hs a
  exact ⟨_,fold_le x,(hm.fold x).trans hx⟩

theorem Covers.fold {w : ℕ → L} (hs : Covers w (last n)) :
    Surjective (w ∘ (foldIndex : ZMod n → ℕ)) := by
  intro a
  obtain ⟨i,hi,ha⟩ := hs a
  exact ⟨-i,by rw [Function.comp_apply,fold_neg hi,ha]⟩

theorem Allowed.fold {w : ℕ → L} (ha : Allowed w (last n)) :
    Free (plus n) (w ∘ foldIndex) := by
  apply free_plus
  · exact fun x => congrArg w (fold_mirror x)
  · intro x
    simp only [Function.comp_apply,fold_zero]
    exact ha.close (fold_le x) (fold_le (-x)) (fold_edge x).1 (fold_edge x).2

theorem path_form [Fact (1<n)] {c : ZMod n → Fin r} (hs : Surjective c) (hr : 3 ≤ r) :
    Free (plus n) c ↔
      ∃ w : ℕ → Fin r, Covers w (last n) ∧ Allowed w (last n) ∧ c=w ∘ foldIndex := by
  constructor
  · intro hf
    obtain ⟨hm,ha⟩ := (plus_iff hs hr).mp hf
    exact ⟨_,hm.covers hs,ha.steps hm _,funext (fun x => (hm.fold x).symm)⟩
  · rintro ⟨w,_,ha,rfl⟩
    exact ha.fold

end Rainbow
