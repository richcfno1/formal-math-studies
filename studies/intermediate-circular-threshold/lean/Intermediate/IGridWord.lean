import Intermediate.IGridClosureSpec

/-!
# Reading the letters of the physical circle

The bit sp k records a special end after batch k. There is one inserted
letter at offset B of such a batch. The first seamLen letters of the
following batch are read in the old coordinates. The predecessor of
batch zero is taken on the preceding turn of the circuit.
-/
namespace IGrid

variable {m A h B Q L T : Nat} {sp specialII : Nat → Bool}
  {P : Nat → Nat → Nat} {mask : Nat → Nat → Bool} {batch : Nat → Nat}
  {w : Nat → Fin (4*A+2)}

namespace Reading

def label (m A h B T : Nat) (sp : Nat → Bool) (P : Nat → Nat → Nat) (k j : Nat) : Nat :=
  if j=B then P k (spin m (A-1))
  else if sp (k+8*T-1) = true ∧ j < seamLen m A then
    P (k+8*T-1) (spin m (A-1-(j+1)))
  else P k (slot A h (j/A) (A-1-j%A))

theorem mono (C : Circuit m A B Q L T sp mask P batch) {x y : Nat} (le : x≤y) :
    batch x ≤ batch y := by
  have inc (d : Nat) : batch x ≤ batch (x+d) := by
    induction d with
    | zero => exact Nat.le_refl _
    | succ d ih =>
      rw [←Nat.add_assoc,C.step]
      omega
  simpa only [Nat.add_sub_of_le le] using inc (y-x)

theorem locate (C : Circuit m A B Q L T sp mask P batch) (bp : 0<B) (i : Nat) :
    ∃ k, batch k ≤ i ∧ i < batch (k+1) := by
  induction i with
  | zero => exact ⟨0,by rw [C.zero];omega,by rw [C.step];omega⟩
  | succ i ih =>
    obtain ⟨k,lo,hi⟩ := ih
    by_cases endpt : i+1 = batch (k+1)
    · exact ⟨k+1,by omega,by rw [C.step];omega⟩
    · exact ⟨k,by omega,by omega⟩

noncomputable def word (C : Circuit m A B Q L T sp mask P batch)
    (h : Nat) (bp : 0<B) (i : Nat) :=
  let k := Classical.choose (locate C bp i)
  label m A h B T sp P k (i-batch k)

theorem apply_word (C : Circuit m A B Q L T sp mask P batch)
    (h : Nat) (bp : 0<B) (k j : Nat) (lt : j < B+(sp k).toNat) :
    word C h bp (batch k+j) = label m A h B T sp P k j := by
  let i := batch k+j
  let a := Classical.choose (locate C bp i)
  have e : batch a ≤ i ∧ i < batch (a+1) := Classical.choose_spec (locate C bp i)
  have eq : a=k := by
    by_cases less : a<k
    · have := mono C (show a+1≤k from less)
      omega
    by_cases more : k<a
    · have := mono C (show k+1≤a from more)
      rw [C.step] at this
      omega
    omega
  change label m A h B T sp P a (i-batch a) = _
  rw [eq,show i-batch k=j by omega]

theorem periodic (C : Circuit m A B Q L T sp mask P batch)
    (ht : 0<T) (h : Nat) (bp : 0<B) (i : Nat) :
    word C h bp (i+L) = word C h bp i := by
  obtain ⟨k,lo,hi⟩ := locate C bp i
  rw [C.step] at hi
  let j := i-batch k
  have lt : j < B+(sp k).toNat := by omega
  have eq : i+L = batch (k+8*T)+j := by rw [C.per];omega
  rw [eq,show i = batch k+j by omega,
    apply_word C h bp _ _ (by rw [C.sper];exact lt),apply_word C h bp _ _ lt]
  unfold label
  rw [show k+8*T+8*T-1=k+8*T-1+8*T by omega,C.sper,C.pper,C.pper]

theorem bounded (C : Circuit m A B Q L T sp mask P batch) (sh : Grid.Shape m A h)
    (bp : 0<B) (i : Nat) : word C h bp i ≤ A := by
  unfold word label
  simp only
  split
  · exact C.bound _ _ (spin_bound sh (by omega))
  split
  · exact C.bound _ _ (spin_bound sh (by omega))
  · exact C.bound _ _ (Nat.min_le_left _ _)

theorem normal (C : Circuit m A B Q L T sp mask P batch)
    (h : Nat) (bp : 0<B) (k j : Nat) (lt : j<B)
    (ok : sp (k+8*T-1)=false ∨ seamLen m A≤j) :
    word C h bp (batch k+j) = P k (slot A h (j/A) (A-1-j%A)) := by
  rw [apply_word _ _ _ _ _ (by omega),label,ite_eq_right (by omega),ite_eq_right]
  rintro ⟨on,early⟩
  simp [on,Nat.not_le.mpr early] at ok

theorem first_row (sh : Grid.Shape m A h) (j : Nat) (hj : j<A) :
    slot A h (j/A) (A-1-j%A) = A-1-j := by
  have := sh.left
  rw [Nat.div_eq_of_lt hj,Nat.mod_eq_of_lt hj,slot,Grid.slot]
  simp only [Nat.mul_zero,Nat.add_zero,Nat.mod_eq_of_lt (by omega : A-1-j<2*h),
    ite_self,Nat.min_eq_right (by omega : A-1-j≤A)]

theorem overlap (sh : Grid.Shape m A h) (C : Circuit m A B Q L T sp mask P batch)
    (gs : Schedule m A Q specialII w mask) (large : A<B) (bp : 0<B)
    (k x : Nat) (hx : x<A) :
    word C h bp (batch k+B+(A-1-x)) = P k (if mask k (x/6) then spin m x else x) := by
  have prior : k+1+8*T-1=k+8*T := by omega
  cases e : sp k with
  | false =>
    have start : batch (k+1)=batch k+B := by simp [C.step,e]
    rw [← start,normal _ _ _ _ _ (by omega) (.inl (by rw [prior,C.sper,e])),
      first_row sh _ (by omega),show A-1-(A-1-x)=x by omega,C.ordinary k x e]
  | true =>
    have on := gs.last k (C.rare k e)
    rw [on,ite_eq_left rfl]
    by_cases front : x=A-1
    · rw [front,Nat.sub_self,Nat.add_zero,apply_word C h bp _ _
        (by simp [e]),label,ite_eq_left rfl]
    let j := A-1-x-1
    have start : batch (k+1)=batch k+B+1 := by simp [C.step,e]
    rw [show batch k+B+(A-1-x)=batch (k+1)+j by omega]
    by_cases early : j<seamLen m A
    · rw [apply_word C h bp _ _ (by omega),label,ite_eq_right (by omega),
        prior,C.sper,e,ite_eq_left ⟨rfl,early⟩,C.pper,show A-1-(j+1)=x by omega]
    rw [normal C h bp _ _ (by omega) (.inr (by omega)),first_row sh _ (by omega),
        C.extra _ _ e,show A-1-j=x+1 by omega,
        seamPerm_mid _ _ _ (by omega) (by omega),Nat.add_sub_cancel]

end Reading

theorem words (sh : Grid.Shape m A h) (hb : B=A*h) (ht : 0<T)
    (C : Circuit m A B Q L T sp mask P batch)
    (gs : Schedule m A Q specialII w mask) :
    ∃ W : Nat → Nat, (∀ i, W (i+L)=W i) ∧ (∀ i, W i≤A) ∧
      (∀ k j, j<B → (sp (k+8*T-1)=false ∨ seamLen m A≤j) →
        W (batch k+j) = P k (slot A h (j/A) (A-1-j%A))) ∧
      (∀ k x, x<A → W (batch k+B+(A-1-x)) =
        P k (if mask k (x/6) then spin m x else x)) := by
  have := sh.left
  have := sh.min
  have := sh.low
  have large : A<B := by
    have := Nat.mul_le_mul_left A (show 2≤h by omega)
    rw [Nat.mul_two,←hb] at this
    omega
  have bp : 0<B := by omega
  exact ⟨_,Reading.periodic C ht h bp,Reading.bounded C sh bp,Reading.normal C h bp,
    Reading.overlap sh C gs large bp⟩

end IGrid
