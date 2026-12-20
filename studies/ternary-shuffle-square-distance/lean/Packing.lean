import Sparse
namespace Twins
open Finset
variable {k n m r L : ℕ} {s t : Finset ℕ} {a b : ℕ → ℕ}

def bits (n : ℕ) (s : Finset ℕ) (i : Fin n) := decide (i.val∈s)

theorem bits_eq (hs : s ⊆ range n) (ht : t ⊆ range n) (e : bits n s = bits n t) : s=t := by
  ext i
  by_cases g : i<n
  · have h := congrFun e ⟨i,g⟩
    simpa [bits] using h
  · have h : i∉range n := by simpa using g
    exact iff_of_false (fun d => h (hs d)) (fun d => h (ht d))

def shifted (k : ℕ) (a : ℕ → ℕ) := univ.image (fun i : Fin k => a i.val + i.val)

theorem shifted_sub (kr : k≤r) (q : ∀ i, i<k → a i<r) : shifted k a ⊆ range (2*r) := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  have := q _ i.isLt
  apply mem_range.mpr
  omega

theorem shifted_mono (q : ∀ i j, i≤j → j<k → a i ≤ a j) :
    StrictMono (fun i : Fin k => a i.val + i.val) := by
  intro i j h
  have g := q _ _ h.le j.isLt
  exact Nat.add_lt_add_of_le_of_lt g h

theorem shifted_card (q : ∀ i j, i≤j → j<k → a i ≤ a j) :
    (shifted k a).card=k := by
  rw [shifted,card_image_of_injective _ (shifted_mono q).injective,card_univ,Fintype.card_fin]

theorem shifted_eq (q : ∀ i j, i≤j → j<k → a i ≤ a j)
    (q' : ∀ i j, i≤j → j<m → b i ≤ b j) (e : shifted k a = shifted m b) :
    k = m ∧ ∀ i, i<k → a i=b i := by
  have f := congrArg card e
  rw [shifted_card q,shifted_card q'] at f
  subst m
  have d := ordered_eq (shifted_mono q) (shifted_mono q') (by
    intro i
    have h : a i.val + i.val ∈ shifted k a := mem_image_of_mem _ (mem_univ i)
    rw [e] at h
    obtain ⟨j,_,g⟩ := mem_image.mp h
    exact ⟨j,g⟩)
  exact ⟨rfl,fun i hi => Nat.add_right_cancel (congrFun d ⟨i,hi⟩)⟩

/-- Pack the entries indexed by s in increasing order. -/
noncomputable def packed (L : ℕ) (s : Finset ℕ) (a : ℕ → ℕ) (pos : 0<m) (i : Fin L) : Fin m :=
  if h : i.val < s.card then
    ⟨a (s.orderEmbOfFin rfl ⟨i.val,h⟩) % m, Nat.mod_lt _ pos⟩ else ⟨0,pos⟩

theorem packed_eq (d : s.card ≤ L) (q : ∀ i ∈ s, a i < m)
    (q' : ∀ i ∈ s, b i < m) {pos : 0<m} (e : packed L s a pos = packed L s b pos) :
    ∀ i ∈ s, a i=b i := by
  intro i h
  have hi : i ∈ Set.range (s.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact h
  obtain ⟨j,rfl⟩ := hi
  have t := congrArg Fin.val (congrFun e ⟨j.val,by omega⟩)
  simp only [packed,j.isLt,dite_eq_left] at t
  rw [Nat.mod_eq_of_lt (q _ h),Nat.mod_eq_of_lt (q' _ h)] at t
  exact t

end Twins
