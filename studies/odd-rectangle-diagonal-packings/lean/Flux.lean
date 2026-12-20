import Picture
open Finset
namespace OddGrids
open scoped Classical
noncomputable section

def bit (p : Prop) : ℤ := if p then 1 else 0

theorem tally (w : ℤ) (hw : 0 < w) (f g : ℤ → ℤ) (h0 : f 0=0) (h1 : g (w-1)=0)
    (eq : ∀ i, 0 ≤ i → i+1<w → f (1+i)=g i) :
    ∑ i ∈ Ico 0 w, f i = ∑ i ∈ Ico 0 w, g i := by
  have a : Ico 0 w = insert 0 (Ico 1 w) := by ext; simp; omega
  have b : Ico 0 w = insert (w-1) (Ico 0 (w-1)) := by ext; simp; omega
  have t := sum_Ico_add f 0 (w-1) 1
  simp at t
  conv_lhs => rw [a,sum_insert (by simp),h0,zero_add]
  conv_rhs => rw [b,sum_insert (by simp),h1,zero_add]
  rw [← t]
  apply sum_congr rfl
  intro i hi
  rw [mem_Ico] at hi
  exact eq i hi.1 (by omega)

def flux (f : Field) (w y : ℤ) := ∑ x ∈ Ico 0 w, bit (f x y).dn

variable {w H r : ℤ} {f : Field} {v : Port}

theorem advanceFlux (hw : 0<w) (L : Lines w H f (normal r shut) v) (hv : ∀ i, ¬v.side i)
    (y : ℤ) (hy : 0 ≤ y) (hY : y+1 < H) : flux f w (y+1) = flux f w y := by
  have t := tally w hw (fun i => bit (f i y).ho) (fun i => bit (f i y).hi)
    (by simp [bit,L.left _ hy (by omega),normal,shut])
    (by simp [bit,L.right _ hy (by omega),hv])
    (by intro i hi hI; rw [add_comm, L.row i y hi hI hy (by omega)])
  unfold flux
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  trans ∑ i ∈ Ico 0 w, (bit (f i y).ho - bit (f i y).hi)
  · apply sum_congr rfl
    intro i hi
    rw [mem_Ico] at hi
    rw [← L.col i y hi.1 hi.2 hy hY]
    simp only [Node.ho,Node.hi,Node.up,Node.dn,bit]
    split_ifs <;> grind
  rw [sum_sub_distrib,t,sub_self]

theorem flow (hr : 0 ≤ r) (hrw : r ≤ w) (hw : 0<w)
    (L : Lines w H f (normal r shut) v) (hv : ∀ i, ¬v.side i)
    (y : ℤ) (hy : 0 ≤ y) (hY : y < H) : flux f w y = r := by
  lift y to ℕ using hy
  induction y with
  | zero =>
    rw [Nat.cast_zero] at *
    have b : flux f w 0 = ∑ x ∈ Ico 0 w, (if x<r then (1:ℤ) else 0) := by
      apply sum_congr rfl
      intro i hi
      rw [mem_Ico] at hi
      simp [bit,L.bottom i hi.1 hi.2,normal,shut]
    have a : {i ∈ Ico 0 w | i<r} = Ico 0 r := by ext; simp; omega
    rw [b,sum_boole,a,Int.card_Ico,sub_zero, Int.toNat_of_nonneg hr]
  | succ n ih =>
    rw [Nat.cast_succ] at *
    rw [advanceFlux hw L hv _ (by omega) hY,ih (by omega)]

end
end OddGrids
