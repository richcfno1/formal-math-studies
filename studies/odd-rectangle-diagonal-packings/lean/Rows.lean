import Flux
open Finset
namespace OddGrids
open scoped Classical
noncomputable section

def weight (y : ℤ) (e : Segment) := bit ((cell e).2=y)
def total (w h y : ℤ) (f : Field) := ∑ p ∈ grid w h, weight y (draw f p)
def score (w h r y : ℤ) (f : Field) := ∑ p ∈ cut w h r, weight y (draw f p)

theorem evenCell (p : Point) (y : ℤ) (f : Field) :
    weight (2*y) (draw f p) = if p.2=y then 1 - bit (f p.1 y).dn else 0 := by
  simp only [weight,draw,cell,before,bit,Node.dn]
  split_ifs <;> grind

theorem oddCell (p : Point) (y : ℤ) (f : Field) :
    weight (2*y-1) (draw f p) = if p.2=y then bit (f p.1 y).dn else 0 := by
  simp only [weight,draw,cell,before,bit,Node.dn]
  split_ifs <;> grind

variable {w h H r y : ℤ} {f : Field} {v : Port}

theorem sliceSum (hw : 0 ≤ w) (hy : 0 ≤ y) (hY : y<h) (f : Field) :
    total w h (2*y) f = w-flux f w y ∧ total w h (2*y-1) f = flux f w y := by
  have inY : y ∈ Ico 0 h := mem_Ico.mpr ⟨hy,hY⟩
  simp only [total,grid,sum_product,evenCell,oddCell,sum_ite_eq',ite_eq_left inY,
    flux,sum_sub_distrib,sum_const,nsmul_eq_mul,Int.card_Ico,sub_zero,Int.toNat_of_nonneg hw,
    mul_one,and_self]

theorem scores (hr : 0 ≤ r) (hrw : r ≤ w) (hw : 0<w) (hh : h ≤ H)
    (L : Lines w H f (normal r shut) v) (hv : ∀ i, ¬v.side i) (hy : 0 ≤ y) (hY : y<h) :
    score w h r (2*y) f = w-r ∧ (0<y → score w h r (2*y-1) f = r) := by
  have a := sliceSum hw.le hy hY f
  rw [flow hr hrw hw L hv y hy (by omega)] at a
  have sub : grid r 1 ⊆ grid w h := by intro p; simp only [box]; omega
  have z (t : ℤ) (ht : 0 ≤ t) : score w h r t f = total w h t f := by
    have x := sum_sdiff (f:=fun p => weight t (draw f p)) sub
    have b : ∑ p ∈ grid r 1, weight t (draw f p) = 0 := by
      apply sum_eq_zero
      intro p hp
      rw [box] at hp
      have d : (f p.1 p.2).dn := by
        rw [show p.2=0 by omega,L.bottom _ hp.1.1 (by omega)]
        exact ⟨hp.1.2,by simp [shut]⟩
      have k := d.1
      have j := d.2
      simp [weight,bit,draw,cell,before,k,j]
      omega
    rw [b,add_zero] at x
    exact x
  exact ⟨(z _ (by omega)).trans a.1,fun hn => (z _ (by omega)).trans a.2⟩

def rowCount (E : Finset Segment) (i : ℤ) : ℤ :=
  (E.filter fun e => (cell e).2=i).card

theorem rowSum (w h r s y : ℤ) (f g : Field) :
    rowCount (picture w h r s f g) y = score w h r y f + score w h s y g := by
  have a : rowCount (picture w h r s f g) y =
      ∑ e ∈ picture w h r s f g, weight y e := by
    have u := sum_boole (R:=ℤ) (fun e => (cell e).2=y) (picture w h r s f g)
    rw [rowCount,← u]
    apply sum_congr rfl
    intro e _
    unfold weight bit
    split_ifs <;> rfl
  rw [a,picture,sum_union,sum_image,sum_image]
  · rfl
  · intro p _ q _ e
    exact targetDraw (unreflect.mp (congrArg Prod.snd e))
  · intro p _ q _ e
    exact targetDraw (congrArg Prod.snd e)
  · rw [disjoint_left]
    intro e h1 h2
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h1
    obtain ⟨q,hq,b⟩ := mem_image.mp h2
    exact (unlike (f:=f) (g:=g) (w:=w) (p:=p) (q:=q)).1 (congrArg Prod.fst b.symm)

end
end OddGrids
