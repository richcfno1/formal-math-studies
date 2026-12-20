import Bridge

/-! Entrywise comparison and exact counting of each kind of ordered pair. -/
namespace Broom
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V]
variable {W : Type} [Fintype W] {G : Graph V}

def J (G : Graph V) (x y : V) := max (H G x y) (H G y x)
def HT (G : Graph V) := (∑ x, ∑ y, J G x y)/2

def diff (G : Graph V) (o : V) (x y : Join V W) :=
  J (graft G o W true) x y - J (graft G o W false) x y

theorem raw (G : Graph V) (o : V) (x y : Join V W) :
    diff G o x y = max (K G o W true x y) (K G o W true y x) -
      max (K G o W false x y) (K G o W false y x) := rfl

theorem flip (G : Graph V) (o : V) (x y : Join V W) :
    diff G o x y = diff G o y x := by rw [raw,raw,max_comm,max_comm (K G o W false x y)]

theorem max_gain {a b c d u : ℝ} (p : u ≤ c-a) (q : u ≤ d-b) :
    u ≤ max c d - max a b := by
  rw [le_sub_iff_add_le,add_max]
  exact max_le ((le_sub_iff_add_le.mp p).trans (le_max_left _ _))
    ((le_sub_iff_add_le.mp q).trans (le_max_right _ _))

theorem d_CC (h : Connected G) (o x y : V) (W : Type) [Fintype W] :
    diff G o (C x : Join V W) (C y) = 0 := by
  rw [raw,unchanged h,unchanged h,sub_self]

theorem d_CD (h : Connected G) (o x : V) (W : Type) [Fintype W] :
    -(2*amp W) ≤ diff G o (C x : Join V W) D := by
  rw [raw,towards_D h,towards_D h,inward h,inward h,unchanged h]
  simp only [↓reduceIte,Bool.false_eq_true,R,amp]
  apply max_gain
  · linarith
  · have : 0 ≤ (Fintype.card W:ℝ) := by positivity
    linarith

theorem d_CL (h : Connected G) (g : 2 ≤ mass G) (w : 1 ≤ amp W)
    (o x : V) (i : W) : 3 ≤ diff G o (C x) (L i) := by
  rw [raw,towards_L h,towards_L h,from_L h,from_L h]
  simp only [↓reduceIte,Bool.false_eq_true]
  apply max_gain <;> linarith

theorem d_DL (h : Connected G) (o : V) (i : W) :
    -1 ≤ diff G o D (L i) := by
  rw [raw,(outbound_L h o i).2.1,leaf h i (by simp [L,D]),leaf h i (by simp [L,D])]
  have r := pivot (o:=o) (b:=false) h (show D ≠ (L i : Join V W) by simp [D,L])
  simp [(outbound_L h o i).1] at r
  simp [(outbound_D h o W false)]
  rw [show K G o W false D (L i) = 1 + R G W by linarith]
  constructor <;> linarith [le_max_left (R G W) (1:ℝ)]

theorem d_LL (h : Connected G) (o : V) (i j : W) :
    diff G o (L i) (L j) = 0 := by
  rw [raw,leaves h,leaves h,leaves h,leaves h,sub_self]

theorem d_DD (G : Graph V) (o : V) (W : Type) [Fintype W] :
    diff G o (D : Join V W) D = 0 := by simp [raw]

theorem block_sum (h : Connected G) (o : V) (W : Type) [Fintype W] :
    HT (graft G o W true) - HT (graft G o W false) =
      (∑ x, diff G o (C x : Join V W) D) + (∑ x, ∑ i : W, diff G o (C x) (L i)) +
      (∑ i : W, diff G o D (L i)) := by
  rw [HT,HT,← sub_div,← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  change (∑ x : Join V W, ∑ y, diff G o x y)/2 = _
  simp only [Fintype.sum_sum_type,Fintype.sum_option]
  simp only [d_LL h,d_CC h,d_DD,sum_const_zero,
    flip G o D (C _),flip G o (L _) (C _),flip G o (L _) D]
  simp only [sum_add_distrib,sum_const_zero]
  rw [sum_comm (f:=fun (i : W) (x : V) => diff G o (C x) (L i))]
  ring

theorem gain (h : Connected G) (size : 2 ≤ Fintype.card V)
    (o : V) (W : Type) [Fintype W] (w : 1 ≤ Fintype.card W) :
    (amp V-1)*amp W ≤ HT (graft G o W true) - HT (graft G o W false) := by
  have w' : 1 ≤ amp W := by unfold amp;exact_mod_cast w
  have p := sum_le_sum (s:=univ) (fun x _ => d_CD h o x W)
  have q := sum_le_sum (s:=univ) (fun (x:V) _ =>
    sum_le_sum (s:=univ) (fun (i:W) _ => d_CL h (mass_lower h size) w' o x i))
  have r := sum_le_sum (s:=univ) (fun (i:W) _ => d_DL h o i)
  simp only [sum_const,nsmul_eq_mul,card_univ] at p q r
  rw [block_sum h]
  unfold amp at *
  linarith

end
end Broom
