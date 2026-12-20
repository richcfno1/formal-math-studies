import Tiles
namespace OddGrids

def rm (r s w h : ℤ) (a c : Mask) (t : ℤ) : Prop :=
  (t<r ∧ a t) ∨ (r+s ≤ t ∧ t<w+s) ∨ (w+h-1-r<t ∧ c (w+h-1-t))
def bm (s k : ℤ) (b : Mask) (t : ℤ) : Prop :=
  (t<s ∧ b t) ∨ (s ≤ t ∧ t<s+k)

def redBand (r s w h : ℤ) (a c : Mask) : Field := fun x y =>
  ⟨x<r ∨ s ≤ y, rm r s w h a c (x+y),rm r s w h a c (x+y+1)⟩
def blueBand (s k : ℤ) (b : Mask) : Field := fun x y =>
  ⟨x<s+k ∧ (k ≤ x ∨ y<s), bm s k b (x+y),bm s k b (x+y+1)⟩

def rise (r d : ℤ) (a : Mask) : Mask := fun t => t+d<r ∧ a (t+d)
def slide (k : ℤ) (c : Mask) : Mask := fun t => c (k+t)
def joinR (r s k l : ℤ) (a c : Mask) (f : Field) : Field := fun x y =>
  if x<r+s ∧ s+k ≤ y then f x (y-(s+k)) else redBand r s (r+s+k) (r+s+l) a c x y
def joinB (s k : ℤ) (b : Mask) (g : Field) : Field := fun x y =>
  if k ≤ x ∧ s+k ≤ y then g (x-k) (y-(s+k)) else blueBand s k b x y

variable {r s k l w h : ℤ} {a b c : Mask}

theorem bandLegal (_hr : k ≤ r) (_hs : 0 < s) (hk : 0 < k) (_hl : s ≤ l)
    (x y : ℤ) (_hx : 0 ≤ x) (_hX : x<r+s+k) (_hy : 0 ≤ y) (_hY : y<r+s+l)
    (out : ¬(x<r+s ∧ s+k ≤ y)) :
    Legal (redBand r s (r+s+k) (r+s+l) a c x y) (blueBand s k b (r+s+k-1-x) y) := by
  simp only [Legal,redBand,blueBand,rm,bm,Node.hi,Node.ho,Node.up,Node.dn]
  grind

theorem bandRowR (_hr : k ≤ r) (hs : 0 < s) (hk : 0 < k) (hl : s ≤ l)
    (x y : ℤ) (_hx : 0 ≤ x) (_hX : x+1<r+s+k) (hy : 0 ≤ y) (_hY : y<r+s+l) :
    (redBand r s (r+s+k) (r+s+l) a c x y).hi ↔
    (redBand r s (r+s+k) (r+s+l) a c (x+1) y).ho := by
  simp only [redBand,rm,Node.hi,Node.ho]
  grind

theorem bandColR (_hr : k ≤ r) (_hs : 0 < s) (_hk : 0 < k) (_hl : s ≤ l)
    (x y : ℤ) (_hx : 0 ≤ x) (hX : x<r+s+k) (_hy : 0 ≤ y) (_hY : y+1<r+s+l) :
    (redBand r s (r+s+k) (r+s+l) a c x y).up ↔
    (redBand r s (r+s+k) (r+s+l) a c x (y+1)).dn := by
  simp only [redBand,rm,Node.up,Node.dn]
  grind

theorem bandRowB (_hs : 0 < s) (hk : 0 < k) (x y : ℤ) (_hx : 0 ≤ x) (hy : 0 ≤ y) :
    (blueBand s k b x y).hi ↔ (blueBand s k b (x+1) y).ho := by
  simp only [blueBand,bm,Node.hi,Node.ho]
  grind

theorem bandColB (_hs : 0 < s) (_hk : 0 < k) (x y : ℤ) (hx : 0 ≤ x) (_hy : 0 ≤ y) :
    (blueBand s k b x y).up ↔ (blueBand s k b x (y+1)).dn := by
  simp only [blueBand,bm,Node.up,Node.dn]
  grind

end OddGrids
