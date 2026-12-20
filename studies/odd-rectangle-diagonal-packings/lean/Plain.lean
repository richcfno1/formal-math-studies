import Tiles
namespace OddGrids

def off : Field := fun _ _ => ⟨False,False,False⟩

theorem idle {w h : ℤ} {a b : Port}
    (ha : ∀ i ≥ 0, ¬a.side i ∧ ¬a.cap i)
    (hb : ∀ i ≥ 0, ¬b.side i ∧ ¬b.cap i) : Lines w h off a b := by
  simp only [lines_iff,off,Node.hi,Node.ho,Node.dn,Node.up,false_and,iff_self, false_iff]
  exact ⟨by simp,by simp,fun i hi _ => (ha i hi).1,fun i hi _ => (ha i hi).2,
    fun i _ hi => (hb _ (by omega)).1,fun i _ hi => (hb _ (by omega)).2⟩

def mode (w h r : ℤ) (a c : Mask) (i : ℤ) : Prop :=
  (i < r ∧ a i) ∨ (r ≤ i ∧ i ≤ w+h-1-r ∧ w > r) ∨
  (w+h-1-r < i ∧ c (w+h-1-i))

def plain (w h r : ℤ) (a c : Mask) : Field := fun x y =>
  ⟨True, mode w h r a c (x+y), mode w h r a c (x+y+1)⟩

theorem simple {w h r : ℤ} (hw : r ≤ w) (hh : r ≤ h)
    (hb : w = r ∨ h = r) (a c : Mask) :
    Lines w h (plain w h r a c) (normal r a) (normal r c) := by
  simp only [lines_iff,plain,Node.hi,Node.ho,Node.dn,Node.up,true_and,normal]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intros; rw [show ∀ x y : ℤ, x+1+y=x+y+1 by intros; omega]
  · intros; rw [add_assoc]
  · unfold mode
    grind
  · unfold mode
    grind
  · unfold mode
    grind
  · unfold mode
    grind

theorem baseRed {r k l : ℤ} (_hr : 0 ≤ r) (hk : 0 ≤ k) (hl : 0 ≤ l) (h : k=0 ∨ l=0) :
    Possible r 0 k l := by
  intro a b c
  refine ⟨shut, by simp [Stops,shut], plain (r+0+k) (r+0+l) r a c,off,
    simple (by omega) (by omega) (by omega) _ _,idle ?_ ?_,?_⟩
  · simp [normal]; grind
  · simp [loose,shut]
  · simp [Legal,off,plain,Node.hi,Node.ho,Node.dn,Node.up]

theorem baseBlue {s k l : ℤ} (_hs : 0 ≤ s) (hk : 0 ≤ k) (hl : 0 ≤ l) (h : k=0 ∨ l=0) :
    Possible 0 s k l := by
  intro a b c
  refine ⟨fun i => i<s,?_,off,plain (0+s+k) (0+s+l) s b shut,idle ?_ ?_,?_,?_⟩
  · rcases h with h|h <;> simp [h, Stops,hk]
  · simp [normal]; grind
  · simp [normal]; grind
  · have u := simple (w:=0+s+k) (h:=0+s+l) (r:=s) (by omega) (by omega) (by omega) b shut
    have e : (normal s shut) = loose (fun i => i<s) := by unfold normal loose; unfold shut; simp
    rwa [e] at u
  · simp [Legal,off,plain,Node.hi,Node.ho,Node.dn,Node.up]

end OddGrids
