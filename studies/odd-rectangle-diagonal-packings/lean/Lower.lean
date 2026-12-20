import Rows
import Recursion
import Upper
open Finset
namespace OddGrids

def Braided (w h p : ℤ) (S : Finset Segment) : Prop :=
  Selection w h S ∧ (∀ e ∈ S, free e) ∧
  (∀ y, 0 ≤ y → y<h → rowCount S (2*y)=2*w-p) ∧
  (∀ y, 0 < y → y<h → rowCount S (2*y-1)=p) ∧
  ∃ r s H f g z, 0 ≤ r ∧ 0 ≤ s ∧ p=r+s ∧ h ≤ H ∧
    Weave w H (normal r shut) (normal s shut) (normal r shut) (loose z) f g ∧
    S = picture w h r s f g

theorem realize {r s k l h : ℤ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hk : 0 ≤ k)
    (hw : 0<r+s+k) (hh : 0<h) (hH : h ≤ r+s+l) (p : Possible r s k l) :
    ∃ S, Braided (r+s+k) h (r+s) S ∧ (S.card : ℤ)=2*(r+s+k)*h-(r+s) := by
  obtain ⟨z,_,f,g,u⟩ := p shut shut shut
  refine ⟨picture _ h _ _ f g,
    ⟨choose u hH,fun _ e => (pictureStep u hH e).2,?_,?_,r,s,r+s+l,f,g,z,
      hr,hs,rfl,hH,u,rfl⟩,pictureCount hr hs (by omega) hh f g⟩
  · intro y hy hY
    have r1 := scores hr (by omega) hw hH u.red (by simp [normal,shut]) hy hY
    have b1 := scores hs (by omega) hw hH u.blue (by simp [loose,shut]) hy hY
    rw [rowSum,r1.1,b1.1]; omega
  · intro y hy hY
    have r1 := scores hr (by omega) hw hH u.red (by simp [normal,shut]) hy.le hY
    have b1 := scores hs (by omega) hw hH u.blue (by simp [loose,shut]) hy.le hY
    rw [rowSum,r1.2 hy,b1.2 hy]

theorem longEnough {r s k l : ℤ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hk : 0<k) (_hl : 0 ≤ l)
    (area : k*l ≤ r*s) : ∃ t, l ≤ t ∧ Possible r s k t := by
  have h := Int.emod_nonneg (r*s) hk.ne'
  have a := Int.emod_lt_of_pos (r*s) hk
  have b := Int.emod_add_mul_ediv (r*s) k
  refine ⟨r*s/k,?_,possible hr hs hk.le (Int.ediv_nonneg (mul_nonneg hr hs) hk.le) (by omega) (.inl (by omega))⟩
  by_contra! z
  have q : r*s/k+1 ≤ l := by omega
  have u := mul_le_mul_of_nonneg_left q hk.le
  rw [mul_add,mul_one] at u
  omega

theorem splitWidth (p : ℤ) (hp : 0 ≤ p) :
    ∃ r s : ℤ, 0 ≤ r ∧ 0 ≤ s ∧ p=r+s ∧ p^2 ≤ 4*(r*s)+1 := by
  refine ⟨p/2,p-p/2,by omega,by omega,by omega,?_⟩
  rcases show p=2*(p/2) ∨ p=2*(p/2)+1 by omega with h|h
  · have := congrArg (fun t : ℤ => (t-2*(p/2))^2) h
    nlinarith
  · have := congrArg (fun t : ℤ => (t-2*(p/2))^2) h
    nlinarith

theorem construct {w h p : ℤ} (hw : 0 < w) (hh : 0 < h)
    (hp : 0 ≤ p) (hpw : p ≤ w) (hph : p ≤ h) (fits : Fits w h p) :
    ∃ S, Braided w h p S ∧ (S.card : ℤ)=2*w*h-p := by
  by_cases eq : p=w
  · have e := realize (r:=w) (s:=0) (k:=0) (l:=h-w) hw.le le_rfl le_rfl
      (by omega) hh (by omega) (baseRed hw.le le_rfl (by omega) (.inl rfl))
    simpa [eq] using e
  obtain ⟨r,s,hr,hs,e,hsq⟩ := splitWidth p hp
  have ha : (w-p)*(h-p) ≤ r*s := by
    unfold Fits at fits
    rw [mul_assoc] at fits
    omega
  obtain ⟨t,ht,u⟩ := longEnough hr hs (by omega) (by omega) ha
  have v := realize hr hs (by omega) (by omega) hh (by omega) u
  rw [← e,show p+(w-p)=w by omega] at v
  exact v

end OddGrids
