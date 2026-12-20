import Orders
open Finset Polynomial
noncomputable section
namespace Barry
variable {R : Type*} [Field R]

open Matrix
variable (a b : R)

theorem zeroBlock (h : a*(a+2*b)=0) (d : ℕ) (hd : a≠0 → d=1)
    (n : ℕ) (i j : Fin (n+1)) (hj : j.val+(n+d)/2<n) :
    shifted a b (-(2*a)) n i j = 0 := by
  obtain ⟨p,q,hp,hq,_,q0⟩ := pair a b h (i.val/2)
  rcases (show i.val=2*(i.val/2) ∨ i.val=2*(i.val/2)+1 by omega) with hi|hi
  · rw [←hi] at hp
    rw [entryOrder _ _ h j hp,ite_eq_right (by omega)]
  · rw [←hi] at hq
    rw [entryOrder _ _ h j hq]
    split
    · have ha : a=0 := by by_contra he; have := hd he; omega
      rw [show j.val-(n-i.val+i.val/2)=0 by omega,q0,ha,zero_mul,neg_zero,mul_zero]
    · rfl

theorem pivot (h : a*(a+2*b)=0) (hb : b ≠ 0) {n t k : ℕ} (i : Fin (n+1))
    (ht : t+k=i.val) (p : R[X]) (e : W a b i.val = X^k*p) (hp : p.coeff 0 ≠ 0) :
    (∀ j : Fin (n+1), j.val+t<n → shifted a b (-(2*a)) n i j=0) ∧
    shifted a b (-(2*a)) n i ⟨n-t,by omega⟩ ≠ 0 := by
  constructor
  · intro j hj
    rw [entryOrder _ _ h j e,ite_eq_right (by omega)]
  · rw [entryOrder _ _ h _ e]
    simp only [show n-i.val+k=n-t by omega, le_refl,↓reduceIte,Nat.sub_self]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hb)) hp

theorem zeroRank (hb : b≠0) (n : ℕ) : (D 0 b n).rank = n/2+1 := by
  have h : (0:R)*(0+2*b)=0 := zero_mul _
  rw [sameRank 0 b (-(2*0))]
  apply flagRank _ (by omega) (zeroBlock _ _ h 0 (by simp) n)
  intro t ht
  obtain ⟨p,_,hp,_,p0,_⟩ := pair _ _ h t
  refine ⟨⟨2*t,by omega⟩,pivot _ _ h hb _ (k:=t) (by simp [two_mul]) _ hp ?_⟩
  rw [p0 rfl]
  exact pow_ne_zero _ hb

theorem doubleRank (ha : a≠0) (he : a+2*b=0) (n : ℕ) :
    (D a b n).rank = (n+1)/2+1 := by
  have h : a*(a+2*b)=0 := by rw [he,mul_zero]
  have hb : b≠0 := by rintro rfl; simp [ha] at he
  rw [sameRank a b (-(2*a))]
  apply flagRank _ (by omega) (zeroBlock _ _ h 1 (by simp) n)
  intro t ht
  cases t with
  | zero =>
    refine ⟨⟨0,by omega⟩,pivot _ _ h hb _ (k:=0) (t:=0) (by rfl) 1 ?_ ?_⟩
    · simp [W,row,P]
    · simp
  | succ t =>
    obtain ⟨_,q,_,hq,_,q0⟩ := pair _ _ h t
    refine ⟨⟨2*t+1,by omega⟩,pivot _ _ h hb _ (k:=t) (by simp;omega) q hq ?_⟩
    rw [q0]
    exact neg_ne_zero.mpr (mul_ne_zero ha (pow_ne_zero _ hb))

end Barry
