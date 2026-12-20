import Anchor
namespace Minimum.Profile

variable {n k : ℕ} (P : Profile n k)

theorem rareTick (e q : P.rare) : tick e q = tick e.val q.val := by
  simp [tick]

theorem opposed (e q : P.rare) (t s : ℕ) (ne : e≠q)
    (pt : 0<t) (ht : t≤k) (ps : 0<s) (hs : s≤k)
    (h : t*P.M e e>s*P.M q e+1) : s*P.M q q≤t*P.M e q+1 := by
  have f : e.val≠q.val := fun a => ne (Subtype.ext a)
  have a := P.cmp (i:=e.val) (j:=q.val) e.val pt ht ps hs (by simpa [tick,f.symm])
  have g := P.compare q e q s t ps hs pt ht a.le
  simpa [tick,f] using g

namespace Anchor
variable {P} (A : Anchor P)

theorem lower (e q : P.rare) (t s : ℕ) (pt : 0<t) (ht : t≤k) (ps : 0<s) (hs : s≤k)
    (h : s*P.B<t*P.M e A.r) : s*P.y q + tick e q≤t*P.M e q := by
  have ir : A.i≠A.r := fun g => (Nat.ne_of_lt A.ir) (congrArg _ g)
  have a := P.cmp (i:=e.val) (j:=A.i) A.r pt ht ps hs
    (by simpa [tick,ir,P.notgood e A.rg,A.exact_r])
  have g := P.compare A.i e q s t ps hs pt ht a.le
  simpa [A.exact_q,tick,Ne.symm (P.notgood q A.ig)] using g

theorem upper (e q : P.rare) (t s : ℕ) (pt : 0<t) (ht : t≤k) (ps : 0<s) (hs : s≤k)
    (h : t*P.M e A.r<s*k) : t*P.M e q≤s*P.y q + tick e q := by
  have a := P.cmp (j:=e.val) (i:=P.N) A.r ps hs pt ht
    (by simpa [tick,A.rN.symm,P.notgood e A.rg,A.yr])
  have g := P.compare e P.N q t s pt ht ps hs a.le
  simpa [tick,Ne.symm (P.rareN q)] using g

theorem zeroCase (e q : P.rare) (ne : e≠q)
    (z : P.M e A.r=0) (u : P.M q A.r≠0) : k*P.M e e≤P.M q e+1 := by
  have f : e.val≠q.val := fun a => ne (Subtype.ext a)
  have a := P.cmp (i:=q.val) (j:=e.val) A.r (t:=1) (s:=k) (by decide) P.kp P.kp le_rfl
    (by simp [tick,P.notgood e A.rg,P.notgood q A.rg,z,Nat.pos_of_ne_zero u])
  have g := P.compare e q e k 1 P.kp le_rfl (by decide) P.kp a.le
  simpa [tick,f.symm] using g

theorem lastCase (h : P.y P.N=P.B) (e : P.rare)
    (p : 0<P.M e A.r) (w : P.M e A.r<P.B) (q : P.rare) :
    k*P.M e q ≤ P.M e A.r * P.y q + tick e q := by
  have gap := P.gap
  have a := P.cmp (j:=e.val) (i:=P.N) A.r (t:=P.M e A.r) (s:=P.B)
    p (by omega) P.bp (by omega) (by
      simp [tick,A.rN.symm,P.notgood e A.rg,A.yr]
      nlinarith)
  have g := P.compare e P.N P.N P.B (P.M e A.r) P.bp (by omega) p (by omega) a.le
  change P.M P.N P.N=P.B at h
  simp [tick,P.rareN e,h] at g
  have d : P.M e P.N < P.M e A.r := by
    by_contra hn
    have r := Nat.mul_le_mul_left P.B (show P.M e A.r ≤ P.M e P.N by omega)
    linarith
  have b := P.cmp (i:=P.N) (j:=e.val) P.N (s:=k) (t:=P.M e A.r)
    p (by omega) P.kp le_rfl (by
      simp [tick,P.rareN e,h]
      have u := Nat.mul_le_mul_left k (show P.M e P.N+1≤P.M e A.r from d)
      have r := congrArg (P.M e A.r * ·) gap
      linarith)
  have f := P.compare e P.N q k (P.M e A.r) P.kp le_rfl p (by omega) b.le
  simpa [tick,Ne.symm (P.rareN q)] using f

def projection (A : Anchor P) : Sheet P.rare where
  k := k
  B := P.B
  tau := P.y P.N
  size := P.size
  gap := P.gap
  terminal := A.terminal
  M e q := P.M e q
  b e := P.M e A.r
  y e := P.y e
  high e := by have := P.gap;have := P.low e;omega
  limit := A.small_b
  pos e := P.pos e
  mono e q := P.mono (P.last e) q
  lower := A.lower
  upper := A.upper
  cross := P.opposed
  det := P.determinant
  zeroCase := A.zeroCase
  lastCase := A.lastCase

end Anchor
end Minimum.Profile
