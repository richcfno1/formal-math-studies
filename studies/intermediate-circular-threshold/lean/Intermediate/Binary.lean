import Intermediate.BinaryBody
import Intermediate.BinaryLower

/-!
# The intermediate circular repetition threshold on two letters

Cut an overlap-free body of length m−9 and attach a length-nine bridge whose
first seven letters have period three.  A long violation would either give
an overlap wholly in the body or copy the bridge marker into the body.
For short periods the residue certificates exclude all violations across
the join. The construction works for every m ≥ 512.
-/
namespace Intermediate.Binary

open Small.Binary

private def word (m : Nat) (z : Join) (f : Nat → Fin 2) (i : Nat) : Fin 2 :=
  if i%m < m-9 then f (i%m) else bit z.c (i%m-(m-9))

private theorem periodic (m : Nat) (z : Join) (f : Nat → Fin 2) (i : Nat) :
    word m z f (i+m) = word m z f i := by
  unfold word
  rw [Nat.add_mod_right]

private theorem first {m i : Nat} (z : Join) (f : Nat → Fin 2) (hi : i < m-9) :
    word m z f i = f i := by
  unfold word
  rw [Nat.mod_eq_of_lt (show i < m by omega),ite_eq_left hi]

private theorem bridge {m : Nat} (hm : 512 ≤ m) (z : Join) (f : Nat → Fin 2)
    (j : Nat) (hj : j < 9) : word m z f (m-9+j) = bit z.c j := by
  unfold word
  rw [Nat.mod_eq_of_lt (show m-9+j < m by omega),ite_eq_right (by omega),
    show m-9+j-(m-9)=j by omega]

private theorem join_eq {m : Nat} (hm : 512 ≤ m) (z : Join) (f : Nat → Fin 2)
    (start : ∀ j, j < 61 → f j = bit (tile 0) (z.a+j))
    (last : ∀ j, j < 61 → f (m-70+j) = bit (tile z.b) (z.s-61+j))
    (j : Nat) (hj : j < 131) : word m z f (m-70+j) = bit (window z) j := by
  by_cases a : j < 61
  · rw [first _ _ (by omega),last _ a,window_end _ _ a]
  by_cases b : j < 70
  · rw [show m-70+j=m-9+(j-61) by omega,bridge hm _ _ _ (by omega),
      ← window_bridge z (j-61) (by omega),show 61+(j-61)=j by omega]
  rw [show m-70+j=(j-70)+m by omega,periodic,first _ _ (by omega),
    start _ (by omega),← window_start z (j-70),show 70+(j-70)=j by omega]

private theorem no_marker {m : Nat} (hm : 512 ≤ m) {z : Join} (ready : Ready z (m%256))
    {f : Nat → Fin 2} (safe : Safe m f) (i : Nat)
    (marks : ∀ j, j < 7 → bit z.c j = f (i+j)) : False := by
  apply safe i 3 (by decide) (by omega)
  intro j hj
  rw [Nat.add_assoc i 3 j,← marks j (by omega),← marks (3+j) (by omega)]
  exact ready.2.2.2.2.1 ⟨j,by omega⟩

private theorem exclude {m : Nat} (hm : 512 ≤ m) {z : Join} (ready : Ready z (m%256))
    {f : Nat → Fin 2} (safe : Safe m f)
    (start : ∀ j, j < 61 → f j = bit (tile 0) (z.a+j))
    (last : ∀ j, j < 61 → f (m-70+j) = bit (tile z.b) (z.s-61+j))
    (i p : Nat) (hi : i < m) (hp : 0 < p) (fit : 7*p < 3*m)
    (he : ∀ j, j ≤ 4*p/3 → word m z f (i+j) = word m z f (i+p+j)) : False := by
  -- A whole overlap in the first body is already impossible.
  by_cases inside : i+2*p < m-9
  · apply safe i p hp (by omega)
    intro j hj
    have e := he j (by omega)
    rwa [first _ _ (by omega),first _ _ (by omega)] at e
  -- Short violations are contained in the certified neighbourhood.
  by_cases small : p ≤ 26
  · let k := i-(m-70)
    have base : m-70+k = i := by unfold k; omega
    have hk : k < 70 := by omega
    apply scan_sound ready.2.2.2.2.2 hp small hk
    intro j hj
    rw [← join_eq hm z f start last (k+j) (by omega),
      ← join_eq hm z f start last (k+p+j) (by omega),
      ← Nat.add_assoc,← Nat.add_assoc,← Nat.add_assoc,base]
    exact he j hj
  -- A long violation beginning inside the bridge gives a whole overlap
  -- in the following body by skipping at most nine comparisons.
  by_cases tail : m-9 ≤ i
  · apply safe 0 p hp (by omega)
    intro j hj
    have e := he (m-i+j) (by omega)
    rw [show i+(m-i+j) = (0+j)+m by omega,
      show i+p+(m-i+j) = (0+p+j)+m by omega,periodic,periodic,
      first _ _ (by omega),first _ _ (by omega)] at e
    exact e
  -- The marker occurs on the right or on the left of the comparison.
  by_cases right : i+p ≤ m-9
  · apply no_marker hm ready safe (m-9-p)
    intro j hj
    have e := he (m-9-i-p+j) (by omega)
    rw [show i+(m-9-i-p+j)=m-9-p+j by omega,
      show i+p+(m-9-i-p+j)=m-9+j by omega,first _ _ (by omega),
      bridge hm _ _ _ (by omega)] at e
    exact e.symm
  apply no_marker hm ready safe (p-9)
  intro j hj
  have e := he (m-9-i+j) (by omega)
  rw [show i+(m-9-i+j)=m-9+j by omega,show i+p+(m-9-i+j)=p-9+j+m by omega,
    bridge hm _ _ _ (by omega),periodic,first _ _ (by omega)] at e
  exact e

theorem upper_at (m : Nat) (hm : 512 ≤ m) :
    ∃ w : Nat → Fin 2, (∀ i, w (i+m)=w i) ∧
      ∀ i r p : Nat, r ≤ m → 0 < p → p ≤ r →
        (∀ j, j+p < r → w (i+j)=w (i+p+j)) → 3*r ≤ 7*p := by
  obtain ⟨z,hz⟩ := certificate (m%256) (by omega)
  obtain ⟨f,safe,start,last⟩ := body hm hz
  refine ⟨word m z f,periodic m z f,?_⟩
  intro i r p hr hp _ he
  apply Nat.le_of_not_lt
  intro bad
  apply exclude hm hz safe start last (i%m) p (Nat.mod_lt _ (by omega)) hp (by omega)
  intro j hj
  have e := he j (by omega)
  unfold word at e ⊢
  rw [Nat.mod_add_mod,Nat.add_assoc,Nat.mod_add_mod,← Nat.add_assoc]
  exact e

theorem upper : ∃ N : Nat, ∀ m : Nat, N ≤ m →
    ∃ w : Nat → Fin 2, (∀ i, w (i+m)=w i) ∧
      ∀ i r p : Nat, r ≤ m → 0 < p → p ≤ r →
        (∀ j, j+p < r → w (i+j)=w (i+p+j)) → 3*r ≤ 7*p :=
  ⟨512,upper_at⟩

end Intermediate.Binary
