import Circular.Small2
import Circular.Small3Lower
import Circular.Four

/-! Finite obstructions for linear words on each alphabet.
The forced exponent is at least num n / den n. -/
namespace Threshold

def num (n : Nat) := if n = 2 then 2 else if n = 3 ∨ n = 4 then 7 else n
def den (n : Nat) := if n = 2 then 1 else if n = 3 then 4 else if n = 4 then 5 else n-1

def limit (n : Nat) := if n = 3 then 39 else if n = 4 then 122 else n+2

private theorem cover {n : Nat} (f : Fin n → Fin n)
    (h : ∀ x y, x.val < y.val → f x ≠ f y) (v : Fin n) : ∃ x, f x = v := by
  have hn : (List.ofFn f).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [List.getElem_ofFn,List.getElem_ofFn]
    exact h _ _ hij
  apply Classical.byContradiction
  intro he
  have nd : (v :: List.ofFn f).Nodup := List.nodup_cons.mpr
    ⟨fun hm => he (List.mem_ofFn.mp hm),hn⟩
  have bound := nd.length_le_of_subset (l₂ := List.finRange n) (fun {x} _ => List.mem_finRange x)
  simp at bound
  omega

/-- Either two equal symbols occur fewer than n positions apart,
    or the entire prefix of length n+2 has period n. -/
theorem lower_large (n : Nat) (hn : 5 ≤ n) (w : Nat → Fin n) :
    ∃ i r p : Nat, i+r ≤ n+2 ∧ 0 < p ∧ p ≤ r ∧
      (∀ j, j+p < r → w (i+j) = w (i+p+j)) ∧ n*p ≤ (n-1)*r := by
  by_cases hit : ∃ i j : Nat, i < j ∧ j < n+2 ∧ j-i < n ∧ w i = w j
  · obtain ⟨i,j,hij,hj,hd,eq⟩ := hit
    refine ⟨i,j-i+1,j-i,by omega,by omega,by omega,?_,?_⟩
    · intro t ht
      rw [show i+t=i by omega,show i+(j-i)+t=j by omega]
      exact eq
    · rw [Nat.mul_add,Nat.mul_one,Nat.sub_mul,Nat.one_mul]
      omega
  have far (i j : Nat) (hij : i < j) (hj : j < n+2) (hd : j-i < n) :
      w i ≠ w j := fun e => hit ⟨i,j,hij,hj,hd,e⟩
  refine ⟨0,n+2,n,by omega,by omega,by omega,?_,?_⟩
  · intro t ht
    have hh : ∀ x y : Fin n, x.val < y.val → w (t+x.val) ≠ w (t+y.val) := by
      intro x y hxy
      exact far _ _ (by omega) (by omega) (by omega)
    obtain ⟨x,hx⟩ := cover (fun z => w (t+z.val)) hh (w (t+n))
    have hz : x.val = 0 := by
      apply Classical.byContradiction
      intro h
      exact far (t+x.val) (t+n) (by omega) (by omega) (by omega) hx
    rw [hz,Nat.add_zero] at hx
    rw [Nat.zero_add,show 0+n+t = t+n by omega]
    exact hx
  · rw [Nat.mul_add,Nat.mul_two,Nat.sub_mul,Nat.one_mul]
    omega

theorem lower (n : Nat) (hn : 2 ≤ n) (w : Nat → Fin n) :
    ∃ i r p : Nat, i+r ≤ limit n ∧ 0 < p ∧ p ≤ r ∧
      (∀ j, j+p < r → w (i+j) = w (i+p+j)) ∧ num n*p ≤ den n*r := by
  by_cases h2 : n = 2
  · subst n
    exact Small.lower2 w
  by_cases h3 : n = 3
  · subst n
    exact Small.lower3 w
  by_cases h4 : n = 4
  · subst n
    exact Four.lower w
  simpa only [limit,num,den,h2,h3,h4,ite_false,or_self] using lower_large n (by omega) w

end Threshold
