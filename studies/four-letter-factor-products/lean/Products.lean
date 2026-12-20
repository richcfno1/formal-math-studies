import Products.Tree
import Products.Upper

namespace Products

/-- Copy the first period of a periodic product at its beginning. -/
theorem prepend (w : Word Four) (x l p : Nat) (S : List Cut) (hpl : p ≤ l)
    (per : Period (product w ((x,l)::S)) 0 (product w ((x,l)::S)).length p) :
    Period (product w ((x,p)::(x,l)::S)) 0 (product w ((x,p)::(x,l)::S)).length p := by
  rw [prodlen]
  intro j hj
  rw [Nat.zero_add,after w x p _ (by omega : p ≤ j+p),show j+p-p=j by omega]
  by_cases h : j < p
  · rw [inside w x p _ h,inside w x l _ (by omega : j < l)]
  · rw [after w x p _ (by omega : p ≤ j)]
    have eq := per (j-p) (by omega)
    rwa [Nat.zero_add,show j-p+p=j by omega] at eq

theorem buildLower (w : Word Four) (n : Nat) :
    ∃ (x l p : Nat) (S : List Cut), S.length = n+1 ∧ (∀ a ∈ S, 0 < a.2) ∧
      0 < p ∧ p ≤ l ∧
      Period (product w ((x,l)::S)) 0 (product w ((x,l)::S)).length p ∧
      (2*(n+2)+1)*p ≤ 2*(product w ((x,l)::S)).length := by
  induction n with
  | zero =>
    obtain ⟨x,y,l,r,p,hp,hpl,hr,hb,h⟩ := Prune.two w
    refine ⟨x,l,p,[(y,r)],rfl,by simpa,hp,hpl,?_⟩
    rw [prodlen,prodlen,show (product w []).length = 0 by rfl,Nat.add_zero]
    exact ⟨h,hb⟩
  | succ n ih =>
    obtain ⟨x,l,p,S,len,pos,hp,hpl,per,width⟩ := ih
    refine ⟨x,p,p,(x,l)::S,by rw [List.length_cons,len],?_,hp,Nat.le_refl _,
      prepend w x l p S hpl per,?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|hs
      · exact Nat.lt_of_lt_of_le hp hpl
      · exact pos a hs
    · rw [prodlen,show 2*(n.succ+2)+1=(2*(n+2)+1)+2 by omega,Nat.add_mul]
      omega

theorem lower (w : Word Four) (i : Nat) (hi : 2 ≤ i) :
    ∃ (S : List Cut) (p : Nat), S.length = i ∧ (∀ a ∈ S, 0 < a.2) ∧
      0 < p ∧ p ≤ (product w S).length ∧ Period (product w S) 0 (product w S).length p ∧
      (2*i+1)*p ≤ 2*(product w S).length := by
  obtain ⟨x,l,p,S,len,pos,hp,hpl,per,width⟩ := buildLower w (i-2)
  rw [show i-2+2=i by omega] at width
  refine ⟨(x,l)::S,p,by rw [List.length_cons]; omega,?_,hp,by rw [prodlen]; omega,per,width⟩
  intro a ha
  rcases List.mem_cons.mp ha with rfl|hs
  · exact Nat.lt_of_lt_of_le hp hpl
  · exact pos a hs

/-- Fleischmann, Ochem and Reshadi (2019), concluding conjecture. -/
theorem journal (i : Nat) (hi : 2 ≤ i) : Exact i (2*i+1) 2 :=
  ⟨by decide,⟨target,upper i (by omega)⟩,fun w => lower w i hi⟩

/-- A single explicit word simultaneously realizes every upper bound. -/
theorem simultaneous :
    ∃ w, ∀ i, 2 ≤ i → Admissible w i (2*i+1) 2 :=
  ⟨target,fun i hi => upper i (by omega)⟩

end Products
