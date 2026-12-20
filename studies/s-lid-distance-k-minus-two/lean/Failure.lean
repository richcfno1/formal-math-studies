import Seven

namespace Lid
noncomputable section
open Finset
variable {S L : Finset ℕ} {a : ℕ → ℕ} {m n k i j x y : ℕ}

theorem remove (p : Source (band 7 2) a) (h : Legal (band 7 2) m L)
    (b : 1≤m) (t : m≤22) (g : chain 7 (m-1)<∑ i ∈ L,a i) :
    m∈L ∧ Legal (band 7 2) (m-5) (L.erase m) ∧
    (∑ i ∈ L.erase m,a i)+term 7 m=∑ i ∈ L,a i := by
  have u : m∈L := by
    by_contra z
    have := dominates p (by decide) (down h z) (fun i b t => prefix_ok p i b (by omega))
    omega
  exact ⟨u,drop h u,by rw [← prefix_ok p m b t,sum_erase_add _ _ u]⟩

theorem tighten (p : Source (band 7 2) a) (h : Legal (band 7 2) m L) (b : m≤22)
    (g : (∑ i ∈ L.erase m,a i)<term 7 (m-5)) (u : m∈L) :
    Legal (band 7 2) (m-8) (L.erase m) := by
  apply restrict h (erase_subset _ _)
  intro i hi
  obtain ⟨ne,d⟩ := mem_erase.mp hi
  have := h.1 i d
  have r := gap h d u (by omega)
  rcases r with r|r
  · have z := single_le_sum (f:=a) (fun _ _ => Nat.zero_le _) hi
    rw [show m-5=i by omega,← prefix_ok p i (by omega) (by omega)] at g
    omega
  omega

theorem absent (p : Source (band 7 2) a) : ¬Rep (band 7 2) a 22 205 := by
  rintro ⟨L,h,e⟩
  obtain ⟨u,_,r⟩ := remove p h (by decide) (by decide) (by rw [e];decide +kernel)
  rw [show term 7 22=164 by decide +kernel,e] at r
  have q := tighten p h (by decide) (by rw [show term 7 17=59 by decide +kernel];omega) u
  change Legal _ 14 _ at q
  obtain ⟨v,_,s⟩ := remove p q (by decide) (by decide) (by rw [show chain 7 (14-1)=37 by decide +kernel];omega)
  rw [show term 7 14=31 by decide +kernel] at s
  have w := tighten p q (by decide) (by rw [show term 7 (14-5)=11 by decide +kernel];omega) v
  change Legal _ 6 _ at w
  have := dominates p (by decide) w (fun i b t => prefix_ok p i b (by omega))
  rw [show chain 7 6=7 by decide +kernel] at this
  omega

theorem both (p : Source (band 7 2) a) :
    Rep (band 7 2) a 22 203 ∧ Rep (band 7 2) a 22 204 := by
  have e := prefix_ok p
  have l : Legal (band 7 2) 22 {21,16,11,6} := by unfold Legal; decide +kernel
  have r : (∑ i ∈ ({21,16,11,6} : Finset ℕ),a i)=203 := by
    simp only [sum_insert (by decide : 21∉({16,11,6} : Finset ℕ)),
      sum_insert (by decide : 16∉({11,6} : Finset ℕ)),
      sum_insert (by decide : 11∉({6} : Finset ℕ)),sum_singleton]
    rw [e 21 (by decide) (by decide),e 16 (by decide) (by decide),
      e 11 (by decide) (by decide),e 6 (by decide) (by decide)]
    decide +kernel
  refine ⟨⟨_,l,r⟩,⟨insert 1 {21,16,11,6},by unfold Legal;decide +kernel,?_⟩⟩
  rw [sum_insert (by decide),r,start p]

theorem exact_failure (p : Source (band 7 2) a) :
    a 23=205 ∧ a 22+a (22-7)=203 := by
  have e := prefix_ok p
  have z : a 22+a (22-7)=203 := by
    rw [e 22 (by decide) (by decide),e (22-7) (by decide) (by decide)]
    decide +kernel
  refine ⟨?_,z⟩
  have g := base_gain p (by decide : 7<22)
  change a 22+a (22-7) ≤ a 23 at g
  have h : a 23≤205 := (p 23 (by decide)).2 (show 205∈_ from ⟨by decide,absent p⟩)
  obtain ⟨u,v⟩ := both p
  have f : a 23≠203 := fun t => missing p (by decide : 1≤23) (by rw [t];exact u)
  have w : a 23≠204 := fun t => missing p (by decide : 1≤23) (by rw [t];exact v)
  omega

end
end Lid
