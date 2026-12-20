import Lower

namespace Borders
open Finset

variable {w v : Word} {n m i d : Nat}

theorem alternate (w : Word) (i d : Nat)
    (a : ∀ j<d, w (i+j)≠w (i+j+1)) :
    w (i+d) = if d%2=0 then w i else !(w i) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := (by decide : ∀ u v : Bool, u≠v → v=(!u)) _ _ (a d (by omega))
    rw [← Nat.add_assoc,h,ih (fun j hj => a j (by omega))]
    split <;> split <;> first | omega | simp

theorem pair (w : Word) (hi : i%2=0) : mu w i≠mu w (i+1) := by
  rw [mu,mu,ite_eq_left hi,ite_eq_right (by omega),show (i+1)/2=i/2 by omega]
  simp

theorem Free.expand (g : Free w n) : Free (mu w) (2*n) := by
  intro i d hd lim copy
  by_cases e : d%2=0
  · apply g (i/2) (d/2) (by omega) (by omega)
    intro j hj
    have t := copy (2*j) (by omega)
    rw [show i+d+2*j=i+2*j+2*(d/2) by omega,shift_mu,
      show (i+2*j)/2=i/2+j by omega,show i/2+j+d/2=i/2+d/2+j by omega] at t
    exact t
  · have a : ∀ j<d, mu w (i+j)≠mu w (i+j+1) := by
      intro j hj
      by_cases t : (i+j)%2=0
      · exact pair _ t
      rw [copy _ (by omega), Nat.add_assoc i j 1, copy (j+1) hj,←Nat.add_assoc (i+d) j 1]
      exact pair _ (by omega)
    have u := copy 0 (by omega)
    rw [Nat.add_zero,Nat.add_zero,alternate _ _ _ a,ite_eq_right e] at u
    simp at u

def gamma (w : Word) : Word := crop (mu w) 1

theorem Free.gamma_preserved (g : Free w n) : Free (gamma w) (4*n-2) := by
  intro i d hd lim copy
  apply g.expand.expand (i+1) d hd (by omega)
  intro j hj
  rw [show i+1+j=i+j+1 by omega, show i+1+d+j=i+d+j+1 by omega]
  exact copy j hj

theorem gamma_letters (w : Word) (hn : 1≤n) :
    gamma w 0=(!w 0) ∧ gamma w (4*n-2-1)=(!w (n-1)) := by
  constructor
  · rfl
  · unfold gamma crop
    rw [mu,ite_eq_left (by omega),mu,ite_eq_right (by omega),show (4*n-2-1+1)/2/2=n-1 by omega]

theorem gamma_extra (hn : 2≤n) (same_ends : w 0=w (n-1)) :
    count w n+1 ≤ count (gamma w) (4*n-2) := by
  have x : Cut (mu w) (2*n) w n 0 0 := ⟨by decide,by decide,by omega,fun _ _ => rfl⟩
  have y : Cut (gamma w) (4*n-2) (mu w) (2*n) 1 1 :=
    ⟨by decide,by decide,by omega,fun _ _ => rfl⟩
  let q := (periods w n).image (fun d => 4*d)
  have r : q.card = count w n :=
    card_image_of_injective _ (fun a b h => by omega)
  have s : 4*n-3 ∉ q := by
    intro f
    obtain ⟨d,_,e⟩ := mem_image.mp f
    omega
  have z : insert (4*n-3) q ⊆ periods (gamma w) (4*n-2) := by
    intro k hk
    rw [mem_periods]
    rcases mem_insert.mp hk with rfl|h
    · refine ⟨by omega,by omega,?_⟩
      intro i hi
      obtain ⟨l,g⟩ := gamma_letters w (n:=n) (by omega)
      rw [show i=0 by omega, Nat.zero_add,show 4*n-3=4*n-2-1 by omega,l,g,same_ends]
    · obtain ⟨d,f,rfl⟩ := mem_image.mp h
      obtain ⟨_,_,t⟩ := mem_periods.mp f
      refine ⟨by omega,by omega,?_⟩
      rw [show 4*d=2*(2*d) by omega,y.even (by omega),x.even (by omega)]
      exact t
  have h := card_le_card z
  rw [card_insert_of_notMem s,r] at h
  exact h

end Borders
