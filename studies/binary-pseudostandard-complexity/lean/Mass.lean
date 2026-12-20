import Tail
namespace SixN

def both (s : Bool → Nat) := s false+s true

theorem both_eq (s : Bool → Nat) (f : Bool) : both s = s f + s (!f) := by
  cases f
  · rfl
  · exact Nat.add_comm _ _

noncomputable def mass (u : Stream) (m : Nat) (f : Bool) :=
  both fun e => slot u m e f

def Credit (u : Stream) (m : Nat) (H : Bool → Nat) :=
  (∀ f, Match u m f (H f)) ∧ (∀ e f, slot u m e f+H f≤m+2) ∧
  m+6≤both (mass u m)+both H

variable {u : Stream} {m p n : Nat} {e f t : Bool}

theorem mass_eq (u : Stream) (m : Nat) (f e : Bool) :
    mass u m f=slot u m e f+slot u m (!e) f := both_eq _ _

theorem mass_other (hm : 0<m) (hp : 0<p) :
    3≤slot u m t f+mass u p (!f) := by
  have a := slot_empty u hp false
  have b := slot_empty u hp true
  have c := slot_empty u hm true
  have d := at_least u p (!f)
  rw [mass_eq _ _ _ false]
  simp only [Bool.not_false]
  by_cases q : f=u 0
  · rw [Bool.xor_true,←q] at b
    omega
  · have r := (by decide : ∀ x y : Bool, x≠y → x=(!y)) _ _ q
    rw [Bool.xor_false,show u 0=(!f) by rw [r,Bool.not_not]] at a
    rw [Bool.xor_true,show (!u 0)=f from r.symm] at c
    cases t
    · have := at_least u m f; omega
    · omega

theorem Next.mass_change (a : Next u m p) (b : Mirror u m e) (hm : 0<m) :
    both (mass u p) + slot u m e (u m ^^ e)=both (mass u m)+(m+2) := by
  let f := u m ^^ e
  have d : (!f)≠(u m ^^ e) := by dsimp [f]; simp
  have k : (!e)≠e := by simp
  rw [both_eq _ f,both_eq (mass u m) f, mass_eq _ _ f e,mass_eq u m f e,
    mass_eq _ _ (!f) e,mass_eq u m (!f) e,
    a.keep b hm (Or.inl k),a.keep b hm (Or.inr d),a.keep b hm (Or.inr d)]
  dsimp [f]
  rw [a.replace b]
  omega

theorem Next.switched_mass (a : Next u m p) (b : Mirror u m e) (hm : 0<m)
    (ne : t≠e) :
    m+5≤both (mass u p) := by
  have z := mass_other (u:=u) (t:=t) (f:=u m ^^ e) hm (Nat.lt_trans hm a.1)
  have v : (!e)=t := by cases t <;> cases e <;> first | rfl | exact (ne rfl).elim
  rw [both_eq _ (u m ^^ e),mass_eq _ _ (u m ^^ e) e,v,a.replace b,
    a.keep b hm (Or.inl ne)]
  omega

theorem initial (u : Stream) : Credit u 1 (fun _ => 1) := by
  refine ⟨match_one _ _, fun e f => Nat.add_le_add_right (limit u 1 e f) 1,?_⟩
  have a := slot_empty u (by decide : 0<1) false
  have b := slot_empty u (by decide : 0<1) true
  rw [Bool.xor_false] at a
  rw [Bool.xor_true] at b
  have d := at_least u 1 (!u 0)
  rw [both_eq (mass u 1) (u 0),mass_eq _ _ _ false,mass_eq _ _ _ false]
  simp only [both,Bool.not_false]
  omega

end SixN
