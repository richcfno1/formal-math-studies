import Resync
namespace Nonchalant
open List
variable {α β γ : Type} {c : α → List β} {f : α → γ}

/-- Prefix and suffix markers together cover each possible midpoint. -/
structure Coding (c : α → List β) (f : α → γ) (A B : α → Nat) : Prop where
  cmp : Comparable c
  pf : PrefixCode c
  sf : PrefixCode (flipCode c)
  prefixMarks : Markers c f A
  suffixMarks : Markers (flipCode c) f B
  cover : ∀ i, A i+B i≤(c i).length+1

theorem center {w : List α} {a b : List β} (e : w.flatMap c = a++b)
    (nb : b≠[]) :
    ∃ l i r u v, w=l++i::r ∧ c i=u++v ∧ l.flatMap c++u=a ∧ v++r.flatMap c=b := by
  induction w generalizing a with
  | nil =>
    simp at e
    exact (nb e.2).elim
  | cons i w ih =>
    rw [flatMap_cons] at e
    rcases append_eq_append_iff.mp e with ⟨s,h,g⟩|⟨s,h,g⟩
    · obtain ⟨l,j,r,u,v,rfl,d,t,z⟩ := ih g
      exact ⟨i::l,j,r,u,v,rfl,d,by simp [t,h],z⟩
    · exact ⟨[],i,w,a,s,rfl,h,by simp,g.symm⟩

theorem Coding.lift {A B : α → Nat} (code : Coding c f A B) {xs : List α}
    (inp : SF (xs.map f)) (loc : Local c xs) : SF (xs.flatMap c) := by
  intro z nz g
  obtain ⟨x,y,h⟩ := g
  have e : xs.flatMap c = (x++z)++(z++y) := by simp [←h,append_assoc]
  obtain ⟨l,i,r,u,v,rfl,eq,a,b⟩ := center e (by simp [nz])
  by_cases t : B i≤v.length
  · exact right_half code.cmp code.pf code.suffixMarks eq t a b nz inp loc
  have cc : Comparable (flipCode c) := by
    intro i j k
    simpa [flipCode] using code.cmp i j k
  have m := code.prefixMarks
  have pm : Markers (flipCode (flipCode c)) f A := by rw [revCode];exact m
  have el : flipCode c i=v.reverse++u.reverse := by simp [flipCode,eq]
  have en : A i≤u.reverse.length := by
    have h := code.cover i
    rw [eq,length_append] at h
    rw [length_reverse];omega
  have p := congrArg reverse b
  have q := congrArg reverse a
  rw [reverse_append,reverse_exp,reverse_append] at p q
  have inp' : SF ((r.reverse++i::l.reverse).map f) := by
    simpa [map_reverse,append_assoc] using inp.rev
  have loc' : Local (flipCode c) (r.reverse++i::l.reverse) := by
    simpa [append_assoc] using loc.rev
  exact right_half cc code.sf pm el en p q (by simpa using nz) inp' loc'
end Nonchalant
