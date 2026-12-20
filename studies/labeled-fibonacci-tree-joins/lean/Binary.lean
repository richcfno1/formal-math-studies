import Descent

namespace FibTrees
noncomputable section
open scoped goldenRatio
open Real
variable {p q x y z : Point} {d : Bool}

def addr (w : List Bool) := build pivot w.reverse

theorem built (w : List Bool) : Inside (build pivot w) :=
  preserved middle (path_build _ _)

theorem not_pivot (h : Inside p) (d : Bool) : up d p ≠ pivot := by
  intro e
  have k := (images (d:=d) h).2
  rw [e,val_pivot] at k
  cases d <;> simp at k

theorem same_direction {a b : Bool} (h : Inside p) (k : Inside q) (e : up a p=up b q) :
    a=b ∧ p=q := by
  have x := (images (d:=a) h).2
  have y := (images (d:=b) k).2
  rw [e] at x
  have f : a=b := by cases a <;> cases b <;> simp at x y ⊢ <;> linarith
  subst b
  exact ⟨rfl,by simpa using congrArg (down a) e⟩

theorem build_inj : Function.Injective (build pivot) := by
  intro u
  induction u with
  | nil =>
    intro v h
    cases v with
    | nil => rfl
    | cons d w => exact (not_pivot (built w) d h.symm).elim
  | cons d w ih =>
    intro v h
    cases v with
    | nil => exact (not_pivot (built w) d h).elim
    | cons b u =>
      obtain ⟨rfl,e⟩ := same_direction (a:=d) (b:=b) (built w) (built u) h
      rw [ih e]

theorem unique_code : Function.Injective addr :=
  fun _ _ e => List.reverse_injective (build_inj e)

theorem coding (p : Point) : Inside p ↔ ∃ w, addr w=p := by
  constructor
  · intro h
    obtain ⟨w,e⟩ := encode (toward p h)
    exact ⟨w.reverse,by simpa [addr]⟩
  · rintro ⟨w,rfl⟩
    exact built _

theorem append_code (u v : List Bool) : addr (u++v)=build (addr u) v.reverse := by
  rw [addr,List.reverse_append,build_append,addr]

theorem path_prefix (u v : List Bool) :
    Path (addr u) (addr v) ↔ u.IsPrefix v := by
  constructor
  · intro h
    obtain ⟨w,e⟩ := encode h
    exact ⟨w.reverse,unique_code (by rw [append_code,List.reverse_reverse,e])⟩
  · rintro ⟨w,rfl⟩
    rw [append_code]
    exact path_build _ _

theorem sub_prefix (u v : List Bool) :
    Sub (addr u) (addr v) ↔ u.IsPrefix v := by
  rw [correspondence,path_prefix]

theorem chain_prefix {u v w : List Bool} (a : u.IsPrefix w) (b : v.IsPrefix w)
    (h : u.length ≤ v.length) : u.IsPrefix v := by
  rw [List.prefix_iff_eq_take] at *
  conv => rhs; rw [b,List.take_take,min_eq_left h]
  exact a

theorem common_inside (hx : Inside x) (hy : Inside y) :
    (∃ p, Path x p ∧ Path y p) ↔ Path x y ∨ Path y x := by
  constructor
  · rintro ⟨p,a,b⟩
    obtain ⟨u,rfl⟩ := (coding x).mp hx
    obtain ⟨v,rfl⟩ := (coding y).mp hy
    obtain ⟨w,rfl⟩ := (coding p).mp (preserved hx a)
    rw [path_prefix] at a b
    rw [path_prefix,path_prefix]
    exact (le_total u.length v.length).imp (chain_prefix a b) (chain_prefix b a)
  · rintro (a|a)
    · exact ⟨y,a,.root _⟩
    · exact ⟨x,.root _,a⟩

end
end FibTrees
