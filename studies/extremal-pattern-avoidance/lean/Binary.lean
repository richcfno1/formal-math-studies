import Spacer
import Thue
namespace Patterns
open List
variable {α : Type} {s : Bool} {p : Pattern} {n q t : Nat}

theorem Avoid.part {u w : List α} (h : Avoid s p w) (a : u <:+: w) : Avoid s p u :=
  fun b => h (b.part a)

theorem two_letters {w : List α} (h : Avoid s (pat q) w) (l : w.length=cap s q+1) :
    ∃ x∈w, ∃ y∈w, x≠y := by
  obtain ⟨a,u⟩ := exists_mem_of_ne_nil w (length_pos_iff.mp (by omega))
  apply Classical.byContradiction
  intro bad
  have v : ∀ b∈w, b=a := by
    intro b t
    exact Classical.byContradiction (fun ha => bad ⟨b,t,a,u,ha⟩)
  have g := eq_replicate_of_mem v
  rw [l] at g
  exact h (g.symm ▸ mono s q a)

theorem change_of_nonconstant {x y : α} {w : List α} (u : x∈w) (v : y∈w) (ne : x≠y) :
    ∃ a b l r, w=l++a::b::r ∧ a≠b := by
  induction w with
  | nil => contradiction
  | cons a w ih =>
    cases w with
    | nil =>
      rw [mem_singleton] at u v
      exact False.elim (ne (u.trans v.symm))
    | cons b w =>
      by_cases e : a=b
      · subst b
        have drop (c : α) (g : c∈a::a::w) : c∈a::w := by
          rcases mem_cons.mp g with rfl|t
          · exact mem_cons_self ..
          · exact t
        obtain ⟨i,j,x,y,g,k⟩ := ih (drop _ u) (drop _ v)
        exact ⟨i,j,a::x,y,by rw [cons_append,←g],k⟩
      · exact ⟨a,b,[],w,rfl,e⟩

theorem two_options (u : n≤2) {a b : Fin n} (ne : a≠b) (c : Fin n) : c=a ∨ c=b := by
  omega

theorem frequent (u : n≤2) {w : List (Fin n)} (h : Avoid s (pat q) w)
    (l : cap s q+1≤w.length) (a : Fin n) : a∈w := by
  have g := take_prefix (cap s q+1) w
  obtain ⟨x,t,y,r,e⟩ := two_letters (h.part g.isInfix)
    (by rw [length_take,Nat.min_eq_left l])
  rcases two_options u e a with rfl|rfl
  · exact g.sublist.subset t
  · exact g.sublist.subset r

theorem must_return (u : n≤2) {a : Fin n} {y w : List (Fin n)}
    (h : Avoid s (pat (t+1)) ([a]++y++y++w))
    (lo : 0<y.length) (hi : y.length≤2) (e : [a]≠y)
    (l : width true (t+1)+cap s (t+1)+1 ≤ w.length) : False := by
  let k := width true (t+1)
  have f : Avoid s (pat (t+1)) (w.drop k) :=
    (h.part infix_append_right).part (drop_suffix k w).isInfix
  have g := frequent u f (by rw [length_drop];unfold k;omega) a
  obtain ⟨r,z,d⟩ := append_of_mem g
  have j := take_append_drop k w
  rw [d] at j
  have p : width true (t+1)≤(w.take k++r).length := by
    rw [length_append,length_take];unfold k;omega
  have b := gap_pattern s t lo hi e p
  apply h
  rw [←j]
  simpa [append_assoc] using b.around [] z

theorem binary_obstruction (u : n≤2) {a b c d e : Fin n} {w : List (Fin n)}
    (h : Avoid s (pat (t+1)) (a::b::c::d::e::w)) (ab : a≠b)
    (l : width true (t+1)+cap s (t+1)+1≤w.length) : False := by
  rcases two_options u ab c with rfl|rfl
  · rcases two_options u ab d with rfl|rfl
    · exact must_return u (a:=b) (y:=[d]) (w:=e::w)
        (h.part (infix_cons (by exact ⟨[],[],by simp⟩)))
        (by simp) (by simp) (by simp [Ne.symm ab]) (by simp;omega)
    · rcases two_options u ab e with rfl|rfl
      · exact must_return u (a:=e) (y:=[d,e]) (w:=w) h
          (by simp) (by simp) (by simp) l
      · exact must_return u (a:=c) (y:=[e]) (w:=w)
          (h.part (infix_cons (infix_cons (by exact ⟨[],[],by simp⟩))))
          (by simp) (by simp) (by simp [ab]) l
  · exact must_return u (a:=a) (y:=[c]) (w:=d::e::w) h
      (by simp) (by simp) (by simp [ab]) (by simp;omega)

theorem small_impossible (u : n≤2) (s : Bool) (t : Nat) : ¬Arbitrary s (pat (t+1)) n := by
  intro arb
  let B := cap s (t+1)+1
  obtain ⟨w,l,h⟩ := arb (B+3+width true (t+1)+B)
  have k := take_prefix B w
  obtain ⟨i,hi,j,hj,d⟩ := two_letters (h.part k.isInfix)
    (by rw [length_take,Nat.min_eq_left (by omega)])
  obtain ⟨a,b,x,y,e,ne⟩ := change_of_nonconstant hi hj d
  have g := take_append_drop B w
  rw [e,append_assoc,cons_append,cons_append] at g
  have r : Avoid s (pat (t+1)) (a::b::(y++w.drop B)) :=
    h.part ⟨x,[],by rw [append_nil,g]⟩
  have len := length_append (as:=y) (bs:=w.drop B)
  rw [length_drop] at len
  generalize y++w.drop B=z at r len
  unfold B at *
  cases z with
  | nil => simp at len;omega
  | cons c z =>
    cases z with
    | nil => simp at len;omega
    | cons d z =>
      cases z with
      | nil => simp at len;omega
      | cons e z =>
        simp only [length_cons] at len
        exact binary_obstruction u r ne (by omega)

theorem three (s : Bool) (q : Nat) : Arbitrary s (pat q) 3 := by
  intro m
  obtain ⟨w,e,h⟩ := Thue.source m
  refine ⟨w,Nat.le_of_eq e.symm,?_⟩
  intro bad
  obtain ⟨x,y,zs,_,g,v⟩ := contains_pat.mp bad
  apply h y (g.1 y (by simp))
  exact (show y++y <:+: x++y++y++zs.flatten++x from
    ⟨x,zs.flatten++x,by simp [append_assoc]⟩).trans v

theorem exact_index (s : Bool) (t : Nat) : Index s (pat (t+1)) 3 :=
  ⟨three _ _,fun n h => Nat.le_of_not_lt (fun l => small_impossible (by omega) s t h)⟩
end Patterns
