import Blocks
import Parity
namespace Tangrams
open List
variable {α : Type} {q n b k : ℕ} {w : List α} {p a r : List (List α)}

def split (w : List α) : List (List α) := w.map fun x => [x]

@[simp] theorem split_length (w : List α) : (split w).length = w.length := length_map _

@[simp] theorem split_join (w : List α) : (split w).flatten = w := by
  induction w with
  | nil => rfl
  | cons x xs h =>
    change ([x] :: split xs).flatten = _
    rw [flatten_cons,h]
    rfl

@[simp] theorem split_flat (p : List (List α)) : (p.map split).flatten = split p.flatten :=
  map_flatten.symm

@[simp] theorem split_no_nil (w : List α) : [] ∉ split w := by simp [split]

theorem recut (h : p.Perm (a ++ a ++ r)) :
    ∃ z : List (List α), z.flatten = p.flatten ∧ z.Perm (a ++ a ++ split r.flatten) := by
  let tags := split (a ++ a) ++ r.map split
  have eq : tags.map flatten = a ++ a ++ r := by
    have aux : (split (a++a)).map flatten = a++a := by
      simp [split,map_map,Function.comp_def]
    simp [tags,aux,map_map,Function.comp_def]
  obtain ⟨t,g,d⟩ := move_tags h flatten tags eq
  refine ⟨t.flatten,?_,?_⟩
  · rw [flatten_flatten,g]
  · simpa only [tags,flatten_append,split_join,split_flat] using d.flatten

theorem residual_even [DecidableEq α] (h : p.Perm (a ++ a ++ r)) (e : EvenCounts p.flatten) :
    EvenCounts r.flatten := by
  intro x
  have f := e x
  rw [h.flatten.count_eq,flatten_append,flatten_append,count_append,count_append] at f
  omega

theorem make_cuts [DecidableEq α] (h : p.Perm (a ++ a ++ r)) (e : EvenCounts p.flatten)
    (u : p.flatten ≠ []) (v : [] ∉ a) (s : (a ++ a).length + r.flatten.length ≤ k+1) :
    HasCuts k p.flatten := by
  obtain ⟨z,g,d⟩ := recut h
  obtain ⟨l,t⟩ := paired (residual_even h e)
  have eq : (split r.flatten).Perm (split l ++ split l) := by
    simpa only [split,map_append] using t.map (fun x => [x])
  have pp := d.trans ((eq.append_left (a ++ a)).trans (double_join a (split l)))
  have pos : a ++ split l ≠ [] := by
    intro bad
    rw [bad,nil_append] at pp
    rw [pp.eq_nil,flatten_nil] at g
    exact u g.symm
  refine ⟨z,_,_,g,?_,?_,pp,pos,pos,rfl⟩
  · rw [d.mem_iff]
    simp [v]
  · rw [d.length_eq,length_append,split_length]
    exact s

def budget (q n b : ℕ) := n / b + (q^b + 1)*b

theorem short_cuts (w : List (Fin q)) (ne : w ≠ []) (e : EvenCounts w)
    (L : w.length ≤ n) (hb : 0 < b) (cost : budget q n b ≤ k+1) :
    HasCuts k w := by
  obtain ⟨p,a,r,f,h,v,i,j⟩ := blocked w hb
  subst w
  exact make_cuts h e ne v ((Nat.add_le_add (i.trans (Nat.div_le_div_right L)) j).trans cost)

theorem forced (w : List (Fin q)) (L : 2^q ≤ w.length)
    (hb : 0 < b) (cost : budget q (2^q) b ≤ k+1) : ¬Free k w := by
  obtain ⟨x,u,y,h,e,g,d⟩ := even_factor w L
  intro free
  exact free x u y h (short_cuts u e d g hb cost)

theorem obstruction (hb : 0 < b) (cost : budget q (2^q) b ≤ k+1) : ¬Admits q k := by
  intro H
  obtain ⟨w,h,t⟩ := H (2^q)
  exact forced w h hb cost t

end Tangrams
