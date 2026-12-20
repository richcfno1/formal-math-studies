import Traps
namespace Patterns
open List
variable {α : Type}

theorem subdivide (sizes : List Nat) {w : List α} (e : w.length=sizes.sum) :
    ∃ zs : List (List α), zs.map length=sizes ∧ zs.flatten=w := by
  induction sizes generalizing w with
  | nil =>
    have u : w=[] := by simpa using e
    exact ⟨[],rfl,u.symm⟩
  | cons i l ih =>
    rw [sum_cons] at e
    obtain ⟨z,h,k⟩ := ih (w:=w.drop i) (by rw [length_drop];omega)
    exact ⟨w.take i::z,by rw [map_cons,h,length_take,Nat.min_eq_left (by omega)],
      by rw [flatten_cons,k,take_append_drop]⟩

theorem spacer (t : Nat) {w : List α} (h : width true (t+1)≤w.length) :
    ∃ zs : List (List α), zs.length=t+1 ∧ zs.flatten=w ∧
      (zs.map length).Nodup ∧ ∀ z∈zs, 3≤z.length := by
  rw [width_step] at h
  let j := w.length-width true t
  have l : t+3≤j := by
    have g : sizeAt true t=t+3 := rfl
    unfold j;omega
  have m : j∉sizes true t := by
    intro v
    obtain ⟨i,u,e⟩ := mem_map.mp v
    rw [mem_range] at u
    change i+3=j at e
    omega
  have e : w.length=(j::sizes true t).sum := by
    rw [sum_cons,←show width true t=(sizes true t).sum from rfl]
    unfold j;omega
  obtain ⟨zs,a,b⟩ := subdivide _ e
  have g := congrArg length a
  simp [sizes] at g
  refine ⟨zs,g,b,by rw [a];exact nodup_cons.mpr ⟨m,dims_distinct t⟩,?_⟩
  intro z h
  have p : z.length∈zs.map length := mem_map.mpr ⟨z,h,rfl⟩
  rw [a] at p
  rcases mem_cons.mp p with u|u
  · omega
  · exact dims_long u

theorem gap_pattern (s : Bool) (t : Nat) {a : α} {y w : List α}
    (lo : 0<y.length) (hi : y.length≤2) (neq : [a]≠y)
    (h : width true (t+1)≤w.length) :
    Contains s (pat (t+1)) ([a]++y++y++w++[a]) := by
  obtain ⟨zs,e,r,d,p⟩ := spacer t h
  apply contains_pat.mpr
  refine ⟨[a],y,zs,e,⟨?_,?_⟩,?_⟩
  · intro z m
    rcases mem_cons.mp m with rfl|m
    · simp
    rcases mem_cons.mp m with rfl|m
    · exact length_pos_iff.mp lo
    · exact length_pos_iff.mp (by have := p z m;omega)
  · intro
    rw [nodup_cons,mem_cons,not_or,nodup_cons]
    exact ⟨⟨neq,fun m => by have := p [a] m;simp at this⟩,
      fun m => by have := p y m;omega,distinct_of_map d⟩
  · rw [r]
    exact ⟨[],[],by simp⟩
end Patterns
