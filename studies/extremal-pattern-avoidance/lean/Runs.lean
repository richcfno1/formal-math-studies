import Traps
namespace Patterns
open List
variable {α : Type} {n : Nat}

def runs (L : Nat) (xs : List α) := xs.flatMap (replicate L)

def terminal (s : Bool) (q n : Nat) := runs (cap s q) (finRange n)

theorem runs_cons (L : Nat) (a : α) (xs : List α) :
    runs L (a::xs)=replicate L a++runs L xs := by rw [runs,flatMap_cons];rfl

theorem runs_add (L : Nat) (xs ys : List α) :
    runs L (xs++ys)=runs L xs++runs L ys := flatMap_append

theorem runs_length (L : Nat) (xs : List α) : (runs L xs).length=xs.length*L := by
  induction xs with
  | nil => simp [runs]
  | cons a xs ih =>
    rw [runs_cons,length_append,length_replicate,ih,length_cons,Nat.succ_mul,Nat.add_comm]

theorem terminal_length (s : Bool) (q n : Nat) :
    (terminal s q n).length=n*cap s q := by rw [terminal,runs_length,length_finRange]

theorem runs_mem {a : α} {xs : List α} {L : Nat} (h : a∈runs L xs) : a∈xs := by
  obtain ⟨b,u,v⟩ := mem_flatMap.mp h
  rwa [(mem_replicate.mp v).2]

theorem runs_sorted {xs : List (Fin n)} (h : xs.Pairwise (·<·)) (L : Nat) :
    (runs L xs).Pairwise (·≤·) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    rw [pairwise_cons] at h
    rw [runs_cons,pairwise_append]
    refine ⟨pairwise_replicate.mpr (.inr (Fin.le_refl _)),ih h.2,?_⟩
    intro b u c v
    rw [(mem_replicate.mp u).2]
    exact Fin.le_of_lt (h.1 c (runs_mem v))

theorem single_run {xs : List α} (d : xs.Nodup) {a : α} (h : a∈xs) (L : Nat) :
    ∃ l r, xs=l++a::r ∧ runs L xs=runs L l++(replicate L a++runs L r) ∧
      a∉runs L l ∧ a∉runs L r := by
  obtain ⟨l,r,rfl⟩ := append_of_mem h
  rw [nodup_append,nodup_cons] at d
  refine ⟨l,r,rfl,by rw [runs_add,runs_cons],?_,?_⟩
  · exact fun t => d.2.2 a (runs_mem t) a (mem_cons_self ..) rfl
  · exact fun t => d.2.1.1 (runs_mem t)

theorem terminal_count (s : Bool) (q : Nat) (a : Fin n) :
    (terminal s q n).count a=cap s q := by
  obtain ⟨l,r,_,e,u,v⟩ := single_run (nodup_finRange n) (mem_finRange a) (cap s q)
  rw [terminal,e,count_append,count_append,count_eq_zero_of_not_mem u,
    count_eq_zero_of_not_mem v,count_replicate_self]
  simp

theorem constant_factor {x w : List (Fin n)} {a : Fin n} (m : a∈x)
    (h : (x++w++x).Pairwise (·≤·)) : ∀ b∈x++w++x, b=a := by
  rw [pairwise_append] at h
  intro b g
  rcases mem_append.mp g with u|u
  · have v := h.2.2 _ u _ m
    rcases mem_append.mp u with t|t
    · exact Fin.le_antisymm v (h.2.2 _ (mem_append.mpr (.inl m)) _ t)
    · exact Fin.le_antisymm v ((pairwise_append.mp h.1).2.2 _ m _ t)
  · exact Fin.le_antisymm (h.2.2 _ (mem_append.mpr (.inl u)) _ m)
      (h.2.2 _ (mem_append.mpr (.inl m)) _ u)

theorem terminal_avoids (s : Bool) (q n : Nat) :
    Avoid s (pat q) (terminal s q n) := by
  intro bad
  obtain ⟨x,y,zs,rfl,h,f⟩ := contains_pat.mp bad
  obtain ⟨a,g⟩ := exists_mem_of_ne_nil x (h.1 x (mem_cons_self ..))
  have sorted := (runs_sorted (pairwise_lt_finRange n) (cap s zs.length)).sublist f.sublist
  rw [append_assoc x,append_assoc x] at sorted
  have u := constant_factor g sorted
  rw [←append_assoc x,←append_assoc x] at u
  have v : ∀ z∈x::y::zs, ∀ b∈z, b=a := by
    intro z m b hb
    apply u
    rcases mem_cons.mp m with rfl|m
    · simp [hb]
    rcases mem_cons.mp m with rfl|m
    · simp [hb]
    have t := mem_flatten.mpr ⟨_,m,hb⟩
    simp [t]
  have l := length_min h a v
  have t := f.sublist.count_le a
  have e := congrArg (count a) (eq_replicate_of_mem u)
  rw [count_replicate_self] at e
  rw [terminal_count,e] at t
  omega
end Patterns
