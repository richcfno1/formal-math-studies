import Runs
namespace Patterns
open List
variable {α : Type}

theorem split_run {a : α} {L : Nat} {u v : List α} (h : replicate L a=u++v) :
    ∃ i j, i+j=L ∧ u=replicate i a ∧ v=replicate j a := by
  refine ⟨u.length,v.length,?_,?_,?_⟩
  · simpa using (congrArg length h).symm
  · exact eq_replicate_of_mem (fun b g => (mem_replicate.mp
      (show b ∈ replicate L a by rw [h];exact mem_append.mpr (.inl g))).2)
  · exact eq_replicate_of_mem (fun b g => (mem_replicate.mp
      (show b ∈ replicate L a by rw [h];exact mem_append.mpr (.inr g))).2)

theorem cut_runs {xs u v : List α} {L : Nat} (h : runs L xs=u++v) (g : v≠[]) :
    ∃ (b : α) (i j : Nat) (x y : List α), i+j=L ∧ 0<j ∧
      u=x++replicate i b ∧ v=replicate j b++y := by
  induction xs generalizing u with
  | nil =>
    have t : u++v=[] := h.symm
    simp [g] at t
  | cons b xs ih =>
    rw [runs_cons] at h
    rcases append_eq_append_iff.mp h with ⟨r,rfl,t⟩|⟨r,p,rfl⟩
    · obtain ⟨a,i,j,x,y,l,e,f,k⟩ := ih t
      exact ⟨a,i,j,replicate L b++x,y,l,e,by rw [f,append_assoc],k⟩
    · by_cases z : r=[]
      · subst r
        obtain ⟨a,i,j,x,y,l,e,f,k⟩ := ih (u:=[]) rfl
        exact ⟨a,i,j,u++x,y,l,e,by rw [append_assoc,←f,append_nil],k⟩
      obtain ⟨i,j,l,rfl,rfl⟩ := split_run p
      refine ⟨b,i,j,[],runs L xs,l,?_,rfl,rfl⟩
      have m := length_pos_iff.mpr z
      simpa using m

theorem inside_insert (s : Bool) (q : Nat) (a : α) {u v : List α}
    (e : replicate (cap s q) a=u++v) :
    Contains s (pat q) (u++a::v) := by
  obtain ⟨i,j,h,rfl,rfl⟩ := split_run e
  have t := mono s q a
  rw [←h] at t
  rw [←replicate_succ,replicate_append_replicate,←Nat.add_assoc]
  exact t

theorem after (s : Bool) (t : Nat) (a : α) {w : List α} (h : a∉w) :
    Contains s (pat (t+1)) (replicate (cap s (t+1)) a++w++[a]) := by
  cases w with
  | nil => simpa only [append_nil,replicate_succ'] using mono s (t+1) a
  | cons b w =>
    obtain ⟨k,l⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt (cap_grows s t))
    rw [l,←replicate_append_replicate,append_assoc (replicate (cap s t) a)]
    exact right_trap s t a ⟨b,by simp,fun e => h (mem_cons.mpr (.inl e.symm))⟩

theorem before (s : Bool) (t : Nat) {a : α} {xs u v : List α}
    (h : runs (cap s (t+1)) xs=u++v) (n : a∉v) :
    Contains s (pat (t+1)) (u++a::(v++replicate (cap s (t+1)) a)) := by
  by_cases z : v=[]
  · subst v
    simpa only [nil_append,append_nil,replicate_succ] using (mono s (t+1) a).around u []
  obtain ⟨b,i,j,x,y,l,p,rfl,rfl⟩ := cut_runs h z
  cases j with
  | zero => omega
  | succ j =>
    cases j with
    | zero =>
      obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le
        (show cap s t≤i by have := cap_grows s t;omega)
      have ab : a≠b := by intro f;subst a;exact n (by simp)
      have g := right_trap s t b (w:=replicate k b++[a]) ⟨a,by simp,ab⟩
      rw [e,←replicate_append_replicate]
      simpa [append_assoc,-replicate_append_replicate] using g.around x (y++replicate (cap s (t+1)) a)
    | succ j =>
      rw [replicate_succ,replicate_succ,cons_append,cons_append] at n ⊢
      have g := left_trap s t (a:=a) (b:=b) (w:=replicate j b++y)
        (fun e => n (mem_cons.mpr (.inl e)))
        (fun h => n (mem_cons_of_mem _ (mem_cons_of_mem _ h)))
      simpa [append_assoc] using g.around (x++replicate i b) []

theorem extremal (s : Bool) (t n : Nat) :
    Extremal s (pat (t+1)) (terminal s (t+1) n) := by
  refine ⟨terminal_avoids _ _ _,?_⟩
  intro u v h a
  obtain ⟨l,r,_,e,nl,nr⟩ := single_run (nodup_finRange n) (mem_finRange a) (cap s (t+1))
  rw [terminal,e] at h
  rcases append_eq_append_iff.mp h with ⟨z,rfl,d⟩|⟨z,d,rfl⟩
  · rcases append_eq_append_iff.mp d with ⟨w,rfl,g⟩|⟨w,g,rfl⟩
    · rw [g] at nr
      have t' := after s t a (w:=w) (fun p => nr (mem_append.mpr (.inl p)))
      simpa [append_assoc] using t'.around (runs (cap s (t+1)) l) v
    · have t' := inside_insert s (t+1) a g
      simpa [append_assoc] using t'.around (runs (cap s (t+1)) l) (runs (cap s (t+1)) r)
  · rw [d] at nl
    have t' := before s t (a:=a) d (fun p => nl (mem_append.mpr (.inr p)))
    simpa [append_assoc] using t'.around [] (runs (cap s (t+1)) r)
end Patterns
