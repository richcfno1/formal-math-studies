import Lower

open List
namespace MonoStack

/-- Direct graph of the journal's algorithm. The head of s is stack top.
At end of input, unload the entire stack from top to bottom. -/
inductive Machine : Word → Word → Word → Prop where
  | finish (s) : Machine s [] s
  | push {s p o : Word} {x : ℤ} (h : Admissible (x::s))
      (next : Machine (x::s) p o) : Machine s (x::p) o
  | pop {s p o : Word} {x a : ℤ} (h : ¬ Admissible (x::a::s))
      (next : Machine s (x::p) o) : Machine (a::s) (x::p) (a::o)

theorem valid_machine {s p : Word} (hs : Mono s) (d : (p++s).Nodup) :
    Machine s p (run s p) := by
  cases p with
  | nil => exact .finish _
  | cons x p =>
    have h := perm_middle.nodup_iff.mpr (show (x::(p++s)).Nodup from d)
    have hd := (nodup_append.mp h).2.1
    by_cases f : Fits x s
    · rw [push f]
      exact .push ((fits_iff hs hd).mp f) (valid_machine (mono_push hs hd f) h)
    · cases s with
      | nil => exact False.elim (f trivial)
      | cons a s =>
        rw [pop f]
        exact .pop (mt (fits_iff hs hd).mpr f) (valid_machine (mono_tail hs)
          (nodup_cons.mp (perm_middle.nodup_iff.mp d)).2)
termination_by 2*p.length + s.length
decreasing_by
  all_goals subst_vars
  all_goals simp
  omega

theorem unique_machine {s p o u : Word} (h : Machine s p o) (e : Machine s p u) :
    o = u := by
  induction h generalizing u with
  | finish => cases e; rfl
  | push f _ ih =>
    cases e with
    | push _ next => exact ih next
    | pop nf _ => contradiction
  | pop nf _ ih =>
    cases e with
    | push f _ => contradiction
    | pop _ next => rw [ih next]

theorem machine_iff {p o : Word} (h : p.Nodup) : Machine [] p o ↔ t p = o := by
  have hw : Machine [] p (t p) := valid_machine (.inl (by simp [Asc])) (by simpa)
  exact ⟨unique_machine hw,fun e => e ▸ hw⟩

def StackRule (f : Word → Word) := ∀ p : Word, p.Nodup → Machine [] p (f p)

theorem t_rule : StackRule t := fun _ h => (machine_iff h).mpr rfl

theorem iterate_pass {f : Word → Word} (hf : StackRule f) {p : Word} (d : p.Nodup)
    (k : ℕ) : f^[k] p = pass p k := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply,← (machine_iff d).mp (hf p d),pass_step]
    exact ih ((t_perm p).nodup_iff.mpr d)

end MonoStack
