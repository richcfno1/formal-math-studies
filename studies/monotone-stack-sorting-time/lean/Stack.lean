import Mathlib.Data.List.Sort
import Mathlib.Data.Finset.Max

open List
namespace MonoStack

abbrev Word := List ℤ
abbrev Asc (p : Word) := p.Pairwise (· < ·)
abbrev Desc (p : Word) := p.Pairwise (· > ·)
def Mono (p : Word) := Asc p ∨ Desc p
def Small (a : ℤ) (s : Word) := ∀ b ∈ s, a < b
def Large (a : ℤ) (s : Word) := ∀ b ∈ s, b < a
def Endpt (a : ℤ) (s : Word) := Small a s ∨ Large a s
def First (p : Word) (a : ℤ) := ∃ s, p = a :: s
def Last (p : Word) (a : ℤ) := ∃ s, p = s ++ [a]
def Lead (p : Word) := ∃ a s, p = a :: s ∧ Endpt a s
def Tail (p : Word) := ∃ a s, p = s ++ [a] ∧ Endpt a s

theorem mono_cons {a : ℤ} {p : Word} (h : Mono (a :: p)) : Endpt a p := by
  rcases h with h|h
  · exact .inl (pairwise_cons.mp h).1
  · exact .inr (pairwise_cons.mp h).1

theorem mono_length {p : Word} (h : p.Nodup) (l : p.length ≤ 2) : Mono p := by
  match p with
  | [] => exact .inl (by simp [Asc])
  | [a] => exact .inl (by simp [Asc])
  | a::b::p =>
    have : p = [] := by simpa using l
    subst p
    simp [Mono,Asc,Desc]
    simp at h
    omega

theorem mono_reverse (p : Word) : Mono p.reverse ↔ Mono p := by
  simp only [Mono,Asc,Desc,pairwise_reverse]
  exact or_comm

/-- Containing both the increasing and decreasing patterns of length two
is forbidden. Pattern occurrences are subsequences in stack order. -/
def Admissible (p : Word) : Prop :=
  ¬ ((∃ a b, [a,b] <+ p ∧ a < b) ∧ (∃ a b, [a,b] <+ p ∧ b < a))

theorem admissible_iff {p : Word} (h : p.Nodup) : Admissible p ↔ Mono p := by
  constructor
  · intro h'
    by_cases u : ∃ a b, [a,b] <+ p ∧ b < a
    · right
      refine pairwise_of_forall_sublist fun {a b} hab => ?_
      have ht := pairwise_iff_forall_sublist.mp h hab
      have : ¬ a < b := fun e => h' ⟨⟨a,b,hab,e⟩,u⟩
      omega
    · left
      refine pairwise_of_forall_sublist fun {a b} hab => ?_
      have ht := pairwise_iff_forall_sublist.mp h hab
      have : ¬ b < a := fun e => u ⟨a,b,hab,e⟩
      omega
  · rintro (ha|hd) ⟨⟨a,b,hab,hlt⟩,c,d,hcd,hgt⟩
    · exact (not_lt_of_gt hgt) (pairwise_iff_forall_sublist.mp ha hcd)
    · exact (not_lt_of_gt hlt) (pairwise_iff_forall_sublist.mp hd hab)

/-- Stack top at head. An incoming entry must continue the direction. -/
def Fits (x : ℤ) : Word → Prop
  | [] | [_] => True
  | a::b::_ => (x < a ∧ a < b) ∨ (b < a ∧ a < x)

instance (x : ℤ) (s : Word) : Decidable (Fits x s) := by
  match s with
  | [] | [_] | _::_::_ => simp only [Fits]; infer_instance

theorem fits_iff {s : Word} {x : ℤ} (hs : Mono s) (hd : (x::s).Nodup) :
    Fits x s ↔ Admissible (x::s) := by
  rw [admissible_iff hd]
  match s with
  | [] | [_] => exact iff_of_true trivial (mono_length hd (by simp))
  | a::b::s =>
    simp only [Mono,Asc,Desc,pairwise_cons,mem_cons,forall_eq_or_imp,Fits] at *
    constructor
    · rintro (⟨u,v⟩|⟨u,v⟩)
      · rcases hs with h|h
        · exact Or.inl ⟨⟨u,lt_trans u v,fun y hy => lt_trans u (h.1.2 y hy)⟩,h⟩
        · exact False.elim ((not_lt_of_gt v) h.1.1)
      · rcases hs with h|h
        · exact False.elim ((not_lt_of_gt u) h.1.1)
        · exact Or.inr ⟨⟨v,lt_trans u v,fun y hy => lt_trans (h.1.2 y hy) v⟩,h⟩
    · rintro (h|h)
      · exact .inl ⟨h.1.1,h.2.1.1⟩
      · exact .inr ⟨h.2.1.1,h.1.1⟩

/-- Popped prefix and residual stack before pushing x. -/
def trim (x : ℤ) : Word → Word × Word
  | [] => ([],[])
  | a::s => if Fits x (a::s) then ([],a::s) else
      let r := trim x s
      (a::r.1,r.2)

def scan (s : Word) : Word → Word × Word
  | [] => ([],s)
  | x::p => let r := trim x s
            let t := scan (x::r.2) p
            (r.1 ++ t.1, t.2)

def run (s p : Word) := (scan s p).1 ++ (scan s p).2
def t (p : Word) := run [] p

@[simp] theorem run_empty (s : Word) : run s [] = s := rfl

theorem run_cons (s p : Word) (a : ℤ) :
    run s (a::p) = (trim a s).1 ++ run (a::(trim a s).2) p := by
  simp only [run,scan,append_assoc]

theorem push {s p : Word} {x : ℤ} (h : Fits x s) :
    run s (x::p) = run (x::s) p := by
  rw [run_cons]
  cases s with
  | nil => rfl
  | cons a s => simp [trim,h]

theorem pop {s p : Word} {a x : ℤ} (h : ¬Fits x (a::s)) :
    run (a::s) (x::p) = a::run s (x::p) := by
  rw [run_cons,run_cons s p]
  simp [trim,h]

@[simp] theorem t_cons (x : ℤ) (p : Word) : t (x::p) = run [x] p :=
  push (by trivial)

theorem scan_append (s p q : Word) :
    scan s (p++q) =
      ((scan s p).1 ++ (scan (scan s p).2 q).1, (scan (scan s p).2 q).2) := by
  induction p generalizing s with
  | nil => rfl
  | cons a p ih => simp only [cons_append,scan,ih,append_assoc]

theorem run_append (s p q : Word) :
    run s (p++q) = (scan s p).1 ++ run (scan s p).2 q := by
  simp only [run,scan_append,append_assoc]

theorem trim_eq (s : Word) (x : ℤ) : (trim x s).1 ++ (trim x s).2 = s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    by_cases h : Fits x (a::s)
    · simp [trim,h]
    · simp [trim,h,ih]

theorem run_perm (s p : Word) : run s p ~ p ++ s := by
  induction p generalizing s with
  | nil => exact .refl _
  | cons a p ih =>
    rw [run_cons,cons_append]
    calc
      _ ~ (trim a s).1 ++ (p ++ a :: (trim a s).2) := (ih _).append_left _
      _ ~ (trim a s).1 ++ (a :: (p ++ (trim a s).2)) := perm_middle.append_left _
      _ ~ a :: ((trim a s).1 ++ (p ++ (trim a s).2)) := perm_middle
      _ ~ a :: (p ++ ((trim a s).1 ++ (trim a s).2)) := by
        rw [←append_assoc,←append_assoc]
        exact .cons _ (perm_append_comm.append_right _)
      _ = _ := by rw [trim_eq]

theorem t_perm (p : Word) : t p ~ p := by simpa [t] using run_perm [] p

@[simp] theorem t_length (p : Word) : (t p).length = p.length := (t_perm p).length_eq

end MonoStack
