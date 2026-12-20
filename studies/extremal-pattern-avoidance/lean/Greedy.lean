import Extremal
import Binary
namespace Patterns
open List
variable {n : Nat} {s : Bool} {p : Pattern}

abbrev Word (n : Nat) := List (Fin n)

/-- A factorization names a gap. Maximize its left length, then minimize the letter. -/
def Greedy (s : Bool) (p : Pattern) (w w' : Word n) :=
  ∃ u v a, w=u++v ∧ w'=u++a::v ∧ Avoid s p w' ∧
    ∀ x y b, w=x++y → Avoid s p (x++b::y) →
      x.length≤u.length ∧ (x.length=u.length → a≤b)

inductive Steps (s : Bool) (p : Pattern) : Word n → Nat → Word n → Prop
  | done (w : Word n) : Steps s p w 0 w
  | step {w u v m} : Greedy s p w u → Steps s p u m v → Steps s p w (m+1) v

def Infinite (s : Bool) (p : Pattern) (w : Word n) :=
  ∃ f : Nat → Word n, f 0=w ∧ ∀ i, Greedy s p (f i) (f (i+1))

/-- Convergence means eventual agreement with each finite prefix of a single infinite word. -/
def Limit (f : Nat → Word n) (g : Nat → Fin n) :=
  ∀ k : Nat, ∃ N, ∀ i≥N, (f i).take k=(range k).map g

def InfiniteLimit (s : Bool) (p : Pattern) (w : Word n) :=
  ∃ f : Nat → Word n, f 0=w ∧ (∀ i, Greedy s p (f i) (f (i+1))) ∧
    ∃ g, Limit f g ∧ ∀ g', Limit f g' → g'=g

def Conjecture16 (s : Bool) := ∀ p : Pattern, p≠[] →
  ∀ k, Index s p k → ∀ n, k≤n → ∀ h : 0<n, InfiniteLimit s p [(⟨0,h⟩ : Fin n)]

theorem Greedy.unique {w u v : Word n} (f : Greedy s p w u) (g : Greedy s p w v) : u=v := by
  obtain ⟨a,b,c,e,rfl,t,j⟩ := f
  obtain ⟨x,y,z,h,rfl,l,k⟩ := g
  have q := Nat.le_antisymm (j x y z h l).1 (k a b c e t).1
  have r := Fin.le_antisymm ((j x y z h l).2 q) ((k a b c e t).2 q.symm)
  obtain ⟨rfl,rfl⟩ := append_inj (h.symm.trans e) q
  rw [r]

theorem Steps.stops {u v : Word n} {m : Nat} (h : Steps s p u m v) (t : Extremal s p v) :
    ¬Infinite s p u := by
  induction h with
  | done w =>
    rintro ⟨f,rfl,g⟩
    obtain ⟨x,y,b,e,q,a,_⟩ := g 0
    exact a (q.symm ▸ t.2 x y e b)
  | step d _ ih =>
    rintro ⟨f,rfl,g⟩
    exact ih t ⟨fun i => f (i+1),(g 0).unique d,fun i => g (i+1)⟩

theorem before_suffix {a b : Fin n} {x y u v : Word n} {L : Nat}
    (e : x++replicate L b++y=u++a::v) (l : 0<L)
    (h : b∉a::v) : ∃ z, u=x++replicate L b++z ∧ y=z++a::v := by
  rcases append_eq_append_iff.mp e with g|⟨z,t,r⟩
  · exact g
  cases z with
  | nil => exact ⟨[],by simpa using t.symm,by simpa using r.symm⟩
  | cons c z =>
    have p : b∈c::z := by
      have v := congrArg reverse t
      cases L with
      | zero => omega
      | succ L =>
        rw [replicate_succ',←append_assoc,reverse_append,reverse_append (as:=u)] at v
        have g : b∈(c::z).reverse := by
          have n : (c::z).reverse≠[] := by simp
          obtain ⟨i,w,j⟩ := exists_cons_of_ne_nil n
          rw [j] at v ⊢
          exact mem_cons.mpr (.inl (cons.inj v).1)
        exact mem_reverse.mp g
    exact False.elim (h (r.symm ▸ mem_append.mpr (.inl p)))

theorem blocked {t : Nat} {u v : Word n} {a b : Fin n}
    (e : terminal s (t+1) n=u++a::v) (h : b<a) : Contains s (pat (t+1)) (u++[b]) := by
  have d := runs_sorted (pairwise_lt_finRange n) (cap s (t+1))
  change (terminal s (t+1) n).Pairwise (·≤·) at d
  rw [e,pairwise_append] at d
  have f := (pairwise_cons.mp d.2.1).1
  have j : b∉a::v := by
    intro q
    rcases mem_cons.mp q with rfl|l
    · omega
    · have := f b l
      omega
  obtain ⟨l,r,_,g,_,nr⟩ := single_run (nodup_finRange n) (mem_finRange b) (cap s (t+1))
  rw [terminal,g,←append_assoc] at e
  obtain ⟨z,rfl,p⟩ := before_suffix e (by have := short_cap s (t+1);omega) j
  rw [p] at nr
  have k := after s t b (w:=z) (fun h => nr (mem_append.mpr (.inl h)))
  simpa [append_assoc] using k.around (runs (cap s (t+1)) l) []

theorem next {t : Nat} {u v : Word n} {a : Fin n}
    (e : terminal s (t+1) n=u++a::v) : Greedy s (pat (t+1)) u (u++[a]) := by
  refine ⟨u,[],a,(append_nil _).symm,rfl,?_,?_⟩
  · exact (terminal_avoids _ _ _).part ⟨[],v,by simpa using e.symm⟩
  intro x y b j k
  have l := congrArg length j
  rw [length_append] at l
  refine ⟨by omega,?_⟩
  intro m
  have u : y=[] := by rw [←length_eq_zero_iff];omega
  subst y
  rw [append_nil] at j
  subst x
  exact Classical.byContradiction (fun h => k (blocked e (Fin.not_le.mp h)))

theorem traverse {t : Nat} {u v : Word n} (e : terminal s (t+1) n=u++v) :
    Steps s (pat (t+1)) u v.length (terminal s (t+1) n) := by
  induction v generalizing u with
  | nil =>
    rw [append_nil] at e
    rw [e]
    exact .done _
  | cons a v ih =>
    exact .step (next e) (ih (e.trans (append_cons _ _ _)))

theorem from_first (s : Bool) (t : Nat) (n : Nat) (h : 0<n) :
    Steps s (pat (t+1)) [(⟨0,h⟩ : Fin n)] (n*cap s (t+1)-1) (terminal s (t+1) n) := by
  cases n with
  | zero => omega
  | succ n =>
    have e : ∃ v, terminal s (t+1) (n+1)=[0]++v := by
      rw [terminal,finRange_succ,runs_cons]
      have f := short_cap s (t+1)
      cases p : cap s (t+1) with
      | zero => omega
      | succ k => rw [replicate_succ];exact ⟨_,rfl⟩
    obtain ⟨v,e⟩ := e
    have g := congrArg length e
    rw [terminal_length,length_append,length_singleton] at g
    rw [show (n+1)*cap s (t+1)-1=v.length by omega]
    exact traverse e
end Patterns
