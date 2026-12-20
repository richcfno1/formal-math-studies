module

public import Std

/-!
Independent finite-word specification. Only Std is imported.
The circular factors are obtained by the literal split u ++ v ↦ v ++ u.
The period test compares entire prefix and suffix lists. The predicate on
the exponent is evaluated only at the *least* positive period.
-/
@[expose] public section

namespace Repetition

abbrev Word (k : Nat) := List (Fin k)
abbrev Test := Nat → Nat → Prop
variable {k m : Nat} {T : Test}

/-- There is no upper restriction on p in this definition. -/
def Period (x : Word k) (p : Nat) : Prop :=
  0 < p ∧ x.take (x.length - p) = x.drop p

def LeastPeriod (x : Word k) (p : Nat) : Prop :=
  Period x p ∧ ∀ q, Period x q → p ≤ q

def Factor (x w : Word k) : Prop :=
  ∃ left right : Word k, w = left ++ x ++ right

def Conjugate (w z : Word k) : Prop :=
  ∃ u v : Word k, w = u ++ v ∧ z = v ++ u

def LinearFree (T : Test) (w : Word k) : Prop :=
  ∀ x, Factor x w → 0 < x.length → ∀ p, LeastPeriod x p → T x.length p

def CircularFree (T : Test) (w : Word k) : Prop :=
  ∀ z, Conjugate w z → LinearFree T z

def LinearLength (k m : Nat) (T : Test) : Prop :=
  ∃ w : Word k, w.length = m ∧ LinearFree T w

def CircleLength (k m : Nat) (T : Test) : Prop :=
  ∃ w : Word k, w.length = m ∧ CircularFree T w

/-- Positive lengths are explicit in these definitions. -/
def Linear (k : Nat) (T : Test) : Prop :=
  ∀ N : Nat, ∃ m, N < m ∧ LinearLength k m T

def Weak (k : Nat) (T : Test) : Prop :=
  ∀ N : Nat, ∃ m, N < m ∧ CircleLength k m T

def Intermediate (k : Nat) (T : Test) : Prop :=
  ∃ N : Nat, ∀ m, N < m → CircleLength k m T

def AcceptsLargerPeriod (T : Test) : Prop :=
  ∀ r p q : Nat, 0 < p → p ≤ q → T r p → T r q

theorem least_exists (x : Word k) (hx : 0 < x.length) : ∃ p, LeastPeriod x p := by
  have first : Period x x.length := ⟨hx, by simp⟩
  suffices ∀ n, Period x n → ∃ p, LeastPeriod x p from this _ first
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro h
    by_cases prev : ∃ q, q < n ∧ Period x q
    · obtain ⟨q,lt,ok⟩ := prev
      exact ih q lt ok
    exact ⟨n,h,fun q ok => Nat.le_of_not_lt (fun lt => prev ⟨q,lt,ok⟩)⟩

theorem least_unique {x : Word k} {p q : Nat} (hp : LeastPeriod x p)
    (hq : LeastPeriod x q) : p = q :=
  Nat.le_antisymm (hp.2 _ hq.1) (hq.2 _ hp.1)

theorem least_test_iff (mono : AcceptsLargerPeriod T) (x : Word k) (hx : 0 < x.length) :
    (∀ p, LeastPeriod x p → T x.length p) ↔
    (∀ p, p ≤ x.length → Period x p → T x.length p) := by
  constructor
  · intro h q _ hq
    obtain ⟨p,hp⟩ := least_exists x hx
    exact mono _ _ _ hp.1.1 (hp.2 _ hq) (h p hp)
  · intro h p hp
    exact h _ (hp.2 _ ⟨hx, by simp⟩) hp.1

/-- A finite consecutive reading of a stream. -/
def seg (f : Nat → Fin k) (i r : Nat) : Word k :=
  List.ofFn (fun j : Fin r => f (i+j.val))

@[simp] theorem seg_len (f : Nat → Fin k) (i r : Nat) : (seg f i r).length = r := by
  simp [seg]

theorem seg_cat (f : Nat → Fin k) (i r s : Nat) :
    seg f i (r+s) = seg f i r ++ seg f (i+r) s := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  by_cases small : j < r
  · rw [List.getElem_append_left (by simpa using small)]
    simp [seg]
  · rw [List.getElem_append_right (by simp; omega)]
    simp only [seg,List.getElem_ofFn,List.length_ofFn]
    congr 1
    omega

theorem seg_period (f : Nat → Fin k) (i r p : Nat) :
    Period (seg f i r) p ↔ 0 < p ∧
      ∀ j, j+p < r → f (i+j) = f (i+p+j) := by
  unfold Period
  rw [seg_len]
  apply and_congr_right
  intro _
  constructor
  · intro e j hj
    have h : ((seg f i r).take (r-p)).length > j := by simp; omega
    have h' : ((seg f i r).drop p).length > j := by simp; omega
    have eq := congrArg (fun w : Word k => w[j]?) e
    rw [List.getElem?_eq_getElem h, List.getElem?_eq_getElem h',
        List.getElem_take, List.getElem_drop] at eq
    simpa only [seg, List.getElem_ofFn, Option.some.injEq,Nat.add_assoc] using eq
  · intro eq
    apply List.ext_getElem (by simp)
    intro j _ hj
    rw [List.getElem_take, List.getElem_drop]
    simp only [List.length_drop, seg_len] at hj
    simpa only [seg, List.getElem_ofFn, Nat.add_assoc] using eq j (by omega)

theorem split_at (f : Nat → Fin k) (i m : Nat) (u v : Word k)
    (h : seg f i m = u ++ v) :
    u = seg f i u.length ∧ v = seg f (i+u.length) v.length := by
  have len := congrArg List.length h
  simp only [seg_len,List.length_append] at len
  rw [len,seg_cat] at h
  exact List.append_inj h.symm (by simp)

theorem factors (f : Nat → Fin k) (i m : Nat) (x : Word k) :
    Factor x (seg f i m) ↔
    ∃ j r, j+r ≤ m ∧ x = seg f (i+j) r := by
  constructor
  · rintro ⟨l,t,h⟩
    have len := congrArg List.length h
    simp only [seg_len,List.length_append] at len
    rw [List.append_assoc] at h
    have e := (split_at f i m l (x++t) h).2
    exact ⟨l.length,x.length,by omega,(split_at _ _ _ x t e.symm).1⟩
  · rintro ⟨j,r,le,rfl⟩
    refine ⟨seg f i j,seg f (i+j+r) (m-(j+r)),?_⟩
    conv => lhs; rw [show m=j+r+(m-(j+r)) by omega,seg_cat,seg_cat]
    rw [Nat.add_assoc i j r]

def Repeats (f : Nat → Fin k) (m : Nat) : Prop := ∀ i, f (i+m) = f i

theorem turns (f : Nat → Fin k) (per : Repeats f m) (z : Word k) :
    Conjugate (seg f 0 m) z ↔ ∃ i, i ≤ m ∧ z = seg f i m := by
  have turn (j : Nat) (hj : j ≤ m) :
      seg f j m = seg f j (m-j) ++ seg f 0 j := by
    have close : seg f m j = seg f 0 j := by
      apply List.ext_getElem (by simp)
      intro l _ _
      simp only [seg,List.getElem_ofFn,Nat.zero_add]
      rw [Nat.add_comm m,per]
    conv => lhs; rw [show m = m-j+j by omega,seg_cat]
    rw [show j+(m-j) = m by omega,close]
  constructor
  · rintro ⟨u,v,e,rfl⟩
    have len := congrArg List.length e
    simp only [seg_len,List.length_append] at len
    obtain ⟨eu,ev⟩ := split_at f 0 m u v e
    have l : u.length ≤ m := by omega
    refine ⟨u.length,l,?_⟩
    rw [turn _ l,show m-u.length = v.length by omega]
    rw [Nat.zero_add] at ev
    exact (congrArg (· ++ u) ev).trans (congrArg (seg f u.length v.length ++ ·) eu)
  · rintro ⟨j,hj,rfl⟩
    refine ⟨seg f 0 j,seg f j (m-j),?_,turn _ hj⟩
    conv => lhs; rw [show m=j+(m-j) by omega,seg_cat]
    rw [Nat.zero_add]

theorem any_turn (f : Nat → Fin k) (per : Repeats f m) (i : Nat) :
    Conjugate (seg f 0 m) (seg f i m) := by
  by_cases zero : m = 0
  · subst m
    exact (turns f per _).mpr ⟨0,by omega,by simp [seg]⟩
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hi : i ≤ m
    · exact (turns f per _).mpr ⟨i,hi,rfl⟩
    have e : seg f i m = seg f (i-m) m := by
      apply List.ext_getElem (by simp)
      intro j _ _
      simp only [seg,List.getElem_ofFn]
      rw [show i+j=i-m+j+m by omega,per]
    rw [e]
    exact ih _ (by omega)

def repeatWord (hk : 0 < k) (w : Word k) (i : Nat) : Fin k :=
  w.getD (i%w.length) ⟨0,hk⟩

theorem repeat_spec (hk : 0 < k) (w : Word k) :
    Repeats (repeatWord hk w) w.length ∧ seg (repeatWord hk w) 0 w.length = w := by
  constructor
  · intro i
    simp only [repeatWord,Nat.add_mod_right]
  · apply List.ext_getElem (by simp)
    intro j _ hj
    simp only [seg,List.getElem_ofFn,repeatWord,Nat.zero_add,Nat.mod_eq_of_lt hj,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,Option.getD_some]


/-- Exact description for every start, including words shorter than a period. -/
def Pass (T : Test) (f : Nat → Fin k) (i r : Nat) :=
  ∀ p : Nat, 0 < p → p ≤ r →
    (∀ j, j+p < r → f (i+j) = f (i+p+j)) → T r p

theorem pass_iff (mono : AcceptsLargerPeriod T) (f : Nat → Fin k) (i r : Nat) :
    Pass T f i r ↔
    (0 < (seg f i r).length → ∀ p, LeastPeriod (seg f i r) p → T (seg f i r).length p) := by
  constructor
  · intro ok hr
    apply (least_test_iff mono _ hr).mpr
    intro p le per
    rw [seg_len] at le ⊢
    obtain ⟨pos,eq⟩ := (seg_period f i r p).mp per
    exact ok p pos le eq
  · intro ok p hp le eq
    have hpos : 0 < (seg f i r).length := by simp; omega
    have key := (least_test_iff mono _ hpos).mp (ok hpos) p (by simpa using le)
      ((seg_period f i r p).mpr ⟨hp,eq⟩)
    simpa using key

theorem linear_word_iff (mono : AcceptsLargerPeriod T) (f : Nat → Fin k) (i m : Nat) :
    LinearFree T (seg f i m) ↔ ∀ j r, j+r ≤ m → Pass T f (i+j) r := by
  constructor
  · intro ok j r le
    apply (pass_iff mono _ _ _).mpr
    exact ok _ ((factors f i m _).mpr ⟨j,r,le,rfl⟩)
  · intro ok x fact
    obtain ⟨j,r,le,rfl⟩ := (factors f i m _).mp fact
    exact (pass_iff mono _ _ _).mp (ok _ _ le)

theorem circular_word_iff (mono : AcceptsLargerPeriod T)
    (f : Nat → Fin k) (per : Repeats f m) :
    CircularFree T (seg f 0 m) ↔ ∀ i r, r ≤ m → Pass T f i r := by
  constructor
  · intro ok i r le
    have a := (linear_word_iff mono f i m).mp (ok _ (any_turn f per i)) 0 r (by omega)
    simpa using a
  · intro ok z rot
    obtain ⟨i,_,rfl⟩ := (turns f per _).mp rot
    apply (linear_word_iff mono f i m).mpr
    exact fun j r le => ok _ _ (by omega)

theorem linear_length_iff (hk : 0 < k) (mono : AcceptsLargerPeriod T) (m : Nat) :
    LinearLength k m T ↔ ∃ f : Nat → Fin k, ∀ i r p, i+r ≤ m → 0 < p → p ≤ r →
      (∀ j, j+p < r → f (i+j) = f (i+p+j)) → T r p := by
  constructor
  · rintro ⟨w,rfl,ok⟩
    obtain ⟨_,e⟩ := repeat_spec hk w
    rw [← e] at ok
    refine ⟨repeatWord hk w,fun i r p bound => ?_⟩
    have h := (linear_word_iff mono _ _ _).mp ok i r bound
    rw [Nat.zero_add] at h
    exact h p
  · rintro ⟨f,h⟩
    refine ⟨seg f 0 m,seg_len _ _ _,(linear_word_iff mono f 0 m).mpr ?_⟩
    intro i r le
    rw [Nat.zero_add]
    exact fun p => h i r p le

theorem circle_length_iff (hk : 0 < k) (mono : AcceptsLargerPeriod T) (m : Nat) :
    CircleLength k m T ↔ ∃ f : Nat → Fin k, (∀ i, f (i+m) = f i) ∧
      ∀ i r p, r ≤ m → 0 < p → p ≤ r →
        (∀ j, j+p < r → f (i+j) = f (i+p+j)) → T r p := by
  constructor
  · rintro ⟨w,rfl,ok⟩
    obtain ⟨per,e⟩ := repeat_spec hk w
    rw [← e] at ok
    exact ⟨_,per,fun i r p le => (circular_word_iff mono _ per).mp ok i r le p⟩
  · rintro ⟨f,per,h⟩
    exact ⟨seg f 0 m,seg_len _ _ _,(circular_word_iff mono f per).mpr
      (fun i r le p => h i r p le)⟩

theorem often_iff {P Q : Nat → Prop} (same : ∀ m, P m ↔ Q m) :
    (∀ N, ∃ m, N < m ∧ P m) ↔ ∀ N, ∃ m, N ≤ m ∧ Q m := by
  constructor
  · intro h N
    obtain ⟨m,le,y⟩ := h N
    exact ⟨m,by omega,(same m).mp y⟩
  · intro h N
    obtain ⟨m,le,y⟩ := h (N+1)
    exact ⟨m,by omega,(same m).mpr y⟩

theorem eventually_iff {P Q : Nat → Prop} (same : ∀ m, P m ↔ Q m) :
    (∃ N, ∀ m, N < m → P m) ↔ ∃ N, ∀ m, N ≤ m → Q m := by
  constructor
  · rintro ⟨N,h⟩
    exact ⟨N+1,fun m le => (same m).mp (h m le)⟩
  · rintro ⟨N,h⟩
    exact ⟨N,fun m le => (same m).mpr (h m (by omega))⟩

end Repetition
