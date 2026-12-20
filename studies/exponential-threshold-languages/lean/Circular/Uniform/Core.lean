import Std

namespace Uniform

abbrev Bits := Nat → Bool
abbrev State := Nat → Nat
abbrev States := Nat → State

/-- Alphabet slots run from 0 through a. Slot a is hidden. -/
structure Perm (a : Nat) (v : State) : Prop where
  bound : ∀ x, x ≤ a → v x ≤ a
  inj : ∀ x y, x ≤ a → y ≤ a → v x = v y → x = y
  onto : ∀ y, y ≤ a → ∃ x, x ≤ a ∧ v x = y

def tau (a : Nat) (b : Bool) (x : Nat) : Nat :=
  if x + 1 < a then x+1
  else if x < a then (if b then a else 0)
  else if b then 0 else a

theorem tau_perm (a : Nat) (ha : 0 < a) (b : Bool) : Perm a (tau a b) := by
  constructor
  · intro x _
    unfold tau
    repeat' split
    all_goals omega
  · intro x y hx hy eq
    unfold tau at eq
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] at eq
    all_goals repeat' split at eq
    all_goals omega
  · intro y hy
    by_cases hz : y = 0
    · subst y
      cases b
      · exact ⟨a-1, by omega, by simp [tau, show a-1+1 = a by omega, show a-1 < a by omega]⟩
      · exact ⟨a, by omega, by simp [tau]⟩
    by_cases he : y = a
    · subst y
      cases b
      · exact ⟨a, by omega, by simp [tau]⟩
      · exact ⟨a-1, by omega, by simp [tau, show a-1+1 = a by omega, show a-1 < a by omega]⟩
    exact ⟨y-1, by omega, by rw [tau, ite_eq_left (by omega)]; omega⟩

theorem Perm.comp {a : Nat} {v w : State} (hv : Perm a v) (hw : Perm a w) :
    Perm a (fun x => v (w x)) where
  bound x hx := hv.bound _ (hw.bound x hx)
  inj x y hx hy h := hw.inj _ _ hx hy (hv.inj _ _ (hw.bound x hx) (hw.bound y hy) h)
  onto y hy := by
    obtain ⟨z,hz,he⟩ := hv.onto y hy
    obtain ⟨x,hx,hz'⟩ := hw.onto z hz
    exact ⟨x,hx,(congrArg v hz').trans he⟩

def flow (a : Nat) (u : Bits) : States
  | 0 => id
  | i+1 => fun x => flow a u i (tau a (u i) x)

theorem flow_perm {a : Nat} (ha : 0 < a) (u : Bits) (i : Nat) :
    Perm a (flow a u i) := by
  induction i with
  | zero => exact ⟨fun _ h => h, fun _ _ _ _ h => h, fun y h => ⟨y,h,rfl⟩⟩
  | succ i ih => exact ih.comp (tau_perm a ha (u i))

structure Tracks (a : Nat) (u : Bits) (s : States) : Prop where
  bij : ∀ i, Perm a (s i)
  step : ∀ i x, x ≤ a → s (i+1) x = s i (tau a (u i) x)

def Match {α : Type} (w : Nat → α) (i p len : Nat) : Prop :=
  ∀ j, j < len → w (i+j) = w (i+p+j)

def read (s : States) (i : Nat) := s i 0

def Good (a m : Nat) (s : States) : Prop :=
  ∀ i p : Nat, 0 < p → p < m → ¬ Match (read s) i p (p/a+1)

structure Loop (a m : Nat) (u : Bits) (s : States) : Prop extends Tracks a u s where
  per : ∀ i, u (i+m) = u i
  ret : ∀ i x, x ≤ a → s (i+m) x = s i x

/-- The bits of a block are stored from least significant to most significant.
The original relabellings use five-bit fields. The wider intermediate
certificates above 32 letters use nine-bit fields. -/
structure Config where
  a : Nat
  q : Nat
  m : Nat
  seed : Nat
  zero : Nat
  one : Nat
  rel : Nat

namespace Config

def word (c : Config) (b : Bool) := if b then c.one else c.zero
def block (c : Config) (b : Bool) : Bits := (c.word b).testBit
def ren (c : Config) (i : Nat) :=
  if c.a < 32 then (c.rel >>> (5*i)) % 32 else (c.rel >>> (9*i)) % 512
def base (c : Config) : Bits := fun i => c.seed.testBit (i % c.m)
def start (c : Config) : States := fun i => flow c.a c.base (i % c.m)
def expand (c : Config) (u : Bits) : Bits := fun i => c.block (u (i/c.q)) (i%c.q)
def lift (c : Config) (u : Bits) (s : States) : States := fun i x =>
  s (i/c.q) (c.ren (flow c.a (c.block (u (i/c.q))) (i%c.q) x))

structure Algebra (c : Config) : Prop where
  apos : 0 < c.a
  qge : 2 ≤ c.q
  mpos : 0 < c.m
  renBound : ∀ x : Fin (c.a+1), c.ren x.val ≤ c.a
  renInj : ∀ x y : Fin (c.a+1), c.ren x.val = c.ren y.val → x.val = y.val
  renOnto : ∀ y : Fin (c.a+1), ∃ x : Fin (c.a+1), c.ren x.val = y.val
  cross : ∀ b : Bool, ∀ x : Fin (c.a+1),
    tau c.a b (c.ren x.val) = c.ren (flow c.a (c.block b) c.q x.val)
  closed : ∀ x : Fin (c.a+1), flow c.a c.base c.m x.val = x.val
  distinct : ∃ i : Fin c.q, c.block false i.val ≠ c.block true i.val

variable {c : Config}

theorem Algebra.qpos (h : c.Algebra) : 0 < c.q := by have := h.qge; omega

theorem Algebra.ren_perm (h : c.Algebra) : Perm c.a c.ren where
  bound x hx := h.renBound ⟨x,by omega⟩
  inj x y hx hy := h.renInj ⟨x,by omega⟩ ⟨y,by omega⟩
  onto y hy := by
    obtain ⟨x,hx⟩ := h.renOnto ⟨y,by omega⟩
    exact ⟨x.val, by omega, hx⟩

theorem base_loop (h : c.Algebra) : Loop c.a c.m c.base c.start := by
  refine ⟨⟨fun i => flow_perm h.apos _ _, ?_⟩, ?_, ?_⟩
  · intro i x hx
    have lt := Nat.mod_lt i h.mpos
    unfold start
    rw [← Nat.mod_add_mod i c.m 1]
    change flow c.a c.base _ x = flow c.a c.base (i%c.m) (tau c.a (c.base i) x)
    have same : c.base i = c.base (i%c.m) := by simp [base]
    rw [same, ← show flow c.a c.base (i%c.m + 1) x =
      flow c.a c.base (i%c.m) (tau c.a (c.base (i%c.m)) x) from rfl]
    by_cases last : i%c.m + 1 = c.m
    · rw [last, Nat.mod_self]
      exact (h.closed ⟨x,by omega⟩).symm
    · rw [Nat.mod_eq_of_lt (by omega)]
  · intro i
    simp [base]
  · intro i x _
    simp [start]

theorem lift_loop (h : c.Algebra) {m : Nat} {u : Bits} {s : States}
    (hu : Loop c.a m u s) : Loop c.a (c.q*m) (c.expand u) (c.lift u s) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro i
    exact (hu.bij _).comp (h.ren_perm.comp (flow_perm h.apos _ _))
  · intro i x hx
    have hi := Nat.mod_lt i h.qpos
    have add : (i+1)/c.q = i/c.q + (i%c.q+1)/c.q := by
      calc
        _ = (c.q*(i/c.q) + (i%c.q+1)) / c.q := by rw [← Nat.add_assoc, Nat.div_add_mod]
        _ = _ := Nat.mul_add_div h.qpos _ _
    unfold lift expand
    rw [add, ← Nat.mod_add_mod i c.q 1]
    by_cases last : i%c.q+1 = c.q
    · rw [last, Nat.div_self h.qpos, Nat.mod_self, flow]
      have eq := h.cross (u (i/c.q)) ⟨x, by omega⟩
      change tau c.a _ (c.ren x) = c.ren (flow c.a _ c.q x) at eq
      rw [id_eq, hu.step _ _ (h.ren_perm.bound _ hx), eq]
      exact congrArg (fun j => s (i/c.q) (c.ren (flow c.a (c.block (u (i/c.q))) j x))) last.symm
    · have lt : i%c.q+1 < c.q := by omega
      rw [Nat.div_eq_of_lt lt, Nat.add_zero, Nat.mod_eq_of_lt lt, flow]
  · intro i
    unfold expand
    rw [Nat.add_mul_div_left _ _ h.qpos, Nat.add_mul_mod_self_left, hu.per]
  · intro i x hx
    unfold lift
    rw [Nat.add_mul_div_left _ _ h.qpos, Nat.add_mul_mod_self_left, hu.per,
      hu.ret _ _ (h.ren_perm.bound _ ((flow_perm h.apos _ _).bound _ hx))]

end Config
end Uniform
