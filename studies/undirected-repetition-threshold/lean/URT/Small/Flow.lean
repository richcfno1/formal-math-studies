import URT.Small.Test

namespace URT.Small

variable {k i p r : Nat} {t : Ternary} {s : States}

theorem rank_le (a : Sym) : rank a ≤ 2 := by
  unfold rank
  split <;> first | omega | split <;> omega

theorem tauPerm (hk : 4 ≤ k) (a : Sym) : Perm k (tau k a) := by
  have := rank_le a
  constructor
  · intro x h; unfold tau; split <;> first | omega | split <;> omega
  · intro x y hx hy e; unfold tau at e; repeat' split at e
    all_goals omega
  intro x h
  by_cases v : x < rank a
  · exact ⟨x,h,by rw [tau,ite_eq_left v]⟩
  by_cases u : x = rank a
  · exact ⟨k-1,by omega,by rw [tau,ite_eq_right (by omega),ite_eq_right (by omega),u]⟩
  exact ⟨x-1,by omega,by rw [tau,ite_eq_right (by omega),ite_eq_left (by omega)]; omega⟩

theorem Perm.comp {v w : State} (hv : Perm k v) (hw : Perm k w) :
    Perm k (fun x => v (w x)) where
  bound x hx := hv.bound _ (hw.bound x hx)
  inj x y hx hy h := hw.inj _ _ hx hy (hv.inj _ _ (hw.bound x hx) (hw.bound y hy) h)
  onto y hy := by
    obtain ⟨z,hz,he⟩ := hv.onto y hy
    obtain ⟨x,hx,hz'⟩ := hw.onto z hz
    exact ⟨x,hx,(congrArg v hz').trans he⟩

theorem runPerm (hk : 4 ≤ k) (t : Ternary) (n : Nat) : Perm k (run k t n) := by
  induction n with
  | zero => exact ⟨fun _ h => h,fun _ _ _ _ h => h,fun x h => ⟨x,h,rfl⟩⟩
  | succ n ih => exact ih.comp (tauPerm hk (t n))

structure Tracks (k : Nat) (t : Ternary) (s : States) : Prop where
  size : 4 ≤ k
  bij : ∀ i, Perm k (s i)
  step : ∀ i x, x < k → s (i+1) x = s i (tau k (t i) x)

theorem track (hk : 4 ≤ k) (t : Ternary) : Tracks k t (run k t) :=
  ⟨hk,runPerm hk _,fun _ _ _ => rfl⟩

def Same (k : Nat) (s : States) (i p : Nat) : Prop :=
  ∀ x, x < k → s i x = s (i+p) x

namespace Tracks

theorem advance (h : Tracks k t s) (i d x : Nat) (hx : 2 ≤ x) (lt : x+d < k) :
    s (i+d) x = s i (x+d) := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    have := rank_le (t (i+d))
    rw [← Nat.add_assoc, h.step _ _ (by omega), tau, ite_eq_right (by omega),ite_eq_left (by omega),
        ih _ (by omega) (by omega), show x+1+d=x+(d+1) by omega]

theorem slot (h : Tracks k t s) (i j : Nat) (lt : j < k-2) :
    read s (i+j) = s i (2+j) := h.advance _ _ _ (by decide) (by omega)

theorem out (h : Tracks k t s) (i : Nat) :
    read s (i+(k-2)) = s i (rank (t i)) := by
  have := h.size
  have := rank_le (t i)
  rw [show i+(k-2)=i+1+(k-3) by omega,h.slot _ _ (by omega),h.step _ _ (by omega),tau,
    ite_eq_right (by omega),ite_eq_right (by omega)]

theorem segment (h : Tracks k t s) (i n : Nat) (w : Ternary)
    (e : ∀ j, j<n → t (i+j)=w j) (x : Nat) (hx : x<k) :
    s (i+n) x = s i (run k w n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc,h.step _ _ hx,e n (by omega),ih (fun j a => e j (by omega)) _
      ((tauPerm h.size _).bound _ hx)]
    rfl

theorem recover (h : Tracks k t s) {m n : Nat}
    (u : Fwd t i p m) (e : Same k s (i+n) p) (l : n ≤ m) : Same k s i p := by
  let w : Ternary := fun j => t (i+j)
  intro x hx
  obtain ⟨y,hy,rfl⟩ := (runPerm h.size w n).onto x hx
  have a := e y hy
  rw [show i+n+p=i+p+n by omega,h.segment i n w (fun _ _ => rfl) y hy,
    h.segment (i+p) n w (fun j t => (u j (by omega)).symm) y hy] at a
  exact a

theorem follow (h : Tracks k t s) (e : Same k s i p)
    (u : Fwd t i p r) (j : Nat) (b : j ≤ r) : Same k s (i+j) p := by
  intro x hx
  let w : Ternary := fun z => t (i+z)
  rw [show i+j+p=i+p+j by omega,h.segment i j w (fun _ _ => rfl) x hx,
    h.segment (i+p) j w (fun z a => (u z (by omega)).symm) x hx]
  exact e _ ((runPerm h.size w _).bound _ hx)

theorem visible (h : Tracks k t s) (e : Same k s i p)
    (u : Fwd t i p r) : Fwd (read s) i p (r+(k-2)) := by
  intro j a
  have := h.size
  by_cases q : j < r
  · rw [show i+p+j=i+j+p by omega]
    exact h.follow e u j (by omega) 2 (by omega)
  rw [show i+j=i+r+(j-r) by omega,show i+p+j=i+r+p+(j-r) by omega,h.slot _ _ (by omega),
    h.slot _ _ (by omega)]
  exact h.follow e u r (Nat.le_refl _) _ (by omega)

end Tracks

end URT.Small
