import Numbers

noncomputable section
namespace Rainbow
open scoped Classical
open Function


variable {n r : ℕ} {L : Type}

def pulse (z : ZMod n) : ZMod n := if z=0 then 0 else 1

def minus (n : ℕ) : Equation (ZMod n) := fun x y z => x-y=pulse z

def plus (n : ℕ) : Equation (ZMod n) := fun x y z => x+y=pulse z

theorem pulse_zero : pulse (0 : ZMod n) = 0 := ite_eq_left rfl
theorem pulse_nonzero {z : ZMod n} (h : z≠0) : pulse z = 1 := ite_eq_right h

theorem one_zero {g : ZMod n → ZMod n → ZMod n} {c : ZMod n → Fin r}
    (hf : Free (fun x y z => g x y = pulse z) c) (hs : Surjective c)
    (hr : 3 ≤ r) (h : g 1 0 = 1) : c 1 = c 0 := by
  obtain ⟨d,h1,h0⟩ := third hr (c 1) (c 0)
  obtain ⟨z,rfl⟩ := hs d
  have hz : z≠0 := fun hz => h0 (congrArg c hz)
  exact (hf 1 0 z (h.trans (pulse_nonzero hz).symm)).force h1 h0

theorem rigid [Fact (1<n)] {g : ZMod n → ZMod n → ZMod n} {c : ZMod n → Fin r}
    (hf : Free (fun x y z => g x y = pulse z) c) (hs : Surjective c)
    (hr : 3 ≤ r) (h : g 1 0 = 1) {x y : ZMod n} (he : g x y = 1) :
    c x = c y := by
  obtain ⟨d,hx,hy⟩ := third hr (c x) (c y)
  obtain ⟨z,rfl⟩ := hs d
  by_cases hz : z=0
  · subst z
    have hu := one_zero hf hs hr h
    exact (hf x y 1 (he.trans (pulse_nonzero one_ne_zero).symm)).force
      (hu ▸ hx) (hu ▸ hy)
  exact (hf x y z (he.trans (pulse_nonzero hz).symm)).force hx hy

theorem minus_constant [NeZero n] [Fact (1<n)] {c : ZMod n → Fin r}
    (hf : Free (minus n) c) (hs : Surjective c) (hr : 3 ≤ r) (x : ZMod n) :
    c x = c 0 := by
  have hu (i : ℕ) : c i = c 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ]
      exact (rigid (g:=fun a b => a-b) hf hs hr (sub_zero _) (add_sub_cancel_left _ _)).trans ih
  simpa using hu x.val

theorem two_free (E : Equation (ZMod n)) (c : ZMod n → Fin 2) : Free E c := by
  intro x y z _
  unfold Repeat
  omega

theorem rb_minus [NeZero n] (hn : 2 ≤ n) : rb (minus n)=3 := by
  have : Fact (1<n) := ⟨hn⟩
  let c : ZMod n → Fin 2 := fun x => if x=0 then 0 else 1
  have hs : Surjective c := by
    intro t
    have : t=0 ∨ t=1 := by omega
    rcases this with rfl|rfl
    · exact ⟨0,by simp [c]⟩
    · exact ⟨1,by simp [c]⟩
  apply rb_of_extremal (two_free _ c) hs
  intro d hd hf
  obtain ⟨x,hx⟩ := hd 0
  obtain ⟨y,hy⟩ := hd 1
  exact (by decide : (0:Fin 3)≠1) (hx.symm.trans ((minus_constant hf hd le_rfl x).trans
    ((minus_constant hf hd le_rfl y).symm.trans hy)))

def Mirror (c : ZMod n → L) := ∀ x, c (1-x) = c x

def Avoid (c : ZMod n → L) := ∀ x, Repeat (c x) (c (-x)) (c 0)

theorem free_plus {c : ZMod n → L} (hm : Mirror c) (ha : Avoid c) : Free (plus n) c := by
  intro x y z he
  change x+y=pulse z at he
  by_cases hz : z=0
  · subst z
    rw [pulse_zero] at he
    rw [show y= -x by linear_combination he]
    exact ha x
  rw [pulse_nonzero hz] at he
  exact Or.inl ((congrArg c (show x = 1-y by linear_combination he)).trans (hm y))

theorem plus_iff [Fact (1<n)] {c : ZMod n → Fin r} (hs : Surjective c) (hr : 3 ≤ r) :
    Free (plus n) c ↔ Mirror c ∧ Avoid c := by
  refine ⟨fun hf => ⟨fun x => ?_,fun x => hf x (-x) 0 (by simp [plus,pulse_zero])⟩,
    fun h => free_plus h.1 h.2⟩
  exact rigid (g:=fun a b => a+b) hf hs hr (add_zero _) (sub_add_cancel 1 x)

end Rainbow
