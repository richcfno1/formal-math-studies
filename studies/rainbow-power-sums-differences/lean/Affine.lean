import Count

noncomputable section
namespace Rainbow
open scoped Classical
open Function


variable {X Y : Type} {E : Equation X} {F : Equation Y} {r n : ℕ}

abbrev Exact (E : Equation X) (r : ℕ) :=
  {c : X → Fin r // Surjective c ∧ Free E c}

def transport (f : X ≃ Y) (h : ∀ x y z, E x y z ↔ F (f x) (f y) (f z)) :
    Exact E r ≃ Exact F r where
  toFun c := ⟨c.val ∘ f.symm,c.property.1.comp f.symm.surjective,by
    intro x y z he
    exact c.property.2 _ _ _ ((h _ _ _).mpr (by simpa))⟩
  invFun c := ⟨c.val ∘ f,c.property.1.comp f.surjective,
    fun x y z he => c.property.2 _ _ _ ((h x y z).mp he)⟩
  left_inv _ := Subtype.ext (funext (fun _ => by simp))
  right_inv _ := Subtype.ext (funext (fun _ => by simp))

def shiftPlus (a b : ZMod n) : Equation (ZMod n) :=
  fun x y z => x+y=2*b+a*pulse (z-b)

def shiftMinus (a b : ZMod n) : Equation (ZMod n) :=
  fun x y z => x-y=a*pulse (z-b)

variable {a : ZMod n}

def affine (ha : IsUnit a) (b : ZMod n) : Equiv.Perm (ZMod n) :=
  ha.unit.mulLeft.trans (Equiv.addRight b)

theorem affine_value (ha : IsUnit a) (b x : ZMod n) : affine ha b x = a*x+b := by
  change (ha.unit : ZMod n)*x+b = _
  rw [ha.unit_spec]

theorem affine_pulse (ha : IsUnit a) (b x : ZMod n) :
    pulse (affine ha b x-b) = pulse x := by
  rw [affine_value,add_sub_cancel_right]
  have he : a*x=0 ↔ x=0 := by simpa using (ha.mul_right_inj (b:=x) (c:=0))
  simp only [pulse,he]

theorem shiftPlus_iff (ha : IsUnit a) (b x y z : ZMod n) :
    plus n x y z ↔ shiftPlus a b (affine ha b x) (affine ha b y) (affine ha b z) := by
  rw [shiftPlus,affine_pulse,affine_value,affine_value,
    show a*x+b+(a*y+b)=2*b+a*(x+y) by ring,add_right_inj,ha.mul_right_inj]
  rfl

theorem shiftMinus_iff (ha : IsUnit a) (b x y z : ZMod n) :
    minus n x y z ↔ shiftMinus a b (affine ha b x) (affine ha b y) (affine ha b z) := by
  rw [shiftMinus,affine_pulse,affine_value,affine_value,
    show a*x+b-(a*y+b)=a*(x-y) by ring,ha.mul_right_inj]
  rfl

theorem affine_numbers [NeZero n] (hn : 3 ≤ n) (ha : IsUnit a) (b : ZMod n) :
    rb (shiftMinus a b) = 3 ∧ rb (shiftPlus a b) = 2+(n+1)/4 := by
  rw [← rb_transport _ (shiftMinus_iff ha b),← rb_transport _ (shiftPlus_iff ha b)]
  exact ⟨rb_minus (by omega),rb_plus hn⟩

theorem affine_count [NeZero n] (hn : 3 ≤ n) (ha : IsUnit a) (b : ZMod n) (hr : 3 ≤ r) :
    Fintype.card (Exact (shiftPlus a b) r) =
      (totals (last n) r).1+(totals (last n) r).2 := by
  have : Fact (1<n) := ⟨by omega⟩
  rw [← Fintype.card_congr (transport _ (shiftPlus_iff ha b))]
  exact enumerate hr

end Rainbow
