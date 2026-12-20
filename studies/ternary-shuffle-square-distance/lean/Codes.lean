import Masks
namespace Twins
open Finset
open scoped Classical

variable {n m t : ℕ}

noncomputable def holes (f : Mask n m) : Finset (Fin n) := (univ.image f.val)ᶜ

theorem holes_card (f : Mask n m) : (holes f).card = n-m := by
  simp [holes,card_compl,card_image_of_injective _ f.property.injective]

noncomputable def payload (u : Fin n → Bool) (f : Mask n m) (j : Fin (n-m)) :=
  u ((holes f).orderEmbOfFin (holes_card f) j)

def Traces (u : Fin n → Bool) (f g : Mask n m) :=
  ∀ t, f.val t < g.val t ∧ u (f.val t) = u (g.val t)

theorem recover_bits {u v : Fin n → Bool} {f g : Mask n m}
    (a : Traces u f g) (b : Traces v f g) (e : payload u f = payload v f) : u = v := by
  have aux : ∀ d, ∀ i : Fin n, n-i.val = d → u i = v i := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro i di
      by_cases h : ∃ j, f.val j = i
      · obtain ⟨j,rfl⟩ := h
        have t := (a j).1
        rw [(a j).2,(b j).2]
        exact ih _ (by omega : n-(g.val j).val < d) _ rfl
      · have m' : i ∈ holes f := by simpa [holes] using h
        have v' : i ∈ Set.range ((holes f).orderEmbOfFin (holes_card f)) := by
          rw [range_orderEmbOfFin]
          exact m'
        obtain ⟨j,rfl⟩ := v'
        exact congrFun e j
  exact funext fun i => aux _ i rfl

theorem mask_bound (t : ℕ) : Fintype.card (Mask (64*t) (63*t)) ≤ 2^(16*t) := by
  refine Nat.le_of_mul_le_mul_right ((mask_count _ _).trans ?_) (show 0 < 8^(63*t) by positivity)
  rw [Nat.pow_mul,Nat.pow_mul,Nat.pow_mul,←mul_pow]
  exact Nat.pow_le_pow_left (by decide) t

/-- A match of two strictly increasing lists of positions, directed forward. -/
def SelfMatch (u : ℕ → Bool) (n m : ℕ) :=
  ∃ f g : Mask n m, ∀ i, f.val i < g.val i ∧ u (f.val i).val = u (g.val i).val

theorem code_exists (ht : 0 < t) : ∃ u : ℕ → Bool, ¬SelfMatch u (64*t) (63*t) := by
  by_contra! h
  let n := 64*t
  let m := 63*t
  have A : ∀ u : Fin n → Bool, ∃ f g : Mask n m, Traces u f g := by
    intro u
    obtain ⟨f,g,d⟩ := h (fun i => if hi : i<n then u ⟨i,hi⟩ else false)
    exact ⟨f,g,fun j => ⟨(d j).1,by simpa [n] using (d j).2⟩⟩
  choose f g d using A
  let e := fun u => (f u,g u,payload u (f u))
  have inj : Function.Injective e := by
    intro u v eq
    change (f u,g u,payload u (f u)) = (f v,g v,payload v (f v)) at eq
    simp only [Prod.mk.injEq] at eq
    have b := d u
    rw [eq.1,eq.2.1] at b
    apply recover_bits b (d v)
    rw [←eq.2.2,eq.1]
  have C := Fintype.card_le_of_injective e inj
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Fintype.card_prod] at C
  have D : n-m = t := by dsimp [n,m]; omega
  rw [D] at C
  have E := C.trans (Nat.mul_le_mul (mask_bound t) (Nat.mul_le_mul_right _ (mask_bound t)))
  rw [←Nat.pow_add,←Nat.pow_add] at E
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (show 16*t + (16*t + t) < n by
    dsimp [n]; omega)).not_ge E

end Twins
