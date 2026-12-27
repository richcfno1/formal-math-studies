import Bypass

/-! Two successive restrictions on equality. Distinct tours cannot both
use only the other tour's successors and second successors, except on
three vertices. Two bypassed rows still leave a root when there are at
least three vertices. -/

namespace Kemeny

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {f g : V → V}

theorem no_three_return (hf : Tour f) (hn : Fintype.card V ≠ 3) {x : V} (hx : f x ≠ x) :
    f (f (f x)) ≠ x := by
  intro he
  have h2 : f (f x) ≠ x := fun e => hx ((congrArg f e).symm.trans he)
  have h3 : f (f x) ≠ f x := hf.bijective.1.ne hx
  have hall : (univ : Finset V) = {x, f x, f (f x)} := by
    apply (eq_univ_of_forall _).symm
    intro y
    have hy : y ∈ roots f := hf.symm ▸ mem_univ y
    refine root_closed_iff.mp hy _ (insert_nonempty ..) ?_
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> simp [he]
  apply hn
  rw [← card_univ, hall]
  simp [Ne.symm hx, Ne.symm h2, Ne.symm h3]

/-- Outside dimension three the two tour supports determine the same orientation. -/
theorem tour_square_unique (hf : Tour f) (hg : Tour g) (hn : Fintype.card V ≠ 3)
    (h1 : ∀ i, g i = f i ∨ g i = f (f i))
    (h2 : ∀ i, f i = g i ∨ f i = g (g i)) : f = g := by
  funext x
  by_contra hne
  have hx := (h1 x).resolve_left (Ne.symm hne)
  have hstep (y : V) (h : g y = f (f y)) (hy : f y ≠ y) :
      g (f y) = f (f (f y)) :=
    (h1 (f y)).resolve_left fun e => hy (hg.bijective.1 (e.trans h.symm))
  have hx' : f x ≠ x := fun e => hne ((congrArg f e).symm.trans hx.symm)
  have hback := (h2 x).resolve_left hne
  rw [hx, hstep (f x) (hstep x hx hx') (hf.bijective.1.ne hx')] at hback
  exact no_three_return hf hn hx' (hf.bijective.1 hback.symm)

theorem double_bypass_root (hf : Tour f) {i k : V} (hik : i ≠ k) (hki : f k ≠ i) :
    i ∈ roots (change (change f i (f (f i))) k (f (f k))) := by
  refine root_closed_iff.mpr fun T ht hc => ?_
  by_contra hnot
  have hi : i ∈ roots (change f k (f (f k))) := by
    rw [change, bypass_roots hf k (by
      have h : 2 ≤ (univ : Finset V).card :=
        one_lt_card_iff.mpr ⟨i, k, mem_univ _, mem_univ _, hik⟩
      simpa using h)]
    exact mem_erase.mpr ⟨Ne.symm hki, mem_univ _⟩
  apply hnot
  apply root_closed_iff.mp hi _ ht
  intro x hx
  have hxi : x ≠ i := fun e => hnot (e ▸ hx)
  by_cases hxk : x = k
  · subst x
    simpa using hc k hx
  · simpa [change_ne hxk, change_ne hxi] using hc x hx

/-- If one modified row is itself skipped, use the other as root. -/
theorem double_bypass_nonempty (hf : Tour f) (hn : 3 ≤ Fintype.card V)
    {i k : V} (hik : i ≠ k) :
    (roots (change (change f i (f (f i))) k (f (f k)))).Nonempty := by
  by_cases hki : f k = i
  · have hi : f i ≠ k := by
      intro he
      have hall : (univ : Finset V) ⊆ {i, k} := by
        intro x hx
        refine root_closed_iff.mp (hf.symm ▸ hx) _ (insert_nonempty ..) ?_
        intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · simp [he]
        · obtain rfl := mem_singleton.mp hz
          simp [hki]
      have hcard := card_le_card hall
      simp [hik] at hcard
      omega
    rw [change, change, Function.update_comm hik]
    exact ⟨k, double_bypass_root hf (Ne.symm hik) hi⟩
  · exact ⟨i, double_bypass_root hf hik hki⟩

theorem double_bypass_not_single (hf : Tour f) (hn : 2 ≤ Fintype.card V)
    {i k : V} (hik : i ≠ k) (x y : V) :
    change (change f i (f (f i))) k (f (f k)) ≠ change f x y := by
  intro h
  by_cases hix : i = x
  · subst x
    apply bypass_ne hf k hn
    simpa [change_ne (Ne.symm hik)] using congrFun h k
  · apply bypass_ne hf i hn
    simpa [change_ne hik, change_ne hix] using congrFun h i

end Kemeny
