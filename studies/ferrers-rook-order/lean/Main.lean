import RHBand
import RHMinimum
import RHRooks

/-!
# Fixed-area extremizers for hits and rook numbers
-/

namespace Rook
open Finset
noncomputable section
variable {n a k : ℕ} {b c : Board n}

theorem fixed_area (hn : 0 < n) (ha : a ≤ n*n) :
    ∃ c : Board n, Ferrers c ∧ area c = a ∧ Band (roots c) ∧
      ∀ b : Board n, Ferrers b → area b = a →
      ∀ f : ℕ → ℝ, ConvexCost f →
        score (strip n (a/n) (a%n)) f ≤ score b f ∧ score b f ≤ score c f ∧
          (score b f = score c f ↔ Band (roots b) ∨ FlatAt c f) := by
  have hq : a/n ≤ n :=
    (Nat.div_le_div_right ha).trans (Nat.mul_div_cancel n hn).le
  have hh := Nat.mod_lt a hn
  have hid : a/n*n+a%n = a := Nat.div_add_mod' _ _
  have he : a/n = n → a%n = 0 := by intro h; rw [h] at hid; omega
  have hs := strip_ferrers (a/n) hh.le
  obtain ⟨c,hc,ec,hf⟩ := maximum_exists hs
  rw [strip_area hq he,hid] at ec
  refine ⟨c,hc,ec,band_final.mpr hf,fun b hb eb f hv => ?_⟩
  have heq := eb.trans ec.symm
  obtain ⟨hl,hr,_⟩ := convex_order hb hc (final_order hb hc heq hf) hv
  refine ⟨minimum hb (eb.trans hid.symm) hq hh.le he hv,hl,?_⟩
  rw [hr,band_final]
  apply or_congr_left
  exact ⟨fun h => h.symm ▸ hf,fun h =>
    final_unique (valid_roots hb) (valid_roots hc) h hf
      (by rw [roots_card,roots_card]) (by rw [roots_sum,roots_sum,heq])⟩

theorem rook_bounds (hn : 0 < n) (hb : Ferrers b) (hc : Ferrers c)
    (he : area b = area c) (hmax : Band (roots c)) (k : ℕ) :
    rook (strip n (area b/n) (area b%n)) k ≤ rook b k ∧ rook b k ≤ rook c k := by
  have ha : area b ≤ n*n := by
    simpa [area] using sum_le_sum (s := Finset.univ) (f := b) (g := fun _ => n) (fun _ _ => hb.2 _)
  have hq : area b/n ≤ n :=
    (Nat.div_le_div_right ha).trans (Nat.mul_div_cancel n hn).le
  have hid : area b/n*n+area b%n = area b := Nat.div_add_mod' _ _
  have hr : area b/n = n → area b%n = 0 := by intro h; rw [h] at hid; omega
  exact ⟨score_iff.mp (minimum hb hid.symm hq (Nat.mod_lt _ hn).le hr (choose_convex _)),
    rook_order hb hc (final_order hb hc he (band_final.mp hmax)) _⟩

theorem rook_rigidity (hb : Ferrers b) (hc : Ferrers c)
    (he : area b = area c) (hmax : Band (roots c)) (hk : 2 ≤ k) (hp : 0 < rook c k) :
    rook b k = rook c k ↔ Band (roots b) := by
  have ho := final_order hb hc he (band_final.mp hmax)
  constructor
  · intro h
    by_contra hn
    have hne : roots b ≠ roots c := fun e => hn (e.symm ▸ hmax)
    exact (rook_strict hb hc ho hne hk hp).ne h
  intro h
  exact le_antisymm (rook_order hb hc ho k)
    (rook_order hc hb (final_order hc hb he.symm (band_final.mp h)) k)

/-- A 3 by 3 example with two board shapes of equal area but different hit laws. -/
theorem example_three :
    roots (fun i : Fin 3 => i.val) = (0:ℤ) ::ₘ 0 ::ₘ 0 ::ₘ 0 ∧
    area (fun i : Fin 3 => i.val) = area (strip 3 1 0) ∧
    hits (fun i : Fin 3 => i.val) (Equiv.swap 0 2) = 0 ∧
    hits (strip 3 1 0) (Equiv.swap 0 2) = 1 := by
  decide

/-- The column example after Theorem 1 in Barrese, with sign reversed. -/
theorem source_four :
    let b : Board 4 := fun i => match i.val with | 0 => 1 | 3 => 4 | _ => 2
    (root b 0, root b 1, root b 2, root b 3) = (1,1,0,1) := by
  decide

end
end Rook
