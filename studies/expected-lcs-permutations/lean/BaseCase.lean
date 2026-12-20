import Average
import Realization

namespace Permutations

theorem distinct_rated (z w : Seed) (d : z.1 ≠ w.1) :
    Coded (key z) (key w) (512 + extra z w) := by
  apply code_from (distinctCode z w) (by simp)
  intro x y hz hw eq
  have hm := congrArg (fun a => a.1.val) eq
  have hc := congrArg (fun a => a.2.val) eq
  simp only [distinctCode] at hm hc
  have hs := first_le hz
  have ht := first_le hw
  have es : value z.1 x = value z.1 y := ord_inj (u := z.2.1) (by omega)
  have et : value w.1 x = value w.1 y := ord_inj (u := w.2.1) (by omega)
  exact two_sites d es et (second_le hz es) (second_le hw et) hc

theorem same_rated (t : F) (u v a b : Mask) :
    Coded (key (t,u,v)) (key (t,a,b)) (512 + extra (t,u,v) (t,a,b)) := by
  apply code_from (sameCode t u v a b) (by simp [extra, F, ZMod.card])
  intro x y hz hw eq
  have hm := congrArg (fun a => a.1.val) eq
  have hd := congrArg (fun a => a.2.1) eq
  have hc := congrArg (fun a => a.2.2.val) eq
  simp only [sameCode] at hm hd hc
  have es : value t x = value t y := binary_inj (pair_inj (u := u) (v := a)
    (first_le (z := (t,u,v)) hz) (first_le (z := (t,a,b)) hw) hm)
  have ea : x.1 = y.1 := binary_inj (pair_inj (u := v) (v := b)
    (third_le (z := (t,u,v)) hz es hd) (third_le (z := (t,a,b)) hw es hd) hc)
  exact reconstruct es hd ea

theorem combine_self {A : Type} [Fintype A] (g : A → ℕ)
    (size : Fintype.card A = 127 * (128 * 128))
    (total : ∑ w, g w = 3^7 * (127 * 3^7)) :
    ∑ w, (512 + g w) ≤ 804 * Fintype.card A :=
  combine (fun w => 512 + g w) g (fun _ => le_rfl) size total

theorem row_cost (z : Seed) : ∑ w : Seed, (512 + extra z w) ≤ 804 * Fintype.card Seed :=
  combine_self (A := Seed) (extra z) size_seeds (sum_extra z)

theorem make_rated {A B : Type} [Fintype A] [Fintype B] [Nonempty B] {n m : ℕ}
    (card : Fintype.card A = n) (r : B → A → ℕ) (c : B → B → ℕ)
    (ri : ∀ b, Function.Injective (r b)) (rc : ∀ b d, Coded (r b) (r d) (c b d))
    (rw : ∀ b, ∑ d, c b d ≤ m * Fintype.card B) : Rated n m :=
  ⟨A,B,inferInstance,inferInstance,inferInstance,card,r,c,ri,rc,rw⟩

theorem rated_127 : Rated N 804 := by
  refine make_rated size_symbols key (fun z w => 512 + extra z w) key_inj ?_ row_cost
  · intro z w
    by_cases d : z.1 = w.1
    · obtain ⟨t,u,v⟩ := z
      obtain ⟨s,a,b⟩ := w
      change t = s at d
      subst s
      exact same_rated t u v a b
    exact distinct_rated z w d


end Permutations
