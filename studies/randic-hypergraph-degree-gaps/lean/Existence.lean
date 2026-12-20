import Model

namespace Randic

open Finset
noncomputable section

variable {E : Graph} {e : Edge} {k m : ℕ}

theorem good (a : e ∈ E) : 0 < product E e :=
  prod_pos fun _ b => positive a b

theorem monoPhi {s t : ℕ} (p : 0 < s) (q : s < t) : phi s < phi t := by
  have u : 1 ≤ Real.sqrt s := Real.one_le_sqrt.mpr (by exact_mod_cast p)
  have v : Real.sqrt s < Real.sqrt t := Real.sqrt_lt_sqrt (by positivity) (by exact_mod_cast q)
  unfold phi
  generalize Real.sqrt s = x at u v ⊢
  generalize Real.sqrt t = y at v ⊢
  -- Write the difference as (y-x)(xy-1)/(xy).
  have h : 1 < x*y := by nlinarith
  have g := mul_pos (sub_pos.mpr v) (sub_pos.mpr h)
  have px : 0 < x := by linarith
  have py : 0 < y := by linarith
  field_simp
  nlinarith

theorem weakPhi {s t : ℕ} (p : 0 < s) (q : s ≤ t) : phi s ≤ phi t := by
  rcases q.eq_or_lt with h|h
  · rw [h]
  exact (monoPhi p h).le

theorem finiteSum (A : Finset ℝ) (r : ℕ) :
    ∃ B : Finset ℝ, ∀ H : Graph, H.card = r → ∀ f : Edge → ℝ,
    (∀ a ∈ H, f a ∈ A) → (∑ a ∈ H, f a) ∈ B := by
  induction r with
  | zero =>
    refine ⟨{0},fun H h f _ => ?_⟩
    simp [card_eq_zero.mp h]
  | succ r ih =>
    obtain ⟨B,h⟩ := ih
    refine ⟨(B ×ˢ A).image (fun p => p.1+p.2),fun H hH f a => ?_⟩
    obtain ⟨e,b⟩ := card_pos.mp (show 0 < H.card by omega)
    have c : (H.erase e).card = r := by rw [card_erase_of_mem b,hH]; simp
    exact mem_image.mpr ⟨(∑ i ∈ H.erase e, f i,f e),mem_product.mpr
      ⟨h _ c f (fun _ u => a _ (mem_of_mem_erase u)),a e b⟩,sum_erase_add H f b⟩

theorem realized (h : Has k m E) : ∃ H, Maximum k m H := by
  classical
  let A := (range (m^k+1)).image phi
  obtain ⟨B,hB⟩ := finiteSum A m
  have each (F : Graph) (q : Has k m F) : score F ∈ B := by
    refine hB F q.1 (fun a => phi (product F a)) (fun a ha => mem_image.mpr ⟨_,?_,rfl⟩)
    have u : product F a ≤ m ^ a.card :=
      prod_le_pow_card _ _ _ (fun v _ => (bounded F v).trans q.1.le)
    rw [q.2 _ ha] at u
    exact mem_range.mpr (by omega)
  let T := B.filter (fun t => ∃ F, Has k m F ∧ score F = t)
  have b (F : Graph) (q : Has k m F) : score F ∈ T :=
    mem_filter.mpr ⟨each F q,F,q,rfl⟩
  have z : T.Nonempty := ⟨_,b E h⟩
  obtain ⟨F,q,r⟩ := (mem_filter.mp (max'_mem T z)).2
  exact ⟨F,q,fun H j => by rw [r]; exact le_max' _ _ (b H j)⟩

end
end Randic
