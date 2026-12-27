import Registry
noncomputable section
open scoped Classical
open Submodule Module
namespace Ramification

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

variable [Fintype V]

theorem lists_empty (H : Plane k V) (u : Entry k V) (us : List (Entry k V)) :
    [] ∉ lists H (u :: us) := by
  simp [lists, registry, words, prepend]

theorem lists_snoc (H : Plane k V) (us : List (Entry k V)) (u : Entry k V)
    (xs : List V) (x : V) :
    xs ++ [x] ∈ lists H (us ++ [u]) ↔
    xs ∈ lists H us ∧ allowed u.band x ∧ ht (adjoin (aggregate H xs) x) = u.height := by
  induction us generalizing H xs with
  | nil =>
    cases xs with
    | nil => simp [lists_step, show ∀ J : Plane k V, lists J [] = {[]} from fun _ => rfl, aggregate]
    | cons y ys =>
      have h : y :: (ys ++ [x]) ∉ lists H [u] := by
        intro h
        have := lists_len _ _ h
        simp at this
      simp [h, show lists H [] = {[]} from rfl]
  | cons v us ih =>
    cases xs with
    | nil =>
      have h : [x] ∉ lists H (v :: (us ++ [u])) := by
        intro h
        have := lists_len _ _ h
        simp at this
      simp [h, lists_empty]
    | cons y ys => simp [lists_step, ih, aggregate, and_assoc]

theorem lists_last (H : Plane k V) (us : List (Entry k V)) (u : Entry k V)
    {ys : List V} (hy : ys ∈ lists H (us ++ [u])) :
    ∃ xs x, ys = xs ++ [x] ∧ xs ∈ lists H us ∧ allowed u.band x ∧
      ht (adjoin (aggregate H xs) x) = u.height := by
  induction ys using List.reverseRecOn with
  | nil =>
    have := lists_len _ _ hy
    simp at this
  | append_singleton xs x _ => exact ⟨xs, x, rfl, (lists_snoc _ _ _ _ _).mp hy⟩

theorem sum_poles (H : Plane k V) (us : List (Entry k V)) (U : Plane k V)
    (hU : ∀ v ∈ us, v.band.room ≤ U) {xs : List V} (h : xs ∈ lists H us) :
    xs.sum - (poles us).sum ∈ U := by
  induction us generalizing H xs with
  | nil =>
    have : xs = [] := by simpa [lists, registry, words] using h
    simp [this, poles]
  | cons v us ih =>
    cases xs with
    | nil => exact (lists_empty _ _ _ h).elim
    | cons y ys =>
      obtain ⟨ha, _, hys⟩ := (lists_step _ _ _ _ _).mp h
      have e := ih _ (fun u hu => hU u (by simp [hu])) hys
      have d := hU _ (by simp : v ∈ v :: us) ha.1
      change y + ys.sum - (v.band.pole + (poles us).sum) ∈ U
      rw [add_sub_add_comm]
      exact U.add_mem d e

theorem align_after (H B : Plane k V) (us : List (Entry k V)) (U : Plane k V)
    (ha : H ⊔ U = B ⊔ U) (hU : ∀ v ∈ us, v.band.room ≤ U)
    {xs : List V} (h : xs ∈ lists H us) :
    aggregate H xs ⊔ U = aggregate B (poles us) ⊔ U := by
  induction us generalizing H B xs with
  | nil =>
    have : xs = [] := by simpa [lists, registry, words] using h
    rw [this]
    exact ha
  | cons v us ih =>
    cases xs with
    | nil => exact (lists_empty _ _ _ h).elim
    | cons y ys =>
      obtain ⟨ha', _, hys⟩ := (lists_step _ _ _ _ _).mp h
      have d := hU _ (by simp : v ∈ v :: us) ha'.1
      apply ih (adjoin H y) (adjoin B v.band.pole) _ (fun u hu => hU u (by simp [hu])) hys
      rw [adjoin_coset d, adjoin_exchange, ha, adjoin_exchange]

omit [Fintype V] in
theorem sum_contained (H : Plane k V) (xs : List V) : xs.sum ∈ aggregate H xs :=
  by
    have h : ∀ (J : Plane k V) (ys : List V), (∀ x ∈ ys, x ∈ J) → ys.sum ∈ J := by
      intro J ys
      induction ys with
      | nil => simp
      | cons y ys ih =>
        intro he
        exact J.add_mem (he _ (by simp)) (ih (fun x hx => he x (by simp [hx])))
    exact h _ _ (((aggregate_le H _ xs).mp le_rfl).2)

end Ramification
