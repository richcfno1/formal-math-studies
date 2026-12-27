import FiniteMass

/-! A criterion using only signed masses of the decoded paths. -/

noncomputable section
namespace RecordLaw

variable {h : ℝ → ℝ} {B m x : ℝ} {t : ℕ} {L : Law}

theorem inverse_mass (f : Floor h B) (s : State h B m x) (hx : h m < x)
    {p} (vp : Plan B m p) : Supported B m p.length (decode h m x (atom p)) ∧
      decode h m x (atom p) (fun _ => 1) = 1 := by
  induction p generalizing x m with
  | nil => exact ⟨atom_mass (p := []) rfl trivial, rfl⟩
  | cons z p ih =>
    obtain ⟨lo, hi, v⟩ := vp
    have hz := f z (s.1.trans_le lo) hi
    obtain ⟨e, j⟩ := ih (m := z) (x := z) ⟨s.1.trans_le lo, hi, hz.le, le_rfl⟩ hz v
    let w := win h m x z
    have d : 0 < w := win_positive hx s.2.2.2 lo
    have eq : decode h m x (atom (z :: p)) =
        (1/w) • push z (decode h z z (atom p)) +
        ((w-1)/w) • atom (List.replicate (p.length+1) m) := by
      funext g
      simp only [decode, atom, inverse, push, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      unfold w
      ring
    rw [eq]
    refine ⟨combine_mass (prepend_mass lo hi e)
      (atom_mass (by simp) (flat_plan s.2.1 _)) _ _, ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, push, j]
    change 1 / w * 1 + (w - 1) / w * 1 = 1
    field_simp
    ring

theorem signed_decode (f : Floor h B) (s : State h B m x) (hx : h m < x)
    (a : L ∈ simplex B m t) :
    Supported B m t (decode h m x L) ∧ decode h m x L (fun _ => 1) = 1 := by
  let S := {P : Law | Supported B m t (decode h m x P) ∧ decode h m x P (fun _ => 1) = 1}
  have c : Convex ℝ S := by
    rintro A ⟨ha, ea⟩ D ⟨hd, ed⟩ u v _ _ huv
    refine ⟨combine_mass ha hd u v, ?_⟩
    change u * decode h m x A (fun _ => 1) + v * decode h m x D (fun _ => 1) = 1
    rw [ea, ed, mul_one, mul_one, huv]
  refine convexHull_min ?_ c a
  rintro _ ⟨p, rfl, vp, rfl⟩
  exact inverse_mass f s hx vp

theorem finite_test (f : Floor h B) (s : State h B m x) (hx : h m < x)
    (a : L ∈ simplex B m t) :
    Attain h B t m x L ↔ ∀ p, 0 ≤ L (inverse h m x (spot p)) := by
  obtain ⟨rep, unit⟩ := signed_decode f s hx a
  exact (path_test f s hx a).trans (positive_iff rep unit)

theorem record_simplex (f : Floor h B) (a : Attain h B t m x L) : L ∈ simplex B m t := by
  refine convexHull_min ?_ (convex_convexHull ℝ _) (reduce_tree f a)
  have s := current a
  clear a
  rintro _ ⟨p, rfl, vp, rfl⟩
  change ladder h m x p ∈ simplex B m p.length
  induction p generalizing m x with
  | nil => exact subset_convexHull ℝ _ ⟨[], rfl, trivial, rfl⟩
  | cons z p ih =>
    obtain ⟨lo, hi, v⟩ := vp
    have hz := f z (s.1.trans_le lo) hi
    have w := ih (m := z) (x := z) ⟨s.1.trans_le lo, hi, hz.le, le_rfl⟩ v
    have j : push z (ladder h z z p) ∈ simplex B m (p.length+1) := by
      let S := {K | push z K ∈ simplex B m (p.length+1)}
      have c : Convex ℝ S := by
        intro A ha D hd u v hu hv huv
        exact convex_convexHull ℝ _ (show push z A ∈ simplex B m (p.length+1) from ha)
          (show push z D ∈ simplex B m (p.length+1) from hd) hu hv huv
      refine convexHull_min ?_ c w
      rintro _ ⟨q, eq, vq, rfl⟩
      exact subset_convexHull ℝ _ ⟨z :: q, by simp [eq], ⟨lo, hi, vq⟩, rfl⟩
    have k : freeze (p.length+1) m ∈ simplex B m (p.length+1) :=
      subset_convexHull ℝ _ ⟨List.replicate _ m, by simp, flat_plan s.2.1 _, rfl⟩
    obtain ⟨u0, u1⟩ := win_bounds f s lo
    exact convex_convexHull ℝ _ j k u0 (sub_nonneg.mpr u1) (by ring)

theorem intrinsic_test (f : Floor h B) (s : State h B m x) (hx : h m < x) :
    Attain h B t m x L ↔ L ∈ simplex B m t ∧ ∀ p, 0 ≤ L (inverse h m x (spot p)) := by
  constructor
  · intro a
    have v := record_simplex f a
    exact ⟨v, (finite_test f s hx v).mp a⟩
  · rintro ⟨v, w⟩
    exact (finite_test f s hx v).mpr w

end RecordLaw
