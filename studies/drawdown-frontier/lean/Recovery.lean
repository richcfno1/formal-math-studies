import Simplex

/-! Reconstruct candidate laws on the path simplex and expose each ladder. -/

noncomputable section
namespace RecordLaw

variable {h : ℝ → ℝ} {B m x : ℝ} {t : ℕ} {L : Law}

theorem flat_plan (hm : m ≤ B) (n : ℕ) : Plan B m (List.replicate n m) := by
  induction n with
  | zero => trivial
  | succ n i => rw [List.replicate_succ]; exact ⟨le_rfl, hm, i⟩

theorem flat_ladder (h : ℝ → ℝ) (m x : ℝ) (n : ℕ) :
    ladder h m x (List.replicate n m) = freeze n m := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    funext F
    rw [List.replicate_succ, ladder, ih]
    simp only [List.length_replicate, push, freeze, List.replicate_succ]
    ring

theorem right_inverse (f : Floor h B) (s : State h B m x) (hx : h m < x)
    {p} (vp : Plan B m p) (F : Payoff) :
    inverse h m x (fun u => ladder h m x u F) p = F p := by
  induction p generalizing m x F with
  | nil => rfl
  | cons z p ih =>
    obtain ⟨lo, hi, v⟩ := vp
    have hz := f z (s.1.trans_le lo) hi
    have d := win_positive hx s.2.2.2 lo
    let G := fun q => ladder h m x (z :: q) F
    let H := fun u => win h m x z * F (z :: u) +
      (1 - win h m x z) * freeze (u.length+1) m F
    have e : G = fun u => ladder h z z u H := by
      funext u
      unfold G
      rw [ladder]
      exact evaluate h z z u (fun a => F (z :: a)) H _ _
        (fun a ha => by simp only [H, ha])
    rw [inverse, flat_ladder]
    change (inverse h z z G p - _) / _ = _
    rw [e, ih (m := z) (x := z) ⟨s.1.trans_le lo, hi, hz.le, le_rfl⟩ hz v]
    unfold H
    field_simp
    ring

theorem reconstruct (f : Floor h B) (s : State h B m x) (hx : h m < x)
    (a : L ∈ simplex B m t) : encode h m x (decode h m x L) = L := by
  let S := {K | encode h m x (decode h m x K) = K}
  have c : Convex ℝ S := by
    intro A ha C hc a b _ _ _
    change a • encode h m x (decode h m x A) + b • encode h m x (decode h m x C) = _
    exact congrArg₂ (· + ·) (congrArg (a • ·) ha) (congrArg (b • ·) hc)
  refine convexHull_min ?_ c a
  rintro _ ⟨p, rfl, vp, rfl⟩
  exact funext (right_inverse f s hx vp)

theorem path_test (f : Floor h B) (s : State h B m x) (hx : h m < x)
    (a : L ∈ simplex B m t) :
    Attain h B t m x L ↔ decode h m x L ∈ simplex B m t := by
  rw [membership f s hx, and_iff_left (reconstruct f s hx a)]

/-- A linear functional with a unique maximizer on the generators has the
same unique maximizer on the entire finite hull. -/
theorem unique_max {S : Set Law} {F : Payoff} {c : ℝ} {P : Law}
    (gen : ∀ K ∈ S, K F ≤ c ∧ (K F = c → K = P)) (a : L ∈ convexHull ℝ S) :
    L F ≤ c ∧ (L F = c → L = P) := by
  let T := {K : Law | K F ≤ c ∧ (K F = c → K = P)}
  have cv : Convex ℝ T := by
    rintro A ⟨ha, ea⟩ C ⟨hc, ec⟩ a b ha0 hb0 hab
    simp only [T, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have u := mul_nonneg ha0 (sub_nonneg.mpr ha)
    have v := mul_nonneg hb0 (sub_nonneg.mpr hc)
    constructor
    · nlinarith only [u, v, congrArg (· * c) hab]
    intro e
    have sa : a • A = a • P := by
      rcases ha0.eq_or_lt with rfl|ap
      · simp
      have h0 : a * (c - A F) = 0 := by nlinarith only [u, v, e, congrArg (· * c) hab]
      rw [ea (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left ap.ne')).symm]
    have sb : b • C = b • P := by
      rcases hb0.eq_or_lt with rfl|bp
      · simp
      have h0 : b * (c - C F) = 0 := by nlinarith only [u, v, e, congrArg (· * c) hab]
      rw [ec (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left bp.ne')).symm]
    rw [sa, sb, ← add_smul, hab, one_smul]
  exact convexHull_min (fun _ hk => gen _ hk) cv a

def spot (p : List ℝ) : Payoff := fun q => if q = p then 1 else 0

theorem exposed (f : Floor h B) (s : State h B m x) (hx : h m < x)
    (a : Attain h B t m x L) {p} (vp : Plan B m p) :
    decode h m x L (spot p) ≤ 1 ∧
      (decode h m x L (spot p) = 1 ↔ L = ladder h m x p) := by
  have r : L (inverse h m x (spot p)) ≤ 1 ∧
      (L (inverse h m x (spot p)) = 1 → L = ladder h m x p) := by
    refine unique_max ?_ (reduce_tree f a)
    rintro _ ⟨q, _, vq, rfl⟩
    change decode h m x (ladder h m x q) (spot p) ≤ 1 ∧
      (decode h m x (ladder h m x q) (spot p) = 1 → _)
    rw [inverse_ladder f s hx vq]
    by_cases eq : q = p <;> simp [spot, eq]
  refine ⟨r.1, r.2, ?_⟩
  rintro rfl
  rw [inverse_ladder f s hx vp]
  simp [spot]

end RecordLaw
