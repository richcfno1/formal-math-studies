import Recovery

/-! Signed mass functions on finite sets of paths. -/

noncomputable section
namespace RecordLaw

variable {h : ℝ → ℝ} {B m x : ℝ} {t : ℕ} {L : Law}

def Supported (B m : ℝ) (n : ℕ) (P : Law) : Prop :=
  ∃ s : Finset (List ℝ), (∀ p ∈ s, p.length = n ∧ Plan B m p) ∧
    ∀ g, P g = ∑ p ∈ s, P (spot p) * g p

theorem atom_mass {p : List ℝ} (len : p.length = t) (vp : Plan B m p) :
    Supported B m t (atom p) := by
  refine ⟨{p}, ?_, ?_⟩
  · simpa using And.intro len vp
  · intro g
    simp [atom, spot]

theorem enlarge {s u : Finset (List ℝ)} (sub : s ⊆ u)
    (rep : ∀ g, L g = ∑ p ∈ s, L (spot p) * g p) (g : Payoff) :
    L g = ∑ p ∈ u, L (spot p) * g p := by
  rw [rep g]
  apply Finset.sum_subset sub
  intro p _ hp
  have e := rep (spot p)
  simp [spot, mul_ite, hp] at e
  rw [show L (spot p) = 0 from e, zero_mul]

theorem combine_mass {P Q} (hp : Supported B m t P) (hq : Supported B m t Q) (a b : ℝ) :
    Supported B m t (a • P + b • Q) := by
  obtain ⟨s, vs, es⟩ := hp
  obtain ⟨u, vu, eu⟩ := hq
  refine ⟨s ∪ u, ?_, ?_⟩
  · intro p h
    exact (Finset.mem_union.mp h).elim (vs p) (vu p)
  intro g
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [enlarge (Finset.subset_union_left (s₂ := u)) es g,
      enlarge (Finset.subset_union_right (s₁ := s)) eu g]
  simp only [add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

theorem prepend_mass {z} (lo : m ≤ z) (hi : z ≤ B) (w : Supported B z t L) :
    Supported B m (t+1) (push z L) := by
  obtain ⟨s, vs, es⟩ := w
  refine ⟨s.image (List.cons z), ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨by simp [(vs q hq).1], lo, hi, (vs q hq).2⟩
  intro g
  rw [Finset.sum_image (fun _ _ _ _ eq => (List.cons.inj eq).2)]
  unfold push
  rw [es (fun p => g (z :: p))]
  simp [spot]
  rfl

theorem positive_mass (a : L ∈ simplex B m t) (p : List ℝ) : 0 ≤ L (spot p) := by
  let S := {P : Law | 0 ≤ P (spot p)}
  have c : Convex ℝ S := by
    intro A ha D hd u v hu hv _
    exact add_nonneg (mul_nonneg hu ha) (mul_nonneg hv hd)
  refine convexHull_min ?_ c a
  rintro _ ⟨q, _, _, rfl⟩
  by_cases e : q = p <;> simp [S, atom, spot, e]

theorem positive_iff (rep : Supported B m t L) (unit : L (fun _ => 1) = 1) :
    L ∈ simplex B m t ↔ ∀ p, 0 ≤ L (spot p) := by
  refine ⟨positive_mass, ?_⟩
  intro a
  obtain ⟨s, vs, es⟩ := rep
  have sw : ∑ p ∈ s, L (spot p) = 1 := by
    simpa using (es (fun _ => 1)).symm.trans unit
  have j : L = ∑ p ∈ s, L (spot p) • atom p := by
    funext g
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, atom] using es g
  have k : ∀ p ∈ s, atom p ∈ simplex B m t := fun p hp =>
    subset_convexHull ℝ _ ⟨p, (vs p hp).1, (vs p hp).2, rfl⟩
  exact j.symm ▸ (convex_convexHull ℝ _).sum_mem (fun p _ => a p) sw k

end RecordLaw
