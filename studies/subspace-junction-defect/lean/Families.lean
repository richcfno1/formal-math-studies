import Common


noncomputable section
namespace Junction
open Submodule Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {A B C S T : Submodule K V} {p q r : Shape}


variable {ι : Type*}

/-- Four witnesses, with repetitions allowed. -/
def cut (p q r s : Shape) : ℤ :=
  p.k + q.o + min ((r.b+r.d)+s.c) ((r.c+r.d)+s.b)

def Cuts (P : ι → Shape) (t : ℤ) : Prop :=
  ∀ i j l m, t ≤ cut (P i) (P j) (P l) (P m)

def Common (P : ι → Shape) (t : ℤ) : Prop :=
  ∃ p, Good p ∧ t ≤ size p ∧ ∀ i, Below p (P i)

def Local (P : ι → Shape) (t : ℤ) : Prop :=
  ∀ i j l m, ∃ p, Good p ∧ t ≤ size p ∧ Below p (P i) ∧ Below p (P j) ∧
    Below p (P l) ∧ Below p (P m)

theorem min_witness (a : ι) (f : ι → ℤ) (h : ∀ i, 0 ≤ f i) :
    ∃ i, ∀ j, f i ≤ f j := by
  classical
  have ex : ∃ n : ℕ, ∃ i, (f i).toNat = n := ⟨_, a, rfl⟩
  obtain ⟨i, e⟩ := Nat.find_spec ex
  refine ⟨i, fun j => ?_⟩
  have := Nat.find_min' ex (show ∃ k, (f k).toNat = (f j).toNat from ⟨j, rfl⟩)
  have := h i
  have := h j
  omega

theorem cut_bound {s z : Shape} (hp : Below z p) (hq : Below z q)
    (hr : Below z r) (hs : Below z s) : size z ≤ cut p q r s := by
  unfold Below at *
  unfold cut size
  omega

theorem local_cuts {P : ι → Shape} {t : ℤ} (h : Local P t) : Cuts P t := by
  intro i j l m
  obtain ⟨_, _, hs, hi, hj, hl, hm⟩ := h i j l m
  exact hs.trans (cut_bound hi hj hl hm)

theorem common_local {P : ι → Shape} {t : ℤ} (h : Common P t) : Local P t := by
  obtain ⟨p, hp, hs, hl⟩ := h
  exact fun i j l m => ⟨p, hp, hs, hl i, hl j, hl l, hl m⟩

theorem common_iff_cuts (P : ι → Shape) (a : ι) (h : ∀ i, Good (P i)) (t : ℤ) :
    Common P t ↔ Cuts P t := by
  refine ⟨fun g => local_cuts (common_local g), ?_⟩
  intro ht
  obtain ⟨i, hi⟩ := min_witness a (fun i => (P i).k) (fun i => (h i).1)
  obtain ⟨j, hj⟩ := min_witness a (fun i => (P i).o) (fun i => (h i).2.1)
  obtain ⟨b, hb⟩ := min_witness a (fun i => (P i).b) (fun i => (h i).2.2.1)
  obtain ⟨c, hc⟩ := min_witness a (fun i => (P i).c) (fun i => (h i).2.2.2.1)
  obtain ⟨u, hu⟩ := min_witness a (fun i => (P i).b + (P i).d)
    (fun i => add_nonneg (h i).2.2.1 (h i).2.2.2.2)
  obtain ⟨v, hv⟩ := min_witness a (fun i => (P i).c + (P i).d)
    (fun i => add_nonneg (h i).2.2.2.1 (h i).2.2.2.2)
  refine ⟨pack (P i).k (P j).o (P b).b (P c).c ((P u).b + (P u).d) ((P v).c + (P v).d),
    pack_good (h i).1 (h j).2.1 (h b).2.2.1 (h c).2.2.2.1
      ((hb u).trans (le_add_of_nonneg_right (h u).2.2.2.2))
      ((hc v).trans (le_add_of_nonneg_right (h v).2.2.2.2)), ?_,
    fun n => pack_below (hi n) (hj n) (hb n) (hc n) (hu n) (hv n)⟩
  have h1 := ht i j u c
  have h2 := ht i j v b
  unfold cut at h1 h2
  rw [pack_size]
  omega

def Assigned (B C : Submodule K V) (P : ι → Shape) (U : ι → Submodule K V) : Prop :=
  ∀ i, profile B C (U i) = P i

/-- One representative is fixed in advance. Index sets can be infinite. -/
theorem intersection_test (P : ι → Shape) (a : ι) (h : ∀ i, Fits B C (P i))
    (ha : profile B C A = P a) (t : ℤ) :
    (∃ U, U a = A ∧ Assigned B C P U ∧ t ≤ rk (⨅ i, U i)) ↔ Cuts P t := by
  classical
  rw [← common_iff_cuts P a (fun i => (h i).1)]
  constructor
  · rintro ⟨U, _, hp, ht⟩
    refine ⟨profile B C (⨅ i, U i), profile_good _ _ _, by rw [profile_size]; exact ht, ?_⟩
    intro i
    rw [← hp i]
    exact profile_mono B C (iInf_le U i)
  · rintro ⟨p, hg, ht, hp⟩
    obtain ⟨S, hs, he⟩ := restrict_to (A := A) (B := B) (C := C) (q := p)
      ⟨hg, below_trans (hp a) (h a).2⟩ (by rw [ha]; exact hp a)
    have lift (i : ι) : ∃ T, (i = a → T = A) ∧ S ≤ T ∧ profile B C T = P i := by
      by_cases hi : i = a
      · exact ⟨A, fun _ => rfl, hs, by rw [hi]; exact ha⟩
      obtain ⟨T, hl, e⟩ := extend (A := S) (h i) (by rw [he]; exact hp i)
      exact ⟨T, fun g => (hi g).elim, hl, e⟩
    choose U hu hl e using lift
    exact ⟨U, hu a rfl, e, ht.trans (by rw [← he, profile_size]; exact rk_mono (le_iInf hl))⟩

theorem helly_four (P : ι → Shape) (a : ι) (h : ∀ i, Fits B C (P i))
    (ha : profile B C A = P a) (t : ℤ) :
    (∃ U, U a = A ∧ Assigned B C P U ∧ t ≤ rk (⨅ i, U i)) ↔ Local P t := by
  rw [intersection_test P a h ha]
  exact ⟨fun g => common_local ((common_iff_cuts P a (fun i => (h i).1) t).mpr g), local_cuts⟩

theorem span_test (P : ι → Shape) (a : ι) (h : ∀ i, Fits B C (P i))
    (ha : profile B C A = P a) (t : ℤ) :
    (∃ U, U a = A ∧ Assigned B C P U ∧ rk (⨆ i, U i) ≤ t) ↔
      Cuts (fun i => mirror (frame B C) (P i)) (rk (⊤ : Submodule K V) - t) := by
  have h0 := dual_profile B C A
  rw [ha] at h0
  rw [← intersection_test _ a (fun i => dual_fits (h i)) h0]
  constructor
  · rintro ⟨U, e, hp, ht⟩
    refine ⟨fun i => (U i).dualAnnihilator, by simp only [e], ?_, ?_⟩
    · intro i
      rw [dual_profile, hp i]
    · rw [← dualAnnihilator_iSup_eq]
      have := rk_ann (⨆ i, U i)
      omega
  · rintro ⟨U, e, hp, ht⟩
    refine ⟨fun i => (U i).dualCoannihilator,
      by simp only [e, Subspace.dualAnnihilator_dualCoannihilator_eq], ?_, ?_⟩
    · intro i
      apply mirror_inj (frame B C)
      rw [← dual_profile, Subspace.dualCoannihilator_dualAnnihilator_eq]
      exact hp i
    · have he := rk_ann (⨆ i, (U i).dualCoannihilator)
      simp only [dualAnnihilator_iSup_eq, Subspace.dualCoannihilator_dualAnnihilator_eq] at he
      dsimp only
      omega

end Junction
