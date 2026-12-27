import Median

/-! A two-request Helly theorem. Each request is an entire box of
requirements on prevalence and any number of standardized loadings. -/

noncomputable section
namespace Panel
open Finset

variable {ι : Type}

def coord (u : Profile ι) : Option ι → ℝ
  | none => u.p
  | some i => u.x i

structure Request (ι : Type) where
  a : Option ι → ℝ
  b : Option ι → ℝ

def Satisfied (r : Request ι) (u : Profile ι) :=
  ∀ i, r.a i ≤ coord u i ∧ coord u i ≤ r.b i

def Accept (B : Box ι) (S : Finset (Request ι)) :=
  ∃ u, Admissible B u ∧ ∀ r ∈ S, Satisfied r u

theorem coord_center (u v w : Profile ι) (i : Option ι) :
    coord (center u v w) i = mid (coord u i) (coord v i) (coord w i) := by
  cases i <;> rfl

theorem satisfaction {r : Request ι} {u v w : Profile ι}
    (h : Vote (Satisfied r u) (Satisfied r v) (Satisfied r w)) :
    Satisfied r (center u v w) := by
  intro i
  rw [coord_center,mid_ge,mid_le]
  exact ⟨vote_map h (fun g => (g i).1) (fun g => (g i).1) (fun g => (g i).1),
    vote_map h (fun g => (g i).2) (fun g => (g i).2) (fun g => (g i).2)⟩

variable {B : Box ι}

theorem consensus (h : Regular B) (S : Finset (Request ι)) :
    Accept B S ↔ ∀ T ⊆ S, T.card ≤ 2 → Accept B T := by
  classical
  constructor
  · rintro ⟨u,hu,hr⟩ T ht _
    exact ⟨u,hu,fun i hi => hr i (ht hi)⟩
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hs
    by_cases he : S.card ≤ 2
    · exact hs S (Subset.refl _) he
    obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := two_lt_card_iff.mp (lt_of_not_ge he)
    have get (r : Request ι) (hr : r ∈ S) : Accept B (S.erase r) :=
      ih _ (erase_ssubset hr) (fun T ht => hs T (ht.trans (erase_subset _ _)))
    obtain ⟨u,hu,ua⟩ := get a ha
    obtain ⟨v,hv,vb⟩ := get b hb
    obtain ⟨w,hw,wc⟩ := get c hc
    refine ⟨_,median h hu hv hw,fun r hr => satisfaction ?_⟩
    by_cases h₁ : r = a
    · subst r
      exact .inr (.inr ⟨vb _ (mem_erase.mpr ⟨hab,hr⟩),wc _ (mem_erase.mpr ⟨hac,hr⟩)⟩)
    have h₂ := ua r (mem_erase.mpr ⟨h₁,hr⟩)
    by_cases h₃ : r = b
    · subst r
      exact .inr (.inl ⟨h₂,wc _ (mem_erase.mpr ⟨hbc,hr⟩)⟩)
    exact .inl ⟨h₂,vb _ (mem_erase.mpr ⟨h₃,hr⟩)⟩

variable [DecidableEq ι] [Fintype ι]

def Judgment (B : Box ι) (S : Finset (Request ι)) :=
  ∃ p q, Inside p ∧ Matches B p q ∧ ∀ r ∈ S, Satisfied r ⟨p,loading p q⟩

theorem admissible_iff (h : Regular B) (u : Profile ι) :
    Admissible B u ↔ Inside u.p ∧ ∃ q, Matches B u.p q ∧ loading u.p q = u.x := by
  unfold Admissible
  exact and_congr_right fun hp => (loading_iff h hp).symm

theorem judgment_iff (h : Regular B) (S : Finset (Request ι)) :
    Judgment B S ↔ Accept B S := by
  constructor
  · rintro ⟨p,q,hp,hq,hr⟩
    exact ⟨⟨p,loading p q⟩,(admissible_iff h _).mpr ⟨hp,q,hq,rfl⟩,hr⟩
  · rintro ⟨⟨p,x⟩,hu,hr⟩
    obtain ⟨hp,q,hq,hx⟩ := (admissible_iff h _).mp hu
    change loading p q = x at hx
    exact ⟨p,q,hp,hq,by rw [hx]; exact hr⟩

/-- The witnesses for different small batches need not share a prevalence. -/
theorem two_request (h : Regular B) (S : Finset (Request ι)) :
    Judgment B S ↔ ∀ T ⊆ S, T.card ≤ 2 → Judgment B T := by
  simp only [judgment_iff h]
  exact consensus h S

theorem median_law (h : Regular B) {p q r : ℝ} {a b c : Rates ι}
    (hp : Inside p) (hq : Inside q) (hr : Inside r)
    (ha : Matches B p a) (hb : Matches B q b) (hc : Matches B r c) :
    ∃ d, Matches B (mid p q r) d ∧ ∀ i, loading (mid p q r) d i =
      mid (loading p a i) (loading q b i) (loading r c i) := by
  have u := (admissible_iff h ⟨p,loading p a⟩).mpr ⟨hp,_,ha,rfl⟩
  have v := (admissible_iff h ⟨q,loading q b⟩).mpr ⟨hq,_,hb,rfl⟩
  have w := (admissible_iff h ⟨r,loading r c⟩).mpr ⟨hr,_,hc,rfl⟩
  obtain ⟨_,d,hd,he⟩ := (admissible_iff h _).mp (median h u v w)
  exact ⟨d,hd,fun i => congrFun he i⟩

end Panel
