import Gains

noncomputable section
namespace WaveGain
open Finset

open scoped Classical

variable {S : Type}

/-- Unassigned variables use the most permissive endpoint of the box. -/
def fill (l : List S) (x : S → ℝ) (c : ℝ) (i : S) := if i ∈ l then x i else c

def Partial (E : Rules S) (l : List S) (H : ℝ) (x : S → ℝ) :=
  ∀ e ∈ E, cmp e.flag (e.gain*fill l x 1 e.src) (fill l x H e.dst)

def lower (E : Rules S) (l : List S) (x : S → ℝ) (v : S) : Ends :=
  insert (1,False) ((E.filter fun e => e.dst = v).image
    fun e => (e.gain*fill l x 1 e.src,e.flag))

def upper (E : Rules S) (l : List S) (x : S → ℝ) (v : S) (H : ℝ) : Ends :=
  insert (H,False) ((E.filter fun e => e.src = v).image
    fun e => (fill l x H e.dst / e.gain,e.flag))

variable {E : Rules S} {l : List S} {x : S → ℝ} {H : ℝ} {v : S}

theorem interleave (hv : v ∉ l) (hH : 1 ≤ H) (hx : Partial (pivot v E) l H x) :
    ∃ z : ℝ, (∀ a ∈ lower E l x v, cmp a.2 a.1 z) ∧ ∀ b ∈ upper E l x v H, cmp b.2 z b.1 := by
  apply bracket _ _ (insert_nonempty _ _) (insert_nonempty _ _)
  intro a ha b hb
  simp only [mem_insert, mem_image, mem_filter] at ha
  simp only [mem_insert, mem_image, mem_filter] at hb
  rcases ha with rfl|⟨e,⟨he,hev⟩,rfl⟩ <;> rcases hb with rfl|⟨f,⟨hf,hfv⟩,rfl⟩
  · exact ⟨hH, by simp⟩
  · have hs := hx f (pivot_sub _ _ hf)
    simp only [hfv, fill, hv, ↓reduceIte] at hs
    simp only [false_or, cmp_div f.pos, fill]
    exact hs
  · have hs := hx e (pivot_sub _ _ he)
    simp only [hev, fill, hv, ↓reduceIte] at hs
    simp only [or_false, fill]
    exact hs
  · have hs := hx (join e f) (pivot_mem.mpr (.inr ⟨e,he,f,hf,hev,hfv,rfl⟩))
    simp only [join, mul_assoc] at hs
    exact (cmp_div f.pos).mpr hs

theorem extend (hv : v ∉ l) (hH : 1 ≤ H) (hloop : Loops E)
    (bx : Box H x) (hx : Partial (pivot v E) l H x) :
    ∃ y, Box H y ∧ Partial E (v::l) H y := by
  obtain ⟨z,hlo,hhi⟩ := interleave hv hH hx
  have h1 : 1 ≤ z := (hlo (1, False) (mem_insert_self _ _)).1
  have h2 : z ≤ H := (hhi (H, False) (mem_insert_self _ _)).1
  let y : S → ℝ := fun i => if i = v then z else x i
  have hy (c : ℝ) : fill (v::l) y c v = z := by simp [fill,y]
  have ht (i : S) (hi : i ≠ v) (c : ℝ) :
      fill (v::l) y c i = fill l x c i := by simp [fill,y,hi]
  refine ⟨y, ?_, ?_⟩
  · intro i
    unfold y
    split
    · exact ⟨h1,h2⟩
    · exact bx i
  intro e he
  by_cases hs : e.src = v <;> by_cases hd : e.dst = v
  · rw [hs,hd,hy,hy,mul_comm]
    have hpos : 0 < z := lt_of_lt_of_le zero_lt_one h1
    simpa only [mul_one] using
      (cmp_mul hpos).mpr (hloop e he (hs.trans hd.symm))
  · rw [hs, hy, ht _ hd]
    apply (cmp_div e.pos).mp
    exact hhi (_,e.flag) (mem_insert_of_mem (mem_image.mpr
      ⟨e,mem_filter.mpr ⟨he,hs⟩,rfl⟩))
  · rw [hd, hy, ht _ hs]
    exact hlo (_,e.flag) (mem_insert_of_mem (mem_image.mpr
      ⟨e,mem_filter.mpr ⟨he,hd⟩,rfl⟩))
  · rw [ht _ hs, ht _ hd]
    exact hx _ (pivot_sub _ _ he)


theorem reconstruct (l : List S) (hH : 1 ≤ H) (hl : Loops (sweep l E))
    (hc : Ceiling (sweep l E) H) : ∃ x, Box H x ∧ Partial E l H x := by
  induction l generalizing E with
  | nil =>
    refine ⟨fun _ => 1, fun _ => ⟨le_rfl,hH⟩, ?_⟩
    intro e he
    simpa only [fill, List.not_mem_nil, ↓reduceIte, mul_one] using hc e he
  | cons v l ih =>
    obtain ⟨x,bx,hx⟩ := ih (E := pivot v E) hl hc
    by_cases hv : v ∈ l
    · refine ⟨x,bx,?_⟩
      intro e he
      have e1 (i : S) : (i ∈ v::l) ↔ i ∈ l := by
        rw [List.mem_cons, or_iff_right_of_imp]
        rintro rfl
        exact hv
      simp only [fill,e1]
      exact hx _ (pivot_sub _ _ he)
    exact extend hv hH (fun e he => hl e (sweep_sub (v::l) E he)) bx hx

def Assign (E : Rules S) (H : ℝ) := ∃ x, Box H x ∧ ∀ e ∈ E, satisfies x e

theorem elimination (all : ∀ i, i ∈ l) (hH : 1 ≤ H) :
    Assign E H ↔ Loops (sweep l E) ∧ Ceiling (sweep l E) H := by
  constructor
  · rintro ⟨a,ba,ha⟩
    have g := sweep_ok l ha
    exact ⟨check_loops (fun i => lt_of_lt_of_le zero_lt_one (ba i).1) g, check_ceiling ba g⟩
  · rintro ⟨hl,hc⟩
    obtain ⟨x,bx,hx⟩ := reconstruct l hH hl hc
    refine ⟨x,bx,fun e he => ?_⟩
    simpa only [satisfies,fill, all, ↓reduceIte] using hx e he


end WaveGain
