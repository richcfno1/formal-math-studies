import Routes

/-! A shortest-path existence test for a sparse signed sum system.
No test needs to have an observed partner. -/

noncomputable section
namespace Panel
open Finset

variable {ι : Type} [DecidableEq ι] [Fintype ι]

def routes (g : Arcs ι) := close g univ.toList

def costs (g : Arcs ι) (v : ι → ℝ) (j : ι) : Finset ℝ :=
  univ.biUnion fun i => (routes g i j).image fun a => v i + a

variable (g : Arcs ι) (v : ι → ℝ)

theorem cost_mem {i j : ι} {a : ℝ} (h : a ∈ routes g i j) :
    v i + a ∈ costs g v j :=
  mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨a,h,rfl⟩⟩

theorem cost_nonempty (j : ι) : (costs g v j).Nonempty := ⟨_,cost_mem g v (loop g j _)⟩

def wave (j : ι) : ℝ := (costs g v j).min' (cost_nonempty g v j)

theorem wave_le {i j : ι} {a : ℝ} (h : a ∈ routes g i j) : wave g v j ≤ v i + a :=
  min'_le _ _ (cost_mem g v h)

theorem wave_root (j : ι) : ∃ i a, a ∈ routes g i j ∧ wave g v j = v i + a := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp (min'_mem _ (cost_nonempty g v j))
  obtain ⟨a,ha,hb⟩ := mem_image.mp hi
  exact ⟨i,a,ha,hb.symm⟩

theorem wave_cap (j : ι) : wave g v j ≤ v j := by
  simpa only [add_zero] using wave_le g v (loop g j _)

theorem wave_potential (h : Clean (routes g)) : Potential g (wave g v) := by
  intro i j a ha
  obtain ⟨k,b,hb,hk⟩ := wave_root g v i
  obtain ⟨c,hc,he⟩ := splice g h (mem_toList.mpr (mem_univ _)) hb (direct g ha _)
  linarith [wave_le g v hc]

abbrev Vertex (ι : Type) := Bool × ι

def plus (i : ι) : Vertex ι := (true,i)
def minus (i : ι) : Vertex ι := (false,i)

def mirror (a : Vertex ι) : Vertex ι := (!a.1,a.2)

def signed (x : ι → ℝ) (a : Vertex ι) := if a.1 then x a.2 else -x a.2

def Paired (f : Arcs (Vertex ι)) := ∀ i j, f i j = f (mirror j) (mirror i)

def Cuts (f : Arcs (Vertex ι)) (u : ι → ℝ) :=
  ∀ i j a, a ∈ routes f (plus i) (minus j) → -u j ≤ u i + a

variable (f : Arcs (Vertex ι)) (u : ι → ℝ)

theorem auxiliary_ceiling :
    ∃ M : ℝ, ∀ i j a, a ∈ routes f (minus i) (minus j) → -u j ≤ M + a := by
  let b := univ.biUnion fun i => univ.biUnion fun j =>
    (routes f (minus i) (minus j)).image fun a => -u j - a
  obtain ⟨M,hM⟩ := b.exists_le
  exact ⟨M,fun i j a ha => sub_le_iff_le_add.mp (hM _ (mem_biUnion.mpr
    ⟨i,mem_univ _,mem_biUnion.mpr ⟨j,mem_univ _,mem_image.mpr ⟨a,ha,rfl⟩⟩⟩))⟩

theorem unsigned_extension (hc : Clean (routes f)) (hu : Cuts f u) :
    ∃ y, Potential f y ∧ (∀ i, y (plus i) ≤ u i) ∧ ∀ j, -u j ≤ y (minus j) := by
  obtain ⟨M,hM⟩ := auxiliary_ceiling f u
  let v : Vertex ι → ℝ := fun i => if i.1 then u i.2 else M
  refine ⟨_,wave_potential f v hc,fun i => wave_cap f v (plus i),?_⟩
  intro j
  obtain ⟨⟨b,i⟩,a,ha,hb⟩ := wave_root f v (minus j)
  rw [hb]
  cases b
  · exact hM _ _ _ ha
  · exact hu _ _ _ ha

def centered (y : Vertex ι → ℝ) (i : ι) := (y (plus i) - y (minus i)) / 2

omit [Fintype ι] [DecidableEq ι] in
theorem centered_eq (y : Vertex ι → ℝ) (i : Vertex ι) :
    signed (centered y) i = (y i - y (mirror i)) / 2 := by
  rcases i with ⟨b,i⟩
  cases b <;> simp [signed,centered,mirror,plus,minus]
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem centered_potential {y : Vertex ι → ℝ} (hf : Paired f) (hy : Potential f y) :
    Potential f (signed (centered y)) := by
  intro i j a ha
  have h := hy i j a ha
  rw [hf] at ha
  rw [centered_eq,centered_eq]
  linarith [hy _ _ _ ha]

theorem signed_iff (hf : Paired f) :
    (∃ x, Potential f (signed x) ∧ ∀ i, x i ≤ u i) ↔ Clean (routes f) ∧ Cuts f u := by
  constructor
  · rintro ⟨x,hx,h⟩
    have he : Potential (routes f) (signed x) := routed _ hx _
    constructor
    · intro i a ha; linarith [he i i a ha]
    · intro i j a ha
      have hp : -x j ≤ x i + a := he _ _ _ ha
      linarith [h i,h j]
  · rintro ⟨hc,hu⟩
    obtain ⟨y,hy,hp,hm⟩ := unsigned_extension f u hc hu
    exact ⟨_,centered_potential f hf hy,fun i => by unfold centered; linarith [hp i,hm i]⟩

end Panel
