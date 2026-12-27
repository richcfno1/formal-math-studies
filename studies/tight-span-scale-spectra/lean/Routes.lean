import Potential

namespace SpanScale
noncomputable section
open Finset

abbrev Form := ℝ × ℝ

def value (a : Form) (t : ℝ) := a.1 + t * a.2

def combine (A B : Finset Form) : Finset Form :=
  (A ×ˢ B).image fun p => (p.1.1 + p.2.1, p.1.2 + p.2.2)

def Peak (A : Finset Form) (t v : ℝ) :=
  (∀ a ∈ A, value a t ≤ v) ∧ ∃ a ∈ A, value a t = v

variable {A B : Finset Form} {t u v : ℝ}

theorem peak_add (ha : Peak A t u) (hb : Peak B t v) : Peak (combine A B) t (u+v) := by
  have e (a b : Form) :
      value (a.1 + b.1,a.2 + b.2) t = value a t + value b t := by
    simp only [value,mul_add]
    exact add_add_add_comm _ _ _ _
  constructor
  · intro c hc
    obtain ⟨⟨a,b⟩,hm,rfl⟩ := mem_image.mp hc
    obtain ⟨h1,h2⟩ := mem_product.mp hm
    rw [e]
    exact add_le_add (ha.1 _ h1) (hb.1 _ h2)
  obtain ⟨a,ha,h1⟩ := ha.2
  obtain ⟨b,hb,h2⟩ := hb.2
  have hm : (a,b) ∈ A ×ˢ B := mem_product.mpr ⟨ha,hb⟩
  exact ⟨_,mem_image_of_mem _ hm,(e a b).trans (congrArg₂ (· + ·) h1 h2)⟩

theorem peak_union (ha : Peak A t u) (hb : Peak B t v) : Peak (A ∪ B) t (max u v) := by
  constructor
  · intro c hc
    rcases mem_union.mp hc with h|h
    · exact (ha.1 _ h).trans (le_max_left _ _)
    · exact (hb.1 _ h).trans (le_max_right _ _)
  rcases le_total v u with h|h
  · obtain ⟨a,ha,h1⟩ := ha.2
    exact ⟨a,mem_union_left _ ha,h1.trans (max_eq_left h).symm⟩
  obtain ⟨b,hb,h2⟩ := hb.2
  exact ⟨b,mem_union_right _ hb,h2.trans (max_eq_right h).symm⟩

variable {I : Type}

def forms (g : I → I → Form) : List I → I → I → Finset Form
  | [] => fun i j => {g i j}
  | k :: s => fun i j =>
      forms g s i j ∪ combine (forms g s i k) (forms g s k j)

theorem route_peak (g : I → I → Form) (w : MatrixOn I) (h : ∀ i j, value (g i j) t = w i j)
    (s : List I) (i j : I) : Peak (forms g s i j) t (close w s i j) := by
  induction s generalizing i j with
  | nil => simp [Peak,forms,close,h]
  | cons k s ih => exact peak_union (ih i j) (peak_add (ih i k) (ih k j))

def itinerary [Fintype I] : List I := (univ : Finset I).toList

def cuts [Fintype I] (g : I → I → Form) :=
  univ.biUnion fun i => forms g itinerary i i

theorem finite_test [Fintype I] [Nonempty I] (g : I → I → Form) (w : MatrixOn I)
    (h : ∀ i j, value (g i j) t = w i j) :
    Potential w ↔ ∀ a ∈ cuts g, value a t ≤ 0 := by
  rw [potential_test w (s := itinerary) (by simp [itinerary])]
  constructor
  · intro hn a ha
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp ha
    exact ((route_peak g w h itinerary i i).1 _ hi).trans (hn _)
  · intro hn i
    obtain ⟨a,ha,e⟩ := (route_peak g w h itinerary i i).2
    exact e ▸ hn a (mem_biUnion.mpr ⟨i,mem_univ _,ha⟩)

end
end SpanScale
