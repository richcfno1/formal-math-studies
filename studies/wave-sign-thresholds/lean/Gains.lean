import Bracket

noncomputable section
namespace WaveGain
open Finset

open scoped Classical

/-- A gain inequality g x(src) ≤ x(dst), strict when flagged. -/
structure Arc (S : Type) where
  src : S
  dst : S
  gain : ℝ
  flag : Prop
  pos : 0 < gain

variable {S : Type}
abbrev Rules (S : Type) := Finset (Arc S)

def join (e f : Arc S) : Arc S :=
  ⟨e.src,f.dst,f.gain*e.gain,e.flag ∨ f.flag,mul_pos f.pos e.pos⟩

def satisfies (x : S → ℝ) (e : Arc S) := cmp e.flag (e.gain*x e.src) (x e.dst)

def Box (H : ℝ) (x : S → ℝ) := ∀ i, 1 ≤ x i ∧ x i ≤ H

def Loops (E : Rules S) := ∀ e ∈ E, e.src = e.dst → cmp e.flag e.gain 1

def Ceiling (E : Rules S) (H : ℝ) := ∀ e ∈ E, cmp e.flag e.gain H

/-- Generate all two-arc shortcuts at one pivot. -/
def pivot (v : S) (E : Rules S) : Rules S :=
  E ∪ (((E ×ˢ E).filter fun p => p.1.dst = v ∧ p.2.src = v).image
      fun p => join p.1 p.2)

def sweep : List S → Rules S → Rules S
  | [], E => E
  | v::l, E => sweep l (pivot v E)

theorem pivot_mem {v : S} {E : Rules S} {e : Arc S} :
    e ∈ pivot v E ↔ e ∈ E ∨
      ∃ a ∈ E, ∃ b ∈ E, a.dst = v ∧ b.src = v ∧ join a b = e := by
  simp only [pivot, mem_union, mem_image, mem_filter, mem_product, Prod.exists]
  grind

theorem pivot_sub (v : S) (E : Rules S) : E ⊆ pivot v E :=
  fun _ he => pivot_mem.mpr (.inl he)

theorem sweep_sub (l : List S) (E : Rules S) : E ⊆ sweep l E := by
  induction l generalizing E with
  | nil => exact Subset.rfl
  | cons v l ih => exact Subset.trans (pivot_sub v E) (ih _)

variable {x : S → ℝ} {E : Rules S} {H : ℝ} {e f : Arc S}

theorem compose (he : satisfies x e) (hf : satisfies x f) (h : e.dst = f.src) :
    satisfies x (join e f) := by
  have a := (cmp_mul f.pos).mpr he
  rw [h] at a
  unfold satisfies join
  simp only [mul_assoc]
  exact cmp_trans a hf

theorem sweep_ok (l : List S) (h : ∀ e ∈ E, satisfies x e) :
    ∀ e ∈ sweep l E, satisfies x e := by
  induction l generalizing E with
  | nil => exact h
  | cons v l ih =>
    apply ih
    intro e he
    rcases pivot_mem.mp he with h1|⟨a,ha,b,hb,h1,h2,rfl⟩
    · exact h _ h1
    · exact compose (h _ ha) (h _ hb) (h1.trans h2.symm)

theorem check_loops (h : ∀ i, 0 < x i) (g : ∀ e ∈ E, satisfies x e) : Loops E := by
  intro e he eq
  have w := g e he
  unfold satisfies at w
  rw [eq,mul_comm] at w
  rw [← cmp_mul (h e.dst), mul_one]
  exact w

theorem check_ceiling (h : Box H x) (g : ∀ e ∈ E, satisfies x e) : Ceiling E H := by
  intro e he
  have a : e.gain ≤ e.gain*x e.src := le_mul_of_one_le_right e.pos.le (h _).1
  exact ⟨a.trans ((g _ he).1.trans (h _).2),
    fun d => a.trans_lt (((g _ he).2 d).trans_le (h _).2)⟩

end WaveGain
