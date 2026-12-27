import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

namespace SpanScale
noncomputable section

variable {X Y : Type}

abbrev MatrixOn (X : Type) := X → X → ℝ

structure Law (D : MatrixOn X) : Prop where
  diag : ∀ a, D a a = 0
  symm : ∀ a b, D a b = D b a
  tri : ∀ a b c, D a c ≤ D a b + D b c

def MetricLaw (D : MatrixOn X) := Law D ∧ ∀ a b, a ≠ b → 0 < D a b

def Dominates (D : MatrixOn X) (f : X → ℝ) := ∀ a b, D a b ≤ f a + f b

def Tight (D : MatrixOn X) (f : X → ℝ) :=
  Dominates D f ∧ ∀ a, ∃ b, D a b = f a + f b

def Near (f g : X → ℝ) (s : ℝ) := ∀ x, f x ≤ g x + s

def Bounded (U : MatrixOn Y) (F : Y → X → ℝ) :=
  ∀ a b, Near (F a) (F b) (U a b)

/-- Distances in the tight span lie in the specified windows. -/
def Fits (D : MatrixOn X) (L U : MatrixOn Y) :=
  ∃ F : Y → X → ℝ, (∀ a, Tight D (F a)) ∧ Bounded U F ∧
    ∀ a b, ∃ x, F a x + L a b ≤ F b x

def scaled (d : MatrixOn Y) (t : ℝ) : MatrixOn Y := fun a b => t * d a b

def Embeds (D : MatrixOn X) (d : MatrixOn Y) (t : ℝ) :=
  Fits D (scaled d t) (scaled d t)

variable {D : MatrixOn X} {f g : X → ℝ}

theorem positive (hd : Law D) (a b : X) : 0 ≤ D a b := by
  have h := hd.tri a b a
  rw [hd.diag, hd.symm b a] at h
  linarith

theorem scale_law (hd : Law D) {t : ℝ} (ht : 0 ≤ t) : Law (scaled D t) := by
  refine ⟨fun a => ?_,fun a b => ?_,fun a b c => ?_⟩
  · simp [scaled,hd.diag]
  · exact congrArg (t * ·) (hd.symm a b)
  · simpa only [scaled,mul_add] using mul_le_mul_of_nonneg_left (hd.tri a b c) ht

theorem nonnegative (hd : Law D) (hf : Dominates D f) (a : X) : 0 ≤ f a := by
  have h := hf a a
  rw [hd.diag] at h
  linarith

theorem lipschitz (hd : Law D) (hf : Tight D f) (a b : X) : f a ≤ f b + D a b := by
  obtain ⟨c,hc⟩ := hf.2 a
  linarith [hd.tri a b c,hf.1 b c]

theorem directed (hg : Tight D g) {s : ℝ} :
    (∃ x, f x + s ≤ g x) ↔ ∃ a b, f a + g b + s ≤ D a b := by
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨b,hb⟩ := hg.2 a
    exact ⟨a,b,by linarith⟩
  · rintro ⟨a,b,h⟩
    exact ⟨a,by linarith [hg.1 a b]⟩

theorem reverse_witness (hf : Tight D f) (hg : Tight D g) {s : ℝ}
    (h : ∃ x, f x + s ≤ g x) : ∃ x, g x + s ≤ f x := by
  obtain ⟨a,b,hb⟩ := (directed hg).mp h
  exact ⟨b,by linarith [hf.1 a b]⟩

theorem tight_minimal (hf : Tight D f) (hg : Dominates D g) (h : g ≤ f) : g = f := by
  funext x
  obtain ⟨y,hy⟩ := hf.2 x
  linarith [hg x y,h x,h y]

end
end SpanScale
