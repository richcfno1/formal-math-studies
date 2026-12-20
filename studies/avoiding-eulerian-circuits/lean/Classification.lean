import AllStarts

namespace Avoid
namespace Lengths

/-- Check just the candidate imbalance z. Inapplicable imbalances pass automatically. -/
def check (C : Lengths) (d : I) (z : ℕ) : Prop :=
  z+2 ≤ C.l d → C.l d % 2 = z % 2 →
    ∃ i, d ≠ i ∧ C.l d + 2*C.l i + 2 ≤ C.size+z ∧
      (C.l i + 2 ≤ z ∨ z + 2 ≤ C.l i)

def Shortest (C : Lengths) (d a : I) :=
  d ≠ a ∧ ∀ b, d ≠ b → C.l a ≤ C.l b

def Test (C : Lengths) : Prop :=
  C.Spread ∧ ∀ d, 2*C.l d ≤ C.size ∧
    ∃ a, C.Shortest d a ∧ C.check d (C.l a-1) ∧ C.check d (C.l a) ∧ C.check d (C.l a+1)

set_option synthInstance.maxSize 8192 in
instance testDecidable (C : Lengths) : Decidable C.Test := by
  unfold Test Spread Shortest check
  infer_instance

variable {C : Lengths} {d a : I}

theorem shortest (C : Lengths) (d : I) : ∃ a, C.Shortest d a := by
  have p : ∀ i : I, ∃ j, i ≠ j := by decide
  let s := Finset.univ.filter (fun a => d ≠ a)
  have ns : s.Nonempty := by
    obtain ⟨i,h⟩ := p d
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  obtain ⟨a,ha,lo⟩ := Finset.exists_min_image s C.l ns
  exact ⟨a,(Finset.mem_filter.mp ha).2,fun i hi => lo i
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)⟩

theorem balances (h : C.Interiors) (d : I) : 2*C.l d ≤ C.size := by
  have := C.ok d
  have e := (h d 1 (C.l d-1) (by decide) (by omega) (by omega)).1
  omega

theorem imbalances (h : C.Interiors) (d : I) (z : ℕ) : C.check d z := by
  intro le eq
  let x := (C.l d-z)/2
  obtain ⟨_,i,ne,ma,e⟩ := h d x (x+z) (by unfold x; omega)
    (by unfold x; omega) (by omega)
  exact ⟨i,ne,by unfold x at *; omega,by omega⟩

theorem auto_check (h : C.Shortest d a) (z : ℕ)
    (apart : C.l a + 2 ≤ z ∨ z+2 ≤ C.l a) : C.check d z := by
  obtain ⟨b,c,p⟩ := C.fill h.1
  have ht := p.total
  have hb := h.2 b p.diff.2.1
  have hc := C.ok c
  exact fun _ _ => ⟨a,h.1,by omega,apart⟩

theorem exhaustive (h : C.Shortest d a)
    (u : C.check d (C.l a-1)) (v : C.check d (C.l a)) (w : C.check d (C.l a+1)) :
    ∀ z, C.check d z := by
  intro z
  by_cases far : C.l a + 2 ≤ z ∨ z+2 ≤ C.l a
  · exact auto_check h z far
  rcases show z=C.l a-1 ∨ z=C.l a ∨ z=C.l a+1 by omega with e|e|e <;> rwa [e]

/-- Classification of all four-path graphs without a direct edge between hubs. -/
theorem classification (C : Lengths) : Doubly C.graph C.size ↔ C.Test := by
  rw [all_starts]
  constructor
  · rintro ⟨s,h⟩
    refine ⟨s,?_⟩
    intro d
    obtain ⟨a,ha⟩ := C.shortest d
    exact ⟨balances h d,a,ha,imbalances h d _,imbalances h d _,imbalances h d _⟩
  · rintro ⟨s,h⟩
    refine ⟨s,?_⟩
    intro d x y hp cut le
    obtain ⟨bound,a,ha,u,v,w⟩ := h d
    obtain ⟨i,ne,lo,e⟩ := exhaustive ha u v w (y-x) (by omega) (by omega)
    exact ⟨by omega,i,ne,by omega,by omega⟩

end Lengths
end Avoid
