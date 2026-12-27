import Three
import Extrema

noncomputable section
namespace Lump
open Finset

theorem identified (R : ℝ → ℝ → Prop) :
    (∀ {S T : Type} [Fintype S] [Fintype T] (M : Chain S) (N : Chain T),
      Indistinguishable M N R → (Lumpable M ↔ Lumpable N)) ↔ Three R := by
  rw [← identification, compressed_iff]

theorem homogeneous_failure :
    ∃ M N : Chain Site, Strict M ∧ Strict N ∧ ¬ Lumpable M ∧ Lumpable N ∧
      Indistinguishable M N (fun s t => s = t) := by
  apply invisible
  intro h
  have he : (1 : ℝ) = 0 := h 1 0 (-1) fun s t hs => by
    rw [hs.2.2]
    unfold sample
    ring
  exact one_ne_zero he

def benchmark (s t : ℝ) :=
  (s = 0 ∧ t = 0) ∨ (s = 0 ∧ t = 1/2) ∨ (s = 1/2 ∧ t = 1/2)

theorem irreducible {R : ℝ → ℝ → Prop} (h : ∀ s t, R s t → benchmark s t) :
    Separates R ↔ R 0 0 ∧ R 0 (1/2) ∧ R (1/2) (1/2) := by
  constructor
  · intro e
    constructor
    · by_contra hn
      have hh : (1 : ℝ) = 0 := e 1 (-3) 9 fun s t hs => by
        obtain ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ := h s t hs.2.2
        · exact (hn hs.2.2).elim
        all_goals norm_num [sample]
      exact one_ne_zero hh
    constructor
    · by_contra hn
      have hh : (1 : ℝ) = 0 := e 1 0 (-1) fun s t hs => by
        obtain ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ := h s t hs.2.2
        · norm_num [sample]
        · exact (hn hs.2.2).elim
        · norm_num [sample]
      exact one_ne_zero hh
    · by_contra hn
      have hh : (1 : ℝ) = 0 := e 1 (-1) 1 fun s t hs => by
        obtain ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ := h s t hs.2.2
        · norm_num [sample]
        · norm_num [sample]
        · exact (hn hs.2.2).elim
      exact one_ne_zero hh
  · rintro ⟨h1,h2,h3⟩ a b c hs
    have e1 := hs 0 0 ⟨by norm_num,by norm_num,h1⟩
    have e2 := hs 0 (1/2) ⟨by norm_num,by norm_num,h2⟩
    have e3 := hs (1/2) (1/2) ⟨by norm_num,by norm_num,h3⟩
    unfold sample at *
    linarith

theorem transfer {R : ℝ → ℝ → Prop} {A L : ℝ} (h : Bound R A) (hle : A ≤ L) :
    Bound R L := by
  intro a b c e he h0
  exact le_trans (h a b c e he h0) (mul_le_mul_of_nonneg_right hle he)

/-- Optimal Lipschitz constants for a bounded orientation interval. -/
theorem three_rates {p q L : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (hpq : p ≤ q)
    (hq1 : q ≤ 1) (hL : 0 ≤ L) :
    (Stable (square p q) L ↔ fullRate p q ≤ L) ∧
    (Stable (rising p q) L ↔ upRate p q ≤ L) ∧
    (Stable (falling p q) L ↔ downRate q ≤ L) := by
  simp only [stability _ hL]
  exact ⟨⟨full_lower hp hq hpq, transfer (full_bound hp hq hpq hq1)⟩,
    ⟨up_lower hp hq hpq, transfer (up_bound hp hq hpq hq1)⟩,
    ⟨down_lower hq hpq, transfer (down_bound hp hq hpq hq1)⟩⟩

end Lump
