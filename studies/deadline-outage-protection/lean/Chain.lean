import Intervals
import Mathlib.Data.Finset.Prod

/-! Fixed-size windows with five private slots and single-point contacts. -/
namespace Outage

open Finset

variable {J : Type} [Fintype J] {W : J → Finset ℕ} {H E : Finset ℕ} {b : ℕ}

def segment (last i : ℕ) := Icc (if i = 0 then 0 else 6*i+1)
  (if i = last then 6*i+8 else 6*i+7)

def chain (k : ℕ) (j : Fin (2*k+2)) := segment (2*k+1) j.val

theorem chain_windows (k : ℕ) : Windows (chain k) := by
  intro i u hu v hv t a c
  exact mem_Icc.mpr ⟨(mem_Icc.mp hu).1.trans a,c.trans (mem_Icc.mp hv).2⟩

theorem size_segment (k i : ℕ) :
    (segment (2*k+1) i).card = if i = 0 ∨ i = 2*k+1 then 8 else 7 := by
  rw [segment,Nat.card_Icc]
  split_ifs <;> omega

theorem private_slots {k : ℕ} (S : Finset (Fin (2*k+2))) :
    S.card * 5 ≤ (slots (chain k) S).card := by
  let code := fun z : Fin (2*k+2) × ℕ => 6*z.1.val + 2 + z.2
  have sub : ((S ×ˢ range 5).image code) ⊆ slots (chain k) S := by
    intro t ht
    obtain ⟨⟨i,r⟩,hm,rfl⟩ := mem_image.mp ht
    obtain ⟨a,c⟩ := mem_product.mp hm
    have lt := mem_range.mp c
    refine mem_biUnion.mpr ⟨i,a,?_⟩
    simp only [chain,segment,code,mem_Icc]
    dsimp at lt
    split_ifs <;> omega
  have inj : Set.InjOn code (↑(S ×ˢ range 5)) := by
    rintro ⟨i,r⟩ hr ⟨j,s⟩ hs eq
    have a := mem_range.mp (mem_product.mp hr).2
    have c := mem_range.mp (mem_product.mp hs).2
    dsimp [code] at eq a c
    exact Prod.ext (Fin.ext (by dsimp; omega)) (by dsimp; omega)
  have bound := card_le_card sub
  rw [card_image_of_injOn inj,card_product,card_range] at bound
  exact bound

def Hits (H I : Finset ℕ) : Prop := ∃ t ∈ H, t ∈ I

omit [Fintype J] in
theorem single {i : J} :
    Demand (slots W {i}) H ({i} : Finset J).card b ↔ b < (W i).card ∨ Hits H (W i) := by
  simp only [slots,singleton_biUnion,card_singleton,Demand]
  have eq : 1 ≤ (W i ∩ H).card ↔ Hits H (W i) := by
    rw [← Nat.lt_iff_add_one_le,card_pos]
    simp [Finset.Nonempty,Hits,and_comm]
  rw [eq,Nat.add_comm]
  rfl

theorem chain_test {k : ℕ} (hb : b ≤ 8) :
    Robust (chain k) H b ↔ ∀ i, (chain k i).card ≤ b → Hits H (chain k i) := by
  rw [cut_test]
  constructor
  · exact fun h i e => (single.mp (h {i})).resolve_left e.not_gt
  intro h S
  by_cases e : S.card = 1
  · obtain ⟨i,rfl⟩ := card_eq_one.mp e
    exact single.mpr (or_iff_not_imp_left.mpr fun v => h i (le_of_not_gt v))
  by_cases z : S.card = 0
  · right
    omega
  left
  have hp := private_slots S
  omega

end Outage
