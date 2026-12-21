import SlopeDefs

/-! Products on disjoint coordinates. Adapted from the companion workspace's
transport/Blocks and transport/Schedule, with arbitrary finite block types. -/
namespace Slope
open Finset
variable {α I : Type} [DecidableEq α] [DecidableEq I] [Fintype I]

def Meets (A B C : Fam α) : Prop := ∀ a ∈ A, ∀ b ∈ B, a ∩ b ∈ C

def pack (v : I → Finset α) : Finset (I × α) :=
  univ.biUnion fun i => (v i).image fun a => (i,a)

theorem mem_pack {v : I → Finset α} {i : I} {a : α} :
    (i,a) ∈ pack v ↔ a ∈ v i := by simp [pack]

attribute [simp] mem_pack

theorem injective_pack : Function.Injective (pack (α := α) (I := I)) := by
  intro v w e
  funext i
  ext a
  exact (mem_pack (i := i) (a := a) (v := v)).symm.trans (by rw [e, mem_pack])

def box (V : I → Fam α) : Fam (I × α) :=
  (Fintype.piFinset V).image pack

theorem mem_box {V : I → Fam α} {a} :
    a ∈ box V ↔ ∃ v, (∀ i, v i ∈ V i) ∧ pack v = a := by
  simp [box,Fintype.mem_piFinset]

theorem box_size (V : I → Fam α) : (box V).card = ∏ i, (V i).card := by
  rw [box,card_image_of_injective _ injective_pack,Fintype.card_piFinset]

noncomputable def freq (A : Fam α) (x : α) := (degree A x : ℝ) / A.card

theorem box_freq (V : I → Fam α) (h : ∀ i, (V i).Nonempty) (i : I) (x : α) :
    freq (box V) (i,x) = freq (V i) x := by
  let g := fun j => if j = i then (V j).filter (fun a => x ∈ a) else V j
  have eq : (Fintype.piFinset V).filter (fun v => (i,x) ∈ pack v) = Fintype.piFinset g := by
    ext v
    simp only [mem_filter, Fintype.mem_piFinset,mem_pack]
    constructor
    · rintro ⟨f,e⟩ j
      by_cases hij : j = i
      · subst j
        simp [g,f,e]
      · simp [g,hij,f]
    · intro f
      have fi := mem_filter.mp (show v i ∈ (V i).filter (fun a => x ∈ a) by simpa [g] using f i)
      refine ⟨fun j => ?_,fi.2⟩
      by_cases e : j = i
      · subst j
        exact fi.1
      · simpa [g,e] using f j
  have e : ∏ j ∈ univ.erase i, (g j).card = ∏ j ∈ univ.erase i, (V j).card := by
    exact prod_congr rfl fun j hj => by simp [g,(mem_erase.mp hj).1]
  have nz : ((↑(∏ j ∈ univ.erase i, (V j).card)) : ℝ) ≠ 0 := by
    exact_mod_cast (prod_ne_zero_iff.mpr fun j _ => (card_pos.mpr (h j)).ne' :
      (∏ j ∈ univ.erase i, (V j).card) ≠ 0)
  rw [freq,box_size,degree,box,filter_image,eq,card_image_of_injective _ injective_pack,
      Fintype.card_piFinset,← mul_prod_erase _ (fun j => (g j).card) (mem_univ i),
      ← mul_prod_erase _ (fun j => (V j).card) (mem_univ i),e,Nat.cast_mul,Nat.cast_mul,
      mul_div_mul_right _ _ nz]
  simp [g,freq,degree]

theorem box_nonempty {V : I → Fam α} (h : ∀ i, (V i).Nonempty) : (box V).Nonempty := by
  choose v f using h
  exact ⟨_,mem_box.mpr ⟨v,f,rfl⟩⟩

theorem box_mono {P Q : I → Fam α} (h : ∀ i, P i ⊆ Q i) : box P ⊆ box Q := by
  intro a ha
  obtain ⟨v,hv,rfl⟩ := mem_box.mp ha
  exact mem_box.mpr ⟨v,fun i => h i (hv i),rfl⟩

theorem box_meets {P Q R : I → Fam α} (h : ∀ i, Meets (P i) (Q i) (R i)) :
    Meets (box P) (box Q) (box R) := by
  intro b hb c hc
  obtain ⟨f,hf,rfl⟩ := mem_box.mp hb
  obtain ⟨g,hg,rfl⟩ := mem_box.mp hc
  refine mem_box.mpr ⟨fun i => f i ∩ g i,fun i => h i _ (hf i) _ (hg i),?_⟩
  ext ⟨i,x⟩
  simp

end Slope
