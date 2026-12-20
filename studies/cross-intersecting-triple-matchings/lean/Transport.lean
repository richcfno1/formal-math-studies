import Affine
import Orders

/-! Relabeling and removal of unused points. -/
namespace Cross
open Finset
variable {V W : Type} [DecidableEq W] {k : ℕ} {F : Family V}

def relabel (f : V → W) (F : Family V) : Family W := F.image (image (image f))

theorem relabel_score (f : V → W) (a : Function.Injective f) (F : Family V) :
    score (relabel f F) = score F := by
  rw [relabel,score,sum_image (image_injective (image_injective a)).injOn]
  simp only [score,card_image_of_injective _ (image_injective a)]

theorem relabel_valid (f : V → W) (a : Function.Injective f) :
    Valid k (relabel f F) ↔ Valid k F := by
  let b := image f
  have i := image_injective a
  have j := image_injective i
  have m {X Y : Block V} : Disjoint (b X) (b Y) ↔ Disjoint X Y := by
    rw [disjoint_left,disjoint_left]
    constructor
    · intro h x x' y
      exact h (mem_image_of_mem f x') (mem_image_of_mem f y)
    · intro h z u v
      obtain ⟨x,x',rfl⟩ := mem_image.mp u
      obtain ⟨y,y',e⟩ := mem_image.mp v
      exact h x' (a e ▸ y')
  simp only [Valid,relabel,card_image_of_injective _ j,forall_mem_image,
    card_image_of_injective _ i,card_image_of_injective _ a,ne_eq,
    i.eq_iff,j.eq_iff,← not_disjoint_iff]
  simp only [show ∀ X Y : Block V, Disjoint (image f X) (image f Y) ↔ Disjoint X Y from
    fun _ _ => m]

theorem transport (f : Cell → W) : relabel f (plane id) = plane f := by
  simp only [relabel,plane,rows,image_insert,image_singleton,image_image]
  have e : image f ∘ row id = row f := by funext i; simp [row,image_image,Function.comp_def]
  have p : image f ∘ line id = line f := by funext i; simp [line,image_image,Function.comp_def]
  rw [e,p]

theorem affine_data {A : Family W} (h : Affine A) : Valid 3 A ∧ score A = 24 := by
  obtain ⟨f,a,rfl⟩ := h
  rw [← transport,relabel_valid f a,relabel_score f a]
  exact ⟨plane_valid,plane_score⟩

variable [DecidableEq V]

def support (F : Family V) := (F.biUnion id).biUnion id

theorem restrict_family (F : Family V) :
    ∃ R : Family (support F), relabel Subtype.val R = F := by
  let b := fun (X : Block V) => X.subtype (· ∈ support F)
  have inside (C : Class V) (c : C ∈ F) (X : Block V) (x : X ∈ C) :
      X ⊆ support F := by
    intro y z
    exact mem_biUnion.mpr ⟨X,mem_biUnion.mpr ⟨C,c,x⟩,z⟩
  have one (C : Class V) (c : C ∈ F) (X : Block V) (x : X ∈ C) :
      (b X).image Subtype.val = X := by
    change image (Function.Embedding.subtype (· ∈ support F)) (X.subtype _) = _
    rw [← map_eq_image,subtype_map,filter_true_of_mem]
    exact fun _ m => inside C c X x m
  refine ⟨F.image (image b),?_⟩
  rw [relabel,image_image]
  conv_rhs => rw [← image_id (s := F)]
  apply image_congr
  intro C c
  simp only [Function.comp_apply,image_image,id_eq]
  conv_rhs => rw [← image_id (s := C)]
  exact image_congr (fun X x => one C c X x)

theorem class_count (h : Valid k F) : 2*F.card ≤ Nat.choose (2*k) k := by
  obtain ⟨R,r⟩ := restrict_family F
  have a : Function.Injective (@Subtype.val V (· ∈ support F)) := Subtype.val_injective
  have q : Valid k R := by rw [← relabel_valid _ a,r]; exact h
  have e := congrArg Finset.card r
  rw [relabel,card_image_of_injective _ (image_injective (image_injective a))] at e
  rw [← e]
  exact bollobas q

end Cross
