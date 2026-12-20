import Peak

namespace FixedParts

open Finset

def words : List ℕ → ℤ → Finset (List ℕ)
  | [], x => if x = 0 then {[]} else ∅
  | u::A, x => (range u).biUnion fun i =>
      (words A (x-1-i)).image (List.cons (i+1))

def Fits (L A : List ℕ) : Prop :=
  List.Forall₂ (fun j u => 0 < j ∧ j ≤ u) L A

theorem words_card (A : List ℕ) (x : ℤ) : (words A x).card = W A x := by
  induction A generalizing x with
  | nil =>
    rw [words,W]
    split <;> simp
  | cons u A ih =>
    rw [words,W,window]
    refine (card_biUnion ?_).trans ?_
    · intro i _ j _ hij
      apply disjoint_left.mpr
      intro L h g
      obtain ⟨M,_,rfl⟩ := mem_image.mp h
      obtain ⟨N,_,e⟩ := mem_image.mp g
      exact hij (Nat.succ.inj (List.cons.inj e).1.symm)
    apply sum_congr rfl
    intro i _
    rw [card_image_of_injective _ (by intro L M h; exact (List.cons.inj h).2),ih]

theorem words_spec (A L : List ℕ) (x : ℤ) :
    L ∈ words A x ↔ Fits L A ∧ (L.sum : ℤ) = x := by
  induction A generalizing x L with
  | nil =>
    constructor
    · intro h
      rw [words] at h
      split at h
      · rw [mem_singleton] at h
        subst L
        exact ⟨List.Forall₂.nil,by simp_all⟩
      simp at h
    · rintro ⟨h,rfl⟩
      cases h
      simp [words]
  | cons u A ih =>
    rw [words,mem_biUnion]
    constructor
    · rintro ⟨i,hi,hm⟩
      obtain ⟨M,hm1,rfl⟩ := mem_image.mp hm
      obtain ⟨h,s⟩ := (ih _ _).mp hm1
      rw [mem_range] at hi
      refine ⟨List.Forall₂.cons ⟨by omega,by omega⟩ h,?_⟩
      rw [List.sum_cons]
      omega
    rintro ⟨h,s⟩
    cases h with
    | @cons j u L A hu h =>
      rw [List.sum_cons] at s
      refine ⟨j-1,mem_range.mpr (by omega),mem_image.mpr ⟨L,(ih _ _).mpr ⟨h,by omega⟩,?_⟩⟩
      rw [Nat.sub_add_cancel (by omega)]

theorem fits_const (L : List ℕ) (n q : ℕ) :
    Fits L (List.replicate n q) ↔
      L.length=n ∧ ∀ j ∈ L, 0 < j ∧ j ≤ q := by
  induction n generalizing L with
  | zero =>
    rw [List.replicate_zero]
    constructor
    · intro h; cases h; simp
    · rintro ⟨h,_⟩
      rw [List.length_eq_zero_iff.mp h]
      exact List.Forall₂.nil
  | succ n ih =>
    rw [List.replicate_succ]
    cases L with
    | nil => constructor <;> intro h; cases h; simp at h
    | cons a L =>
      rw [show Fits (a::L) (q::List.replicate n q) ↔
        (0 < a ∧ a ≤ q) ∧ Fits L (List.replicate n q) from List.forall₂_cons,ih]
      simp [and_assoc,and_left_comm,and_comm]

def compositions (n k q : ℕ) : Finset (List ℕ) :=
  (words (List.replicate n q) k).filter (fun L => L.max? = some q)

theorem compositions_spec (L : List ℕ) (n k q : ℕ) :
    L ∈ compositions n k q ↔
      L.length=n ∧ (∀ j ∈ L, 0 < j) ∧ L.sum=k ∧ L.max? = some q := by
  rw [compositions,mem_filter,words_spec,fits_const]
  constructor
  · rintro ⟨⟨⟨len,h⟩,s⟩,e⟩
    exact ⟨len,fun j hj => (h j hj).1,by omega,e⟩
  rintro ⟨len,h,s,e⟩
  exact ⟨⟨⟨len,fun j hj => ⟨h j hj,(List.max?_eq_some_iff.mp e).2 j hj⟩⟩,by omega⟩,e⟩

theorem cap_subset (n k q : ℕ) :
    words (List.replicate n q) k ⊆ words (List.replicate n (q+1)) k := by
  intro L h
  rw [words_spec,fits_const] at h ⊢
  exact ⟨⟨h.1.1,fun j hj => ⟨(h.1.2 j hj).1,Nat.le_succ_of_le (h.1.2 j hj).2⟩⟩,h.2⟩

theorem set_difference (n k q : ℕ) :
    compositions n k (q+1) =
      words (List.replicate n (q+1)) k \ words (List.replicate n q) k := by
  ext L
  rw [compositions,mem_filter,mem_sdiff, List.max?_eq_some_iff]
  rw [words_spec,words_spec,fits_const,fits_const]
  constructor
  · rintro ⟨h,g,_⟩
    exact ⟨h,fun t => by have := t.1.2 _ g; omega⟩
  rintro ⟨h,g⟩
  refine ⟨h,?_,fun j hj => (h.1.2 j hj).2⟩
  by_contra hn
  apply g
  refine ⟨⟨h.1.1,?_⟩,h.2⟩
  intro j hj
  have t := h.1.2 j hj
  have ne : j ≠ q+1 := fun e => hn (e ▸ hj)
  omega

theorem exact_card (n k q : ℕ) :
    (compositions n k (q+1)).card = exactAt n k q := by
  rw [set_difference,card_sdiff_of_subset (cap_subset n k q),words_card,words_card]
  rfl

end FixedParts
