import UTUpper

/-! # Sparse shared-sample information on finite ultrametrics -/

namespace TreeD
open Finset
noncomputable section
open scoped Classical

/-- Each positive distance labels at most one branching ball.
Any number of branches at that ball is allowed. -/
structure Space (X : Type*) where
  d : X → X → ℕ
  sep : ∀ x y, d x y = 0 ↔ x = y
  sym : ∀ x y, d x y = d y x
  ultra : ∀ x y z, d x z ≤ max (d x y) (d y z)
  single : ∀ x y z w, 0 < d x y → d x y = d z w → d x z ≤ d x y

variable {X Y : Type*} [Fintype X] [Fintype Y]
variable (G : Space X) (H : Space Y) {i j : ℕ} {x y : X}

def sphere (x : X) (i : ℕ) := univ.filter (fun y => G.d x y = i)
def clade (i : ℕ) := univ.filter (fun x => (sphere G x i).Nonempty)
def pairMass (i : ℕ) := ∑ x, (sphere G x i).card
def joint (i j : ℕ) := ∑ x, (sphere G x i).card * (sphere G x j).card
def cooccur (i j : ℕ) := ∃ x, x ∈ clade G i ∧ x ∈ clade G j

theorem in_clade : x ∈ clade G i ↔ ∃ y, G.d x y = i := by
  simp [clade,sphere,Finset.Nonempty]

theorem shared : 0 < joint G i j ↔ cooccur G i j := by
  rw [joint,Finset.sum_pos_iff_of_nonneg (by intros;omega)]
  simp only [cooccur,clade,mem_filter,mem_univ,true_and,← card_pos, Nat.pos_iff_ne_zero,ne_eq,mul_eq_zero,not_or]

theorem zero_column (i : ℕ) : joint G i 0 = pairMass G i := by
  classical
  refine sum_congr rfl fun x _ => ?_
  have he : sphere G x 0 = {x} := by ext y; simp [sphere,G.sep,eq_comm]
  rw [he,card_singleton,mul_one]

theorem active : 0 < pairMass G i ↔ (clade G i).Nonempty := by
  rw [pairMass,Finset.sum_pos_iff_of_nonneg (by intros;omega)]
  simp only [mem_univ,true_and,card_pos]
  exact ⟨fun ⟨x,h⟩ => ⟨x,mem_filter.mpr ⟨mem_univ _,h⟩⟩, fun ⟨x,h⟩ => ⟨x,(mem_filter.mp h).2⟩⟩

theorem close (hi : 0 < i) (hx : x ∈ clade G i) (hy : y ∈ clade G i) :
    G.d x y ≤ i := by
  obtain ⟨v,hv⟩ := (in_clade G).mp hx
  obtain ⟨w,hw⟩ := (in_clade G).mp hy
  exact hv ▸ G.single x v y w (hv.symm ▸ hi) (hv.trans hw.symm)

theorem transport (hx : x ∈ clade G i) (h : G.d x y ≤ i) : y ∈ clade G i := by
  obtain ⟨z,hz⟩ := (in_clade G).mp hx
  rw [in_clade]
  by_cases hh : G.d x y = i
  · exact ⟨x,(G.sym _ _).trans hh⟩
  have hl := G.ultra x y z
  have hr := G.ultra y x z
  rw [G.sym y x] at hr
  exact ⟨z,by omega⟩

theorem nested (hi : 0 < i) (hij : i ≤ j) (h : cooccur G i j) :
    clade G i ⊆ clade G j := by
  obtain ⟨x,hx,hx'⟩ := h
  intro y hy
  exact transport G hx' ((close G hi hx hy).trans hij)

theorem row_sum (hi : 0 < i) (hx : x ∈ clade G i) :
    ∑ j ∈ range (i+1), (sphere G x j).card = (clade G i).card := by
  classical
  have hd : (↑(range (i+1)) : Set ℕ).PairwiseDisjoint (sphere G x) := by
    intro a _ b _ e
    apply disjoint_left.mpr
    intro y hy hy'
    exact e ((mem_filter.mp hy).2.symm.trans (mem_filter.mp hy').2)
  rw [← card_biUnion hd]
  apply congrArg Finset.card
  ext y
  rw [mem_biUnion]
  constructor
  · rintro ⟨j,hj,hy⟩
    exact transport G hx ((mem_filter.mp hy).2.le.trans (Nat.le_of_lt_succ (mem_range.mp hj)))
  intro hy
  exact ⟨G.d x y,mem_range.mpr (Nat.lt_succ_of_le (close G hi hx hy)),
    mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

theorem restricted_mass (hj : 0 < j) (hji : j ≤ i) :
    ∑ x ∈ clade G i, (sphere G x j).card =
      if cooccur G j i then pairMass G j else 0 := by
  classical
  split
  · next h =>
      apply sum_subset (subset_univ _)
      intro x _ hx
      by_contra! hn
      exact hx (nested G hj hji h (mem_filter.mpr ⟨mem_univ _,card_pos.mp (Nat.pos_of_ne_zero hn)⟩))
  · next h =>
      apply sum_eq_zero
      intro x hx
      by_contra! hn
      exact h ⟨x, mem_filter.mpr ⟨mem_univ _,card_pos.mp (Nat.pos_of_ne_zero hn)⟩, hx⟩

theorem clade_identity (hi : 0 < i) :
    (clade G i).card^2 =
      (∑ k ∈ range i, if cooccur G (k+1) i then pairMass G (k+1) else 0) +
      (clade G i).card := by
  have ha : (clade G i).card^2 =
      ∑ x ∈ clade G i, ∑ j ∈ range (i+1), (sphere G x j).card := by
    rw [pow_two,← show (clade G i).card • (clade G i).card = (clade G i).card * (clade G i).card from rfl,← sum_const]
    exact sum_congr rfl fun x hx => (row_sum G hi hx).symm
  rw [ha,sum_comm,sum_range_succ']
  congr 1
  · exact sum_congr rfl fun k hk =>
      restricted_mass G (by omega) (Nat.succ_le_of_lt (mem_range.mp hk))
  have he (x : X) : (sphere G x 0).card = 1 := by
    have h : sphere G x 0 = {x} := by ext y; simp [sphere,G.sep,eq_comm]
    rw [h,card_singleton]
  simp [he]

def Observed :=
  (∀ i, pairMass G i = pairMass H i) ∧
  (∀ i j, 0 < i → i < j → (cooccur G i j ↔ cooccur H i j))

theorem clade_eq (h : Observed G H) (hi : 0 < i) : (clade G i).card = (clade H i).card := by
  have ht : (clade G i).Nonempty ↔ (clade H i).Nonempty := by
    rw [← active,← active,h.1]
  by_cases hu : (clade G i).Nonempty
  · have hv := card_pos.mpr (ht.mp hu)
    have hw := card_pos.mpr hu
    have he : (∑ k ∈ range i, if cooccur G (k+1) i then pairMass G (k+1) else 0) =
           ∑ k ∈ range i, if cooccur H (k+1) i then pairMass H (k+1) else 0 := by
      refine sum_congr rfl fun k hk => ?_
      have hk' := mem_range.mp hk
      have he : cooccur G (k+1) i ↔ cooccur H (k+1) i := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk') with e|l
        · rw [show k+1=i from e]
          exact iff_of_true (let ⟨x,hx⟩ := hu; ⟨x,hx,hx⟩)
            (let ⟨y,hy⟩ := ht.mp hu; ⟨y,hy,hy⟩)
        exact h.2 _ _ (by omega) l
      rw [h.1,if_congr he rfl rfl]
    have hh := clade_identity G hi
    rw [he] at hh
    have hh' := clade_identity H hi
    rcases lt_trichotomy (clade G i).card (clade H i).card with l|e|l
    · nlinarith
    · exact e
    · nlinarith
  · have hv := mt ht.mpr hu
    exact Nat.eq_zero_of_not_pos (mt card_pos.mp hu) |>.trans
      (Nat.eq_zero_of_not_pos (mt card_pos.mp hv)).symm

end
end TreeD
