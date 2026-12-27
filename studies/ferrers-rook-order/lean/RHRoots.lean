import RHChart

/-!
# Feasible integer multisets

A negative entry requires the interval up to zero, a positive entry
the interval down to one. Sorting in descending order gives a board.
-/

namespace Rook
open Finset
noncomputable section
variable {n : ℕ} {b : Board n} {x y z : ℤ} {M : Multiset ℤ}

def Valid (M : Multiset ℤ) :=
  ∀ x ∈ M, ∀ y : ℤ, (x ≤ y ∧ y ≤ 0) ∨ (1 ≤ y ∧ y ≤ x) → y ∈ M

theorem between (h : Valid M) (hx : x ∈ M) (hy : y ∈ M) (hl : x ≤ z) (hu : z ≤ y) :
    z ∈ M := by
  by_cases hs : z ≤ 0
  · exact h x hx z (Or.inl ⟨hl,hs⟩)
  exact h y hy z (Or.inr ⟨by omega,hu⟩)

theorem valid_insert (h : Valid M) (hx : x ∈ M) : Valid (x ::ₘ M) := by
  intro a ha y hy
  have ha' : a ∈ M := by
    rcases Multiset.mem_cons.mp ha with rfl | ha
    · exact hx
    exact ha
  exact Multiset.mem_cons_of_mem (h a ha' y hy)

theorem root_iff : x ∈ roots b ↔ ∃ i, root b i = x := by
  simp [roots]

theorem valid_roots (hb : Ferrers b) : Valid (roots b) := by
  intro x hx t ht
  obtain ⟨i,rfl⟩ := root_iff.mp hx
  apply root_iff.mpr
  rcases ht with h | h
  · let s := univ.filter fun j => root b j ≤ t
    obtain ⟨j,hj,hm⟩ := exists_min_image s id ⟨i,mem_filter.mpr ⟨mem_univ _,h.1⟩⟩
    have hl := (mem_filter.mp hj).2
    refine ⟨j,?_⟩
    by_contra he
    unfold root at hl he
    have hi : 0 < j.val := by omega
    let p : Fin n := ⟨j.val-1,by omega⟩
    have h1 : p < j := by simp only [p,Fin.lt_def]; omega
    have h2 := hb.1 h1.le
    have h3 : root b p ≤ t := by
      unfold root
      have he : p.val = j.val-1 := rfl
      omega
    exact h1.not_ge (hm p (mem_filter.mpr ⟨mem_univ _,h3⟩))
  · let s := univ.filter fun j => t ≤ root b j
    obtain ⟨j,hj,hm⟩ := exists_max_image s id ⟨i,mem_filter.mpr ⟨mem_univ _,h.2⟩⟩
    have hl := (mem_filter.mp hj).2
    refine ⟨j,?_⟩
    by_contra he
    unfold root at hl he
    have := hb.2 j
    let p : Fin n := ⟨j.val+1,by omega⟩
    have h1 : j < p := by simp [p,Fin.lt_def]
    have h2 := hb.1 h1.le
    have h3 : t ≤ root b p := by
      unfold root
      have he : p.val = j.val+1 := rfl
      omega
    exact h1.not_ge (hm p (mem_filter.mpr ⟨mem_univ _,h3⟩))

theorem realization (h : Valid M) (hc : M.card = n) :
    ∃ b : Board n, Ferrers b ∧ roots b = M := by
  let L := M.sort (· ≥ ·)
  have hd : L.length = n := (Multiset.length_sort _).trans hc
  have he : (L : Multiset ℤ) = M := Multiset.sort_eq _ _
  have hp : L.Pairwise (· ≥ ·) := Multiset.pairwise_sort _ _
  clear_value L
  clear hc
  subst n
  let r := L.get
  have hmem (z : ℤ) : z ∈ M ↔ ∃ i, r i = z := by rw [← he, Multiset.mem_coe, List.mem_iff_get]
  have hr (i : Fin L.length) : r i ∈ M := (hmem _).mpr ⟨i,rfl⟩
  have hr' {i j : Fin L.length} (h : i < j) : r j ≤ r i := hp.rel_get_of_lt h
  let f (i : Fin L.length) : ℤ := r i + i.val
  have hmono : Monotone f := by
    intro i j hij
    suffices aux : ∀ m ≥ i.val, ∀ hm : m < L.length, f i ≤ f ⟨m,hm⟩ from
      aux j.val hij j.isLt
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => intro h; exact le_rfl
    | succ m _ ih =>
      intro hnext
      let a : Fin L.length := ⟨m,by omega⟩
      let b : Fin L.length := ⟨m+1,hnext⟩
      apply le_trans (ih a.isLt)
      change f a ≤ f b
      by_contra! hn
      unfold f at hn
      have haa : a.val = m := rfl
      have hbb : b.val = m+1 := rfl
      obtain ⟨p,ep⟩ := (hmem _).mp
        (between h (hr b) (hr a) (z := r b + 1) (by omega) (by omega))
      rcases (show p ≤ a ∨ b ≤ p by omega) with hlt | hgt
      · rcases eq_or_lt_of_le hlt with rfl | hl
        · omega
        have := hr' hl
        omega
      · rcases eq_or_lt_of_le hgt with hq | hl
        · rw [← hq] at ep
          omega
        have := hr' hl
        omega
  have hbound (i : Fin L.length) : 0 ≤ f i ∧ f i ≤ L.length := by
    constructor
    · by_contra! hn
      have hneg : r i < 0 := by unfold f at hn; omega
      obtain ⟨j,hj⟩ := (hmem 0).mp (h _ (hr i) 0 (by omega))
      have hle : j ≤ i := le_of_not_gt (fun l => by have := hr' l; omega)
      have := hmono hle
      unfold f at *
      omega
    · by_contra! hn
      have hpos : 1 < r i := by unfold f at hn; omega
      obtain ⟨j,hj⟩ := (hmem 1).mp (h _ (hr i) 1 (by omega))
      have hle : i ≤ j := le_of_not_gt (fun l => by have := hr' l; omega)
      have := hmono hle
      unfold f at *
      omega
  let b (i : Fin L.length) := (f i).toNat
  refine ⟨b,⟨fun _ _ hij => Int.toNat_le_toNat (hmono hij),fun i => ?_⟩,?_⟩
  · unfold b
    have := hbound i
    omega
  have hb : root b = r := by
    funext i
    have := (hbound i).1
    rw [root, show b i = (f i).toNat from rfl,Int.toNat_of_nonneg this]
    unfold f
    omega
  rw [roots,hb,Fin.univ_val_map,show r = L.get from rfl,List.ofFn_get,he]

end
end Rook
