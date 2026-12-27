import Margins

/-! Fill a fiber of size q−1. Its unique missing symbol in every
other part defines an entire new row. Each such step is forced. -/

namespace PlanePack
open Finset
noncomputable section

variable {D V : Type} [Fintype D] [DecidableEq V]
  {q : ℕ} {F G H : Finset (D → V)} {x y : D → V} {i j : D} {v : V}
  {w : (D → V) → ℝ} {d : ℝ}

variable {t : ℕ}

def Repair (F : Finset (D → V)) (i : D) (v : V) (x : D → V) : Prop :=
  x i = v ∧ ∀ j, i ≠ j → side F j \ side (slice F i v) j = {x j}

theorem repair_exists (hf : Family q F) (hc : F.card+t=q^2) (hs : t^2 < q)
    (hd : (slice F i v).card+1=q) : ∃ x, Repair F i v x := by
  classical
  have h (j : D) : ∃ z, (j=i → z=v) ∧ (i≠j → side F j \ side (slice F i v) j = {z}) := by
    by_cases he : i=j
    · exact ⟨v,fun _ => rfl,fun h => (h he).elim⟩
    have h' : (side F j \ side (slice F i v) j).card=1 := by
      rw [card_sdiff_of_subset (side_mono slice_subset j),side_size hf hc hs,
        slice_image hf.one he]
      omega
    obtain ⟨z,hz⟩ := card_eq_one.mp h'
    exact ⟨z,fun h => (he h.symm).elim,fun _ => hz⟩
  choose x hx using h
  exact ⟨x,(hx i).1 rfl,fun j => (hx j).2⟩

omit [Fintype D] in
theorem repair_missing (hr : Repair F i v x) (hn : i ≠ j) :
    x j ∈ side F j ∧ x j ∉ side (slice F i v) j :=
  mem_sdiff.mp (by rw [hr.2 _ hn];simp)

theorem repair_new (hf : Family q F) (hr : Repair F i v x) : x ∉ F := by
  intro hx
  obtain ⟨j,hj⟩ := exists_other hf i
  exact (repair_missing hr hj).2 (in_side (mem_slice.mpr ⟨hx,hr.1⟩) _)

theorem repair_compatible (hf : Family q F) (hr : Repair F i v x)
    (hd : (slice F i v).card+1=q) (hy : y ∈ F) : ∃! j, x j = y j := by
  classical
  by_cases he : y i = v
  · refine ⟨i,hr.1.trans he.symm,fun j h => ?_⟩
    by_contra hne
    exact (repair_missing hr (Ne.symm hne)).2
      (by rw [h];exact in_side (mem_slice.mpr ⟨hy,he⟩) _)
  have hcount (j : D) (hj : i ≠ j) :
      deg (slice F i v) j (y j) + (if x j = y j then (1:ℝ) else 0) = 1 := by
    by_cases ht : x j = y j
    · have hz : slice (slice F i v) j (y j) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro z hz
        apply (repair_missing hr hj).2
        rw [ht,← (mem_slice.mp hz).2]
        exact in_side (mem_slice.mp hz).1 _
      simp [deg,hz,ht]
    · have hu : y j ∈ side (slice F i v) j := by
        by_contra h
        have hz := mem_sdiff.mpr (show y j ∈ side F j ∧ _ from ⟨in_side hy _,h⟩)
        rw [hr.2 j hj,mem_singleton] at hz
        exact ht hz.symm
      obtain ⟨z,hz,hzj⟩ := side_witness hu
      have hz' : slice (slice F i v) j (y j) = {z} := by
        ext u
        rw [mem_singleton,mem_slice]
        constructor
        · rintro ⟨ha,hb⟩
          exact collision hf.one (slice_subset ha) (slice_subset hz) hj
            ((mem_slice.mp ha).2.trans (mem_slice.mp hz).2.symm) (hb.trans hzj.symm)
        · rintro rfl
          exact ⟨hz,hzj⟩
      simp [deg,hz',ht]
  have heq : ∑ j, (if x j = y j then (1:ℝ) else 0) = 1 := by
    have hy' : y ∉ slice F i v := fun h => he (mem_slice.mp h).2
    have hyi : slice (slice F i v) i (y i) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro z hz
      exact he ((mem_slice.mp hz).2.symm.trans (mem_slice.mp (mem_slice.mp hz).1).2)
    have ht := count_scan hf (G := slice F i v) slice_subset hy
    rw [ite_eq_right hy',add_zero,score] at ht
    have hu := sum_congr (s₁ := univ.erase i) rfl (fun j hj =>
      hcount j (mem_erase.mp hj).1.symm)
    rw [sum_add_distrib,sum_erase_eq_sub (mem_univ i),sum_erase_eq_sub (mem_univ i),
      sum_const,nsmul_eq_mul,ht,card_erase_of_mem (mem_univ i),card_univ,
      hf.dim,Nat.add_sub_cancel,ite_eq_right (show x i ≠ y i by rw [hr.1];exact Ne.symm he)] at hu
    have hd' : ((slice F i v).card:ℝ)+1=q := by exact_mod_cast hd
    rw [deg,hyi,card_empty,Nat.cast_zero] at hu
    linarith
  have hcard : (univ.filter (fun j => x j = y j)).card = 1 := by
    rw [card_filter]
    exact_mod_cast heq
  obtain ⟨j,hj⟩ := card_eq_one.mp hcard
  have he' (k) : x k=y k ↔ k=j := by
    simpa using (show k ∈ univ.filter (fun j => x j = y j) ↔ k ∈ ({j} : Finset D) by rw [hj])
  exact ⟨j,(he' j).mpr rfl,fun k h => (he' k).mp h⟩

theorem repair_insert (hf : Family q F) (hc : F.card+t=q^2) (hs : t^2 < q)
    (hv : v ∈ side F i) (hr : Repair F i v x)
    (hd : (slice F i v).card+1=q) : Family q (insert x F) := by
  classical
  have hl : Linear (insert x F) := by
    intro y hy z hz hne
    rcases mem_insert.mp hy with hy'|hy' <;> rcases mem_insert.mp hz with hz'|hz'
    · exact (hne (hy'.trans hz'.symm)).elim
    · rw [hy']
      exact repair_compatible hf hr hd hz'
    · rw [hz']
      obtain ⟨j,hj,hu⟩ := repair_compatible hf hr hd hy'
      exact ⟨j,hj.symm,fun k hk => hu _ hk.symm⟩
    · exact hf.one y hy' z hz' hne
  refine ⟨hf.order,hf.dim,hl,fun j z => ?_⟩
  obtain ⟨k,hk⟩ := exists_other hf j
  have hx : x k ∈ side F k := by
    by_cases hh : i=k
    · subst k
      rwa [hr.1]
    · exact (repair_missing hr hh).1
  have hsub : side (insert x F) k ⊆ side F k := by
    simp [side,image_insert,show x k ∈ F.image (fun x => x k) from hx]
  have he := card_le_card (Subset.trans (side_mono (slice_subset (i := j) (v := z)) k) hsub)
  rw [slice_image hl hk,side_size hf hc hs] at he
  unfold deg
  exact_mod_cast he

theorem repair_forced (hf : Family q F) (hc : F.card+t=q^2) (hs : t^2 < q)
    (hv : v ∈ side F i) (hr : Repair F i v x) (hd : (slice F i v).card+1=q)
    (hp : Plane q G) (hg : F ⊆ G) : x ∈ G := by
  have h := regular hp (side_mono hg i hv)
  unfold deg at h
  have he : (slice G i v).card=q := by exact_mod_cast h
  obtain ⟨z,hz,hz'⟩ := exists_mem_notMem_of_card_lt_card
    (show (slice F i v).card < (slice G i v).card by omega)
  obtain ⟨hz,hzi⟩ := mem_slice.mp hz
  have hzx : z = x := by
    funext j
    by_cases hn : i=j
    · subst j
      rw [hr.1,hzi]
    have hsame : side F j = side G j :=
      eq_of_subset_of_card_le (side_mono hg j) (by rw [side_size hf hc hs,plane_side hp])
    apply mem_singleton.mp
    rw [← hr.2 j hn]
    refine mem_sdiff.mpr ⟨by rw [hsame];exact in_side hz _,fun h => ?_⟩
    obtain ⟨y,hy,hj⟩ := side_witness h
    have hzy := collision hp.1.one (hg (slice_subset hy)) hz hn
      ((mem_slice.mp hy).2.trans hzi.symm) hj
    exact hz' (hzy ▸ hy)
  exact hzx ▸ hz

theorem completion (hf : Family q F) (hc : F.card+t=q^2) (hs : t^2 < q) :
    ∃! G, Plane q G ∧ F ⊆ G := by
  induction t generalizing F with
  | zero =>
    rw [Nat.add_zero] at hc
    refine ⟨F,⟨⟨hf,hc⟩,Subset.refl _⟩,fun G h => ?_⟩
    exact (eq_of_subset_of_card_le h.2 (by rw [h.1.2,hc])).symm
  | succ t ih =>
    obtain ⟨i,v,hv,hd⟩ := thin hf hc hs (Nat.succ_pos _)
    obtain ⟨x,hr⟩ := repair_exists hf hc hs hd
    have hn := repair_new hf hr
    have hsub : F ⊆ insert x F := subset_insert x F
    obtain ⟨G,hG,huniq⟩ := ih (repair_insert hf hc hs hv hr hd)
      (by rw [card_insert_of_notMem hn];omega) (by nlinarith)
    refine ⟨G,⟨hG.1,hsub.trans hG.2⟩,fun H hH => huniq H ⟨hH.1,?_⟩⟩
    exact insert_subset (repair_forced hf hc hs hv hr hd hH.1 hH.2) hH.2

end
end PlanePack
