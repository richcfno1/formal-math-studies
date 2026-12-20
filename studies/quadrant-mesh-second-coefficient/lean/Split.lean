import Basis

namespace Quadrant
noncomputable section
open Finset
variable {u v w : Word} {n i j : ℕ}

theorem lift_inj (j : ℕ) : Function.Injective (lift j) :=
  List.map_injective_iff.mpr (fun _ _ h => Nat.add_right_cancel h)

theorem lift_avoid (j : ℕ) : Avoid (lift j u) ↔ Avoid u := by
  constructor
  · rintro h a x b rfl y hy z hz yz
    exact Nat.le_of_add_le_add_right (h (lift j a) (x+j) (lift j b) (by simp [lift])
      (y+j) (List.mem_map_of_mem hy) (z+j) (List.mem_map_of_mem hz) (by omega))
  intro h a x b e y hy z hz yz
  obtain ⟨p,q,eq,rfl,t⟩ := List.map_eq_append_iff.mp e
  obtain ⟨v,w,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp t
  obtain ⟨y',hy',rfl⟩ := List.mem_map.mp hy
  obtain ⟨z',hz',rfl⟩ := List.mem_map.mp hz
  exact Nat.add_le_add_right (h _ _ _ eq y' hy' z' hz' (by omega)) _

theorem joined (e : i+j=n) (hu : Valid i u) (hv : Valid j v) : Valid (n+1) (join n j u v) := by
  obtain ⟨lu,du,bu,au⟩ := info.mp hu
  obtain ⟨lv,dv,bv,av⟩ := info.mp hv
  have lo (x : ℕ) (hx : x ∈ lift j u) : j ≤ x ∧ x < n := by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have := bu y hy
    omega
  have hi (x : ℕ) (hx : x ∈ v) : x < n := by have := bv x hx; omega
  have sep (y : ℕ) (hy : y ∈ lift j u) (z : ℕ) (hz : z ∈ v) : z<y :=
    lt_of_lt_of_le (bv z hz) (lo y hy).1
  refine info.mpr ⟨?_,?_,?_,avoid_join ((lift_avoid j).mpr au) av hi
    (fun x h => (lo x h).2) sep⟩
  · simp [join,lift,lu,lv]; omega
  · refine List.nodup_append.mpr ⟨du.map (fun _ _ h => Nat.add_right_cancel h),
      List.nodup_cons.mpr ⟨fun h => (hi n h).false,dv⟩,?_⟩
    intro y hy z hz
    rcases List.mem_cons.mp hz with rfl|h
    · exact (lo y hy).2.ne
    exact (sep y hy z h).ne'
  intro x hx
  rcases List.mem_append.mp hx with h|h
  · exact Nat.lt_succ_of_lt (lo x h).2
  rcases List.mem_cons.mp h with rfl|a
  · omega
  exact Nat.lt_succ_of_lt (hi _ a)

theorem decompose (h : Valid (n+1) w) :
    ∃ i j u v, i+j=n ∧ Valid i u ∧ Valid j v ∧ w = join n j u v := by
  obtain ⟨a,b,rfl,_⟩ := List.eq_append_cons_of_mem
    (h.1.mem_iff.mpr (List.mem_range.mpr (Nat.lt_succ_self n)))
  obtain ⟨l,d,p,au⟩ := info.mp h
  obtain ⟨da,db,dd⟩ := List.nodup_append.mp d
  obtain ⟨nb,dv⟩ := List.nodup_cons.mp db
  obtain ⟨av,bv⟩ := avoid_blocks au
  have sep (y : ℕ) (hy : y ∈ a) (z : ℕ) (hz : z ∈ b) : z<y := by
    have q := dd y hy z (by simp [hz])
    have ne : z ≠ n := by rintro rfl; contradiction
    have := p z (by simp [hz])
    have := au a n b rfl y hy z hz
    omega
  have lo (x : ℕ) (hx : x ∈ a) : b.length ≤ x := by
    have t : b.toFinset ⊆ range x := fun _ e =>
      mem_range.mpr (sep x hx _ (List.mem_toFinset.mp e))
    simpa [List.toFinset_card_of_nodup dv] using card_le_card t
  have hi (x : ℕ) (hx : x ∈ b) : x < b.length := by
    have u := p x (by simp [hx])
    have ne : x ≠ n := by rintro rfl; contradiction
    have t : range (x+1) ⊆ b.toFinset := by
      intro z e
      have := mem_range.mp e
      have q := h.1.mem_iff.mpr (List.mem_range.mpr (show z<n+1 by omega))
      rcases List.mem_append.mp q with q|q
      · have := sep z q x hx
        omega
      rcases List.mem_cons.mp q with rfl|g
      · omega
      exact List.mem_toFinset.mpr g
    simpa [List.toFinset_card_of_nodup dv] using card_le_card t
  let c := a.map (· - b.length)
  have eb : lift b.length c = a := by
    unfold lift c
    rw [List.map_map]
    exact (List.map_congr_left (g:=id) (fun x hx => Nat.sub_add_cancel (lo _ hx))).trans
      (List.map_id _)
  simp only [List.length_append,List.length_cons] at l
  refine ⟨a.length,b.length,c,b,by omega,info.mpr ⟨by simp [c],?_,?_,?_⟩,
    info.mpr ⟨rfl,dv,hi,bv⟩,by rw [join,eb]⟩
  · exact List.Nodup.of_map (· + b.length) (show (lift b.length c).Nodup by rw [eb]; exact da)
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have := dd y hy n (by simp)
    have := p y (by simp [hy])
    have := lo y hy
    omega
  exact (lift_avoid b.length).mp (by rw [eb]; exact av)

end
end Quadrant
