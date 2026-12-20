import Triangle

namespace Tagiuri
noncomputable section
open Finset
variable {q r i j : ℕ} {p t : List (ℤ × ℤ)} {x : ℤ}

theorem incidence {e : Pair} (h : Good q e) (hi : 1 ≤ i) (hiq : i ≤ q) :
    (symbols (cut q e)).count (i:ℤ) + 2 * (if e.2=(i:ℤ) then 1 else 0) = 2 := by
  obtain ⟨_,perm⟩ := cut_ok h
  have a := perm.count_eq (i:ℤ)
  have b : (i:ℤ) ∈ indices q := (index_value _ _).mpr (by omega)
  rw [List.count_eq_one_of_mem (distinct_indices q) b] at a
  have f : e.1 ≠ (i:ℤ) := by unfold Good at h; omega
  have g : offset e ≠ (i:ℤ) := by unfold Good at h; omega
  have z : (0:ℤ) ≠ i := by omega
  simp only [endpoints,cut,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    List.count_cons,beq_iff_eq,ite_eq_right f] at a
  simp only [symbols,cut,expand,List.map_cons,List.map_nil,List.append_nil,
    List.flatMap_cons,List.flatMap_nil,left,right,List.cons_append,List.nil_append,
    List.count_append,List.count_cons,beq_iff_eq,ite_eq_right z,ite_eq_right g]
  omega

def hits (q i : ℕ) := ((fan q).flatMap symbols).count (i:ℤ)

theorem fan_weight (hi : 1 ≤ i) (hiq : i ≤ q) :
    hits q i + 2*(q+1-i) = 2*tri q := by
  have aux (p : List Pair) (h : ∀ e ∈ p, Good q e) :
      ((p.map (cut q)).flatMap symbols).count (i:ℤ) +
      2 * (p.map Prod.snd).count (i:ℤ) = 2*p.length := by
    induction p with
    | nil => simp
    | cons a p ih =>
      have b := incidence (h a List.mem_cons_self) hi hiq
      have c := ih (fun e he => h e (List.mem_cons_of_mem a he))
      simp only [List.map_cons,List.flatMap_cons,List.count_append,List.count_cons,
        beq_iff_eq,List.length_cons]
      omega
  have e := aux (board q) (good_board q)
  rw [frequency q i hi,board_size] at e
  exact e

theorem fan_rich (hq : 2 ≤ q) : q ≤ (allWeights (fan q)).card := by
  have sub : (range q).image (fun i => hits q (i+1)) ⊆ allWeights (fan q) := by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    rw [mem_range] at hi
    have a := fan_weight (q:=q) (i:=i+1) (by omega) hi
    have b : q < tri q := by nlinarith [twice q]
    have pos : 0 < hits q (i+1) := by omega
    exact mem_image.mpr ⟨((i+1:ℕ):ℤ),List.mem_toFinset.mpr (List.count_pos_iff.mp pos),rfl⟩
  have f : Set.InjOn (fun i => hits q (i+1)) (↑(range q) : Set ℕ) := by
    intro i hi j hj e
    have u : i<q := mem_range.mp hi
    have v : j<q := mem_range.mp hj
    have a := fan_weight (q:=q) (i:=i+1) (by omega) u
    have b := fan_weight (q:=q) (i:=j+1) (by omega) v
    change hits q (i+1) = hits q (j+1) at e
    omega
  have a := card_le_card sub
  rwa [card_image_iff.mpr f,card_range] at a

theorem single (b : ℕ) :
    ∃ q, b < q ∧ allowed q (fan q) ∧ ((fan q).map Prod.fst).Nodup ∧
    (∀ c ∈ fan q, c.1.length=1) ∧ q ≤ (allWeights (fan q)).card := by
  let q := 4*b+2
  refine ⟨q,by unfold q; omega,⟨⟨4*b^2+5*b+1,?_⟩,?_⟩,?_,?_,fan_rich (by unfold q; omega)⟩
  · rw [fan,List.length_map,board_size]
    unfold q
    nlinarith [twice (4*b+2)]
  · intro c h
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
    exact cut_ok (good_board q e he)
  · rw [fan,List.map_map]
    exact (board_nodup q).map (by intro a c h; simpa [cut] using h)
  · intro c h
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
    rfl

end
end Tagiuri
