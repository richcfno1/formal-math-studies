import Journal

namespace Tagiuri
noncomputable section
open Finset
variable {q r i j : ℕ} {p t : List (ℤ × ℤ)} {x : ℤ}

def edge (i j : ℕ) : Pair := (-(i:ℤ),j)
def layer (i : ℕ) := (List.range' 1 i).map (edge i)
def board : ℕ → List Pair
| 0 => []
| i+1 => board i ++ layer (i+1)

def cut (q : ℕ) (e : Pair) : Copy :=
  ([e], ((indices q).erase e.1).erase e.2)

def fan (q : ℕ) := (board q).map (cut q)

def Good (q : ℕ) (e : Pair) : Prop :=
  -(q:ℤ) ≤ e.1 ∧ e.1<0 ∧ 0 < e.2 ∧ e.2 ≤ q ∧ offset e ≤ 0

theorem good_board (q : ℕ) : ∀ e ∈ board q, Good q e := by
  induction q with
  | zero => simp [board]
  | succ q ih =>
    intro e h
    rw [board,List.mem_append] at h
    rcases h with h|h
    · have a := ih e h
      unfold Good at *
      omega
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
      rw [List.mem_range'_1] at hj
      simp only [Good,edge,offset]
      omega

theorem board_nodup (q : ℕ) : (board q).Nodup := by
  induction q with
  | zero => exact List.nodup_nil
  | succ q ih =>
    rw [board,List.nodup_append]
    have f : Function.Injective (edge (q+1)) := by
      intro a b h
      simpa [edge] using h
    refine ⟨ih,(List.nodup_range' 1).map f,?_⟩
    intro a ha b hb e
    subst b
    have z := (good_board q a ha).1
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
    simp [edge] at z

theorem cut_ok {e : Pair} (h : Good q e) : admissible q (cut q e) := by
  have a : e.1 ∈ indices q := (index_value _ _).mpr (by unfold Good at h; omega)
  have b : e.2 ∈ (indices q).erase e.1 := by
    rw [List.mem_erase_of_ne (by unfold Good at h; omega),index_value]
    unfold Good at h
    omega
  exact ⟨le_rfl,((List.perm_cons_erase a).trans
    ((List.perm_cons_erase b).cons _)).symm⟩

theorem board_size (q : ℕ) : (board q).length = tri q := by
  induction q with
  | zero => rfl
  | succ q h =>
    rw [board,List.length_append,h,layer,List.length_map,List.length_range']
    nlinarith [twice q,twice (q+1)]

theorem frequency (q i : ℕ) (hi : 1 ≤ i) :
    ((board q).map Prod.snd).count (i:ℤ) = q+1-i := by
  induction q with
  | zero => simp [board]; omega
  | succ q h =>
    have e : (layer (q+1)).map Prod.snd =
        (List.range' 1 (q+1)).map (fun j : ℕ => (j:ℤ)) := by rw [layer,List.map_map]; rfl
    rw [board,List.map_append,List.count_append,h,e,
      List.count_map_of_injective _ _ Nat.cast_injective]
    by_cases a : i < 1+(q+1)
    · rw [List.count_eq_one_of_mem (List.nodup_range' 1) (List.mem_range'_1.mpr ⟨hi,a⟩)]
      omega
    · rw [List.count_eq_zero_of_not_mem (by rw [List.mem_range'_1];omega)]
      omega

end
end Tagiuri
