import Omit

namespace FRel

open SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V}
variable {t m : ℕ} {e : ℝ}

def size (n t : ℕ) := n.choose 2 - t

theorem centers (l : 3 ≤ t) (u : t+2 ≤ Fintype.card V) :
    (∃ (A : SimpleGraph V) (x : V), Class A (size (Fintype.card V) t) ∧ Center A x) ∧
    (∃ B : SimpleGraph V, Class B (size (Fintype.card V) t) ∧ Triple B) := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨z,x,a⟩ := exists_pair_ne V
  let U := ((Finset.univ : Finset V).erase x).erase z
  have e : U.card = Fintype.card V - 1 - 1 := by
    unfold U
    rw [Finset.card_erase_of_mem (by simp [a]),Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ]
  obtain ⟨S,h,c⟩ := Finset.exists_subset_card_eq (show t ≤ U.card by omega)
  have f : x ∉ S := fun p => (by simpa [U] using h p)
  have g : z ∉ S := fun p => (by simpa [U] using h p)
  refine ⟨⟨keep (spokes x S),x,inClass (spokeProper f) (spokeSpare a g)
      ((spokeCount x S).trans c),spokeCenter x S f⟩,?_⟩
  obtain ⟨w,d⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  let Y := S.erase w
  have r : Y.card=t-1 := (Finset.card_erase_of_mem d).trans (by rw [c])
  have fx : x ∉ Y := fun p => f (Finset.mem_of_mem_erase p)
  have gz : z ∉ Y := fun p => g (Finset.mem_of_mem_erase p)
  obtain ⟨b,hb,y,hy,q⟩ := Finset.one_lt_card.mp (show 1 < Y.card by omega)
  have xb : x ≠ b := by rintro rfl; contradiction
  have xy : x ≠ y := by rintro rfl; contradiction
  have zb : z ≠ b := by rintro rfl; contradiction
  have zy : z ≠ y := by rintro rfl; contradiction
  have k := addProper (spokeProper fx) q
  have j := addSpare (spokeSpare a gz) zb zy
  refine ⟨keep (insert s(b,y) (spokes x Y)),inClass k j ?_,triangle fx hb hy q⟩
  rw [Finset.card_insert_of_notMem (offSpokes xb xy),spokeCount,r]
  omega

theorem twoPoints (l : 3 ≤ t) (u : t+2 ≤ Fintype.card V) (p : Small (Fintype.card V) e)
    (g : Class G (size (Fintype.card V) t)) :
    ¬ (Test G (size (Fintype.card V) t) e (1/2) ∧
       Test G (size (Fintype.card V) t) ((1-e)/2) e) := by
  obtain ⟨⟨_,_,a,c⟩,_,b,d⟩ := centers l u
  exact disjointTests a b c d g p

theorem noBest (l : 3 ≤ t) (u : t+2 ≤ Fintype.card V) (G : SimpleGraph V) :
    ¬ Best G (size (Fintype.card V) t) := by
  intro h
  have p := smallEps (Fintype.card V)
  exact twoPoints l u p h.1
    ⟨fun H z => h.2 H z _ _ p.first.valid,fun H z => h.2 H z _ _ p.second.valid⟩

theorem admissible {n : ℕ} (l : 3 ≤ t) (u : t+2 ≤ n) :
    0 < size n t ∧ n-1 ≤ size n t ∧ size n t ≤ n.choose 2 := by
  have p := Nat.choose_two_right n
  unfold size
  have d : (n-1)+t ≤ n.choose 2 := by
    rw [p,Nat.le_div_iff_mul_le (by decide)]
    have a : 4*(n-1) ≤ n*(n-1) :=
      Nat.mul_le_mul_right (n-1) (by omega)
    omega
  omega

theorem refute : ¬ Conjecture := by
  intro h
  obtain ⟨G,_,b,_⟩ := h 5 7 (by decide) (by decide) (by decide) (by decide)
  have t := noBest (V:=Fin 5) (t:=3) le_rfl (by simp) G
  exact t b

end
end FRel
