import Initial

namespace FRel

open SimpleGraph
open scoped Classical
noncomputable section

namespace Five

abbrev vertex := Fin 5

def holes {V : Type} (x b c : V) := insert s(b,c) (spokes x {b,c})

theorem holesClass {V : Type} [Fintype V] {x b c z : V}
    (xb : x ≠ b) (xc : x ≠ c) (bc : b ≠ c) (zx : z ≠ x) (zb : z ≠ b) (zc : z ≠ c) :
    Class (keep (holes x b c)) (size (Fintype.card V) 3) := by
  have h : x ∉ ({b,c} : Finset V) := by simp [xb,xc]
  have g : z ∉ ({b,c} : Finset V) := by simp [zb,zc]
  apply inClass (addProper (spokeProper h) bc) (addSpare (spokeSpare zx g) zb zc)
  rw [Finset.card_insert_of_notMem (offSpokes xb xc),spokeCount]
  simp [bc]

def initial : SimpleGraph vertex := keep (holes 2 3 4)
def rival : SimpleGraph vertex := keep (spokes 1 {2,3,4})

theorem countsInitial : Class initial 7 :=
  holesClass (x:=(2:vertex)) (b:=3) (c:=4) (z:=0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem countsRival : Class rival 7 := by
  have c : (spokes (1:vertex) {2,3,4}).card = 3 := by rw [spokeCount]; decide
  exact inClass (spokeProper (by decide))
    (spokeSpare (z:=(0:vertex)) (by decide) (by decide)) c

theorem initialEdge (u v : vertex) (p : u < v) : initial.Adj u v ↔ u.val < 2 := by
  simp [initial,keep,spokes,holes,p.ne]
  fin_cases u <;> fin_cases v <;> first | decide | contradiction

theorem ordered : First initial := by
  intro a b x y ab xy t h
  rw [initialEdge x y xy] at h
  rw [initialEdge a b ab]
  omega

theorem three : Triple initial := by
  refine ⟨2,3,4,?_,?_,?_⟩ <;> rw [compl_adj,initialEdge _ _ (by decide)] <;> decide

theorem middle : Center rival 1 := spokeCenter _ _ (by decide)

theorem reversed {e : ℝ} (h : Small 5 e) :
    prob initial e (1/2) < prob rival e (1/2) ∧
    prob rival ((1-e)/2) e < prob initial ((1-e)/2) e := by
  have g := countsInitial.2.trans countsRival.2.symm
  exact ⟨winsAtFirst g middle (clash three) h,
    winsAtSecond g.symm (fun q => clash q _ middle) three h⟩

theorem counter :
    First initial ∧ Class initial 7 ∧ Class rival 7 ∧
    Interior (eps 5) (1/2) ∧ Interior ((1-eps 5)/2) (eps 5) ∧
    prob initial (eps 5) (1/2) < prob rival (eps 5) (1/2) ∧
    prob rival ((1-eps 5)/2) (eps 5) < prob initial ((1-eps 5)/2) (eps 5) :=
  ⟨ordered,countsInitial,countsRival,(smallEps 5).first,(smallEps 5).second,
    reversed (smallEps 5)⟩

end Five

end
end FRel
