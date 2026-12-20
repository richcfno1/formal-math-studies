import Circle
import Sound

namespace Backward
open Finset
noncomputable section
open scoped Classical

variable {m i j n : ℕ} {U : Finset ℕ} {w v : List Bool} {x y z e : Bool}

theorem decompose (h : 4 ≤ w.length) :
    ∃ (x y z e : Bool) (v : List Bool), w=[x,y,z] ++ v ++ [e] := by
  cases w with
  | nil => simp at h
  | cons x w => cases w with
    | nil => simp at h
    | cons y w => cases w with
      | nil => simp at h
      | cons z w =>
        induction w using List.reverseRecOn with
        | nil => simp at h
        | append_singleton v e _ => exact ⟨x,y,z,e,v,rfl⟩

def Forward (m i : ℕ) := (i+3)%(m+1)
def Back (m i : ℕ) := (i+m)%(m+1)

def MapsTo (n : ℕ) (U : Finset ℕ) (j : ℕ) (bit : Bool) (v : List Bool) : Prop :=
  (j ∈ U ↔ bit = true) ∧
    (j ∈ U → View n j (U.erase j) v ∧ output v < 3)

theorem transfer
    (h : View (m+1) i U ([x,y,z] ++ v ++ [e]))
    (ha : output ([x,y,z] ++ v ++ [e]) < 3) :
    MapsTo (m+1) U (Forward m i) z (v ++ [e,false,x,y]) ∧
    MapsTo (m+1) U (Back m i) e ([false,x,y,z] ++ v) := by
  have hv := h.length
  simp only [List.length_append,List.length_cons,List.length_nil] at hv
  obtain ⟨hf,hb,_⟩ := local_rule _ _ _ _ _ ha
  have f : Forward m i ∈ U ↔ z = true := by
    have u := h.reads 2 (by simp)
    simpa [Forward] using u
  have b : Back m i ∈ U ↔ e = true := by
    have u := h.reads ([x,y,z] ++ v).length (by simp)
    rw [List.getElem?_append_right (by omega), Nat.sub_self,
      show ([x,y,z] ++ v).length+1=m by simp;omega] at u
    simpa [Back] using u
  refine ⟨⟨f,fun hu => ⟨?_,hf (f.mp hu)⟩⟩,⟨b,fun hu => ⟨?_,hb (b.mp hu)⟩⟩⟩
  · apply h.after (d:=3)
    rw [f.mp hu]
    exact ⟨[x,y],v ++ [e],rfl,rfl,by simp⟩
  · apply h.after (d:=m)
    rw [b.mp hu]
    exact ⟨[x,y,z] ++ v,[],by simp;omega,rfl,rfl⟩

theorem correct (hm : 4 ≤ m) (h : View (m+1) i U w) (ha : output w < 3) :
    grundy (m+1) 3 m i U = output w := by
  induction U using strongInductionOn generalizing i w with
  | _ U ih =>
    obtain ⟨x,y,z,e,v,rfl⟩ := decompose (w:=w) (by have := h.length;omega)
    obtain ⟨f,b⟩ := transfer h ha
    have read (j : ℕ) (z : Bool) (v : List Bool) (d : MapsTo (m+1) U j z v) :
        value (m+1) 3 m U j = (if z then output v else 3) := by
      unfold value
      split
      · rename_i hj
        rw [ite_eq_left (d.1.mp hj)]
        exact ih _ (erase_ssubset hj) (d.2 hj).1 (d.2 hj).2
      · rename_i hj
        exact (ite_eq_right (mt d.1.mpr hj)).symm
    rw [rec_rule,(local_rule _ _ _ _ _ ha).2.2]
    exact congrArg₂ mex (read _ _ _ f) (read _ _ _ b)

inductive Reachable (m : ℕ) : ℕ → Finset ℕ → Prop
  | initial : Reachable m 0 ((range (m+1)).erase 0)
  | move {i j : ℕ} {U : Finset ℕ} : Reachable m i U → Legal (m+1) 3 m i U j → Reachable m j (U.erase j)

theorem advance (hm : 4 ≤ m) (h : View (m+1) i U w) (ha : output w < 3)
    (l : Legal (m+1) 3 m i U j) :
    ∃ v, View (m+1) j (U.erase j) v ∧ output v < 3 := by
  obtain ⟨x,y,z,e,v,rfl⟩ := decompose (w:=w) (by have := h.length;omega)
  obtain ⟨f,b⟩ := transfer h ha
  rcases l with ⟨hj,rfl|rfl⟩
  · exact ⟨_,f.2 hj⟩
  · exact ⟨_,b.2 hj⟩

end
end Backward
