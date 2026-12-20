import Five.Long
import Limit.Uniform.Build
import Limit.Uniform.C6

namespace Five
open LimitWords

theorem source_exists : ∃ u : Stream 6, Safe u :=
  compact (Uniform.Config.result Uniform.checked6 (by decide))

namespace Image
variable {c : Code} (v : Image c)

theorem critical_overlap (i p r : Nat) (hp : 0 < p) (big : p ≤ 4*r)
    (rep : ∀ j, j < r → v.output (i+j) = v.output (i+p+j)) :
    4*r = p ∧ (p = 4 ∨ p = 40) ∧ seg v.output i (p+r) ∈ c.table := by
  have short : p < 8*c.H := Nat.lt_of_not_ge (fun h => v.long i p r h big rep)
  obtain ⟨n,t,ht,rfl⟩ := v.inside i
  have room := v.fits n t ht
  have h := v.tests n
  have small : last p ≤ p/4 := by unfold last; split <;> omega
  have equal (j : Nat) (hj : j < r) (size : j ≤ p/4) :
      (v.window n).read (t+j) = (v.window n).read (t+p+j) := by
    rw [← v.readWindow n _ (by omega), ← v.readWindow n _ (by omega)]
    simpa only [Nat.add_assoc] using rep j hj
  have fit : t+p+last p < (v.window n).len := by omega
  have bound : r ≤ last p := by
    apply Nat.le_of_not_lt
    intro lt
    exact no_short h.1 (v.checked.safe _ _ (v.adj n)) ht hp short fit
      (fun j hj => equal j (by omega) (by omega))
  have special : p = 4 ∨ p = 40 := by
    apply Classical.byContradiction
    intro e
    rw [last, ite_eq_right e] at bound
    omega
  have test : tableTest (v.tile n) (v.tile (n+1)) c.table p = true := by
    rcases special with rfl|rfl
    · exact h.2.1
    · exact h.2.2
  have large : 4 ≤ p := by omega
  obtain ⟨w,m,len,ok⟩ := listed h.1 test ht
    (show t+p+(p/4-1) < (v.window n).len by omega)
    (fun j hj => equal j (by omega) (by omega))
  have same := seg_eq ok (v.readWindow n)
  rw [show w.length = p+r by omega] at same
  exact ⟨by omega, special, same.symm ▸ m⟩

theorem bound (i l p : Nat) (per : Period (seg v.output i l) p)
    (h : 5*p ≤ 4*l) : 4*l = 5*p ∧ (p = 4 ∨ p = 40) ∧ seg v.output i l ∈ c.table := by
  obtain ⟨hp,rep⟩ := (seg_period ..).mp per
  obtain ⟨r,e,m⟩ := v.critical_overlap i p (l-p) hp (by omega)
    (fun j hj => rep j (by omega))
  rw [show p+(l-p) = l by omega] at m
  exact ⟨by omega,e,m⟩

theorem avoids : Dejean v.output := by
  intro i l p _ per
  change 4*l ≤ 5*p
  by_cases h : 5*p ≤ 4*l
  · exact Nat.le_of_eq (v.bound i l p per.1 h).1
  omega

theorem ubiquitous (n : Nat) {w : Word 5} (m : w ∈ c.table) :
    ∃ j, v.start n ≤ j ∧ j+w.length < v.start (n+1) ∧ seg v.output j w.length = w := by
  obtain ⟨t,h⟩ := occurrence (v.checked.occurs (v.input n)) m
  have fit : t+w.length < (v.tile n).len := (hits_spec h).1
  exact ⟨v.start n+t, by omega, by rw [start]; omega, seg_eq h (v.read n)⟩

theorem exact_set (w : Word 5) : w ∈ c.table ↔ Critical v.output w := by
  constructor
  · intro m
    obtain ⟨i,_,_,hi⟩ := v.ubiquitous 0 m
    obtain ⟨pos,eq,words⟩ := v.checked.proper _ m
    refine ⟨⟨i,hi⟩,w.length*4/5,⟨⟨by omega,words⟩,?_⟩,eq⟩
    intro q per
    obtain ⟨p,hp⟩ := least_exists w pos
    have l := hp.2 q per
    have h := v.avoids i w.length p pos (by rwa [hi])
    change 4*w.length ≤ 5*p at h
    omega
  · rintro ⟨⟨i,hi⟩,p,per,eq⟩
    have mem := (v.bound i w.length p (by rw [hi]; exact per.1) (by omega)).2.2
    rwa [hi] at mem

theorem counts : Counts v.output c.table.length :=
  ⟨c.table,v.checked.nodup,rfl,v.exact_set⟩

theorem shortest (s : ∀ w ∈ c.table, w.length = 5) : OnlyShortest v.output := by
  intro i l p _ per e
  change 4*l = 5*p at e
  have h := s _ (v.bound i l p per.1 (by omega)).2.2
  rw [seg_len] at h
  change p = 4
  omega

end Image
end Five
