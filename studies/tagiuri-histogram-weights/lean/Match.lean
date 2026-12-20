import Bound

namespace Tagiuri
noncomputable section
open Finset
variable {q r i j : ℕ} {p t : List (ℤ × ℤ)} {x : ℤ}

def seg (b n : ℕ) : List ℤ := (List.range' (b+1) n).map (fun k : ℕ => (k : ℤ))
def neg (b n : ℕ) : List ℤ := (seg b n).map (fun k => -k)
def indices (q : ℕ) := neg 0 q ++ seg 0 q

def Full (p : List Pair) (q : ℕ) := (endpoints p).Perm (indices q)

def Cross (p : List Pair) (b q : ℕ) :=
  (p.map Prod.fst).Perm (seg b q) ∧ (p.map Prod.snd).Perm (neg b q)

theorem full_of_cross (h : Cross p 0 q) : Full p q :=
  (h.1.append h.2).trans List.perm_append_comm

theorem length_full (h : Full p q) : p.length=q := by
  have a := h.length_eq
  simp [endpoints,indices,neg,seg] at a
  omega

theorem index_value (q : ℕ) (x : ℤ) :
    x ∈ indices q ↔ -(q:ℤ) ≤ x ∧ x ≤ q ∧ x ≠ 0 := by
  simp only [indices,neg,seg,List.mem_append,List.mem_map,List.mem_range'_1]
  constructor
  · rintro (⟨_,⟨i,⟨a,b⟩,rfl⟩,rfl⟩|⟨i,⟨a,b⟩,rfl⟩) <;> omega
  · intro h
    by_cases a : x<0
    · exact .inl ⟨-x,⟨(-x).toNat,by omega,by omega⟩,by omega⟩
    · exact .inr ⟨x.toNat,by omega,by omega⟩

theorem distinct_indices (q : ℕ) : (indices q).Nodup := by
  have s : (seg 0 q).Nodup :=
    (List.nodup_range' (step:=1) (by decide)).map Nat.cast_injective
  rw [indices,List.nodup_append]
  refine ⟨s.map neg_injective,s,?_⟩
  intro x hx y hy e
  simp only [seg,neg,List.mem_map,List.mem_range'_1] at hx hy
  obtain ⟨_,⟨i,⟨a,b⟩,rfl⟩,rfl⟩ := hx
  obtain ⟨j,⟨c,d⟩,rfl⟩ := hy
  omega

theorem identity (h : Full p q) (n : ℤ) :
    ((expand p).map (evalTerm n)).sum = ((indices q).map (factor n)).prod := by
  rw [expands]
  exact (h.map _).prod_eq

theorem seg_add (b i j : ℕ) : seg b (i+j) = seg b i ++ seg (b+i) j := by
  unfold seg
  rw [←List.range'_append_1,List.map_append,show b+1+i=b+i+1 by omega]

theorem neg_add (b i j : ℕ) : neg b (i+j) = neg b i ++ neg (b+i) j := by
  simp only [neg,seg_add,List.map_append]

theorem merge {b : ℕ} (hp : Cross p b i) (ht : Cross t (b+i) j) :
    Cross (p++t) b (i+j) := by
  unfold Cross
  rw [seg_add,neg_add,List.map_append,List.map_append]
  exact ⟨hp.1.append ht.1,hp.2.append ht.2⟩

theorem constants_in (p : List Pair) (v : Term) (h : v ∈ expand p) : v.2 ⊆ p := by
  induction p generalizing v with
  | nil => simp [expand] at h; simp [h]
  | cons a p ih =>
    rw [expand,List.mem_append,List.mem_map,List.mem_map] at h
    rcases h with ⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩
    · exact fun _ hb => List.mem_cons_of_mem a (ih u hu hb)
    · exact List.cons_subset_cons a (ih u hu)

theorem no_zero (h : Full p q) (n : ℤ) (v : Term) (hv : v ∈ expand p) :
    (v.2.map (coeff n)).prod ≠ 0 := by
  have e : 0 ∉ endpoints p := fun he => ((index_value q 0).mp (h.mem_iff.mp he)).2.2 rfl
  have f (a : Pair) (ha : a ∈ p) : coeff n a ≠ 0 := by
    have x : a.1 ≠ 0 := by
      intro eq
      apply e
      exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨a,ha,eq⟩))
    have y : a.2 ≠ 0 := by
      intro eq
      apply e
      exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨a,ha,eq⟩))
    simp [coeff,x,y]
  apply List.prod_ne_zero
  intro hz
  obtain ⟨a,ha,ea⟩ := List.mem_map.mp hz
  exact f a (constants_in p v hv ha) ea

end
end Tagiuri
