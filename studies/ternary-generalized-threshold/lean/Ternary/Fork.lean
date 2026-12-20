import Std

namespace Ternary

abbrev Letter := Fin 3
abbrev Word := Nat → Letter
abbrev Pair := Letter × Letter

/-- Standard finite pigeonhole principle with the two witnesses in order. -/
theorem repeatIndex {n : Nat} (f : Fin (n+1) → Nat) (h : ∀ i, f i < n) :
    ∃ i j, i.val < j.val ∧ f i = f j := by
  apply Classical.byContradiction
  intro bad
  have inj : Function.Injective f := by
    intro i j he
    by_cases hij : i.val < j.val
    · exact False.elim (bad ⟨i,j,hij,he⟩)
    by_cases hji : j.val < i.val
    · exact False.elim (bad ⟨j,i,hji,he.symm⟩)
    omega
  have hnd : ((List.finRange _).map f).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact List.Pairwise.imp (fun hn eq => hn (inj eq)) (List.nodup_finRange _)
  have hs : (List.finRange _).map f ⊆ List.range n := by
    intro i hi
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hi
    exact List.mem_range.mpr (h x)
  have hh := hnd.length_le_of_subset hs
  simp at hh
  omega

def pack (a b c d : Letter) : Nat := 27*a.val + 9*b.val + 3*c.val + d.val

theorem pack_lt (a b c d : Letter) : pack a b c d < 81 := by unfold pack; omega

theorem unpack {a b c d e f g h : Letter} (he : pack a b c d = pack e f g h) :
    a = e ∧ b = f ∧ c = g ∧ d = h := by
  unfold pack at he
  have ha : a.val = e.val := by omega
  have hb : b.val = f.val := by omega
  have hc : c.val = g.val := by omega
  exact ⟨Fin.ext ha,Fin.ext hb,Fin.ext hc,Fin.ext (by omega)⟩

/-- The two digrams ab and ac disagree in their last symbol.
    Choosing b unequal to a ensures a third edge bd in the trigram abd. -/
structure Fork where
  a : Letter
  b : Letter
  c : Letter
  d : Letter
  ab : a ≠ b
  bc : b ≠ c

namespace Fork

def code (s : Fork) := pack s.a s.b s.c s.d

theorem eq_of_code {s t : Fork} (h : s.code = t.code) : s = t := by
  cases s; cases t
  obtain ⟨rfl,rfl,rfl,rfl⟩ := unpack h
  rfl

def edges (s : Fork) : List Pair := [(s.a,s.b),(s.a,s.c),(s.b,s.d)]

theorem nd (s : Fork) : s.edges.Nodup := by
  simp [edges,s.ab,s.bc]

def Separate (s t : Fork) := ∀ i ∈ s.edges, ∀ j ∈ t.edges, i ≠ j

theorem Separate.symm {s t : Fork} (h : s.Separate t) : t.Separate s :=
  fun i hi j hj => Ne.symm (h j hj i hi)

private theorem atMostNine (L : List Pair) (h : L.Nodup) : L.length ≤ 9 := by
  let f := fun e : Pair => e.1.val*3 + e.2.val
  have inj : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩ hh
    simp only [f] at hh
    simp only [Prod.mk.injEq]
    have : a.val = c.val := by omega
    exact ⟨Fin.ext this,Fin.ext (by omega)⟩
  have hnd : (L.map f).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact List.Pairwise.imp (fun hn eq => hn (inj eq)) h
  have hs : L.map f ⊆ List.range 9 := by
    intro i hi
    obtain ⟨⟨a,b⟩,_,rfl⟩ := List.mem_map.mp hi
    apply List.mem_range.mpr
    simp only [f]
    omega
  simpa using hnd.length_le_of_subset hs

/-- Three disjoint forks use the entire digram alphabet. -/
theorem cover {s t u : Fork}
    (st : s.Separate t) (su : s.Separate u) (tu : t.Separate u) (e : Pair) :
    e ∈ s.edges ∨ e ∈ t.edges ∨ e ∈ u.edges := by
  have nd₃ : (s.edges ++ (t.edges ++ u.edges)).Nodup := by
    refine List.nodup_append.mpr ⟨s.nd, List.nodup_append.mpr ⟨t.nd,u.nd,tu⟩,?_⟩
    intro i hi j hj
    rcases List.mem_append.mp hj with hj | hj
    · exact st i hi j hj
    · exact su i hi j hj
  apply Classical.byContradiction
  intro hh
  have nn := List.nodup_cons.mpr (And.intro
    (show e ∉ s.edges ++ (t.edges ++ u.edges) by simpa only [List.mem_append] using hh) nd₃)
  have bad := atMostNine _ nn
  simp [edges] at bad

/-- Even if the two outgoing edges of a are interchanged, the address
    of every vertex with two successors and its continuation are forced. -/
theorem common {s t : Fork} (inc : t.edges ⊆ s.edges) :
    s.a = t.a ∧ s.b = t.b ∧ s.d = t.d := by
  have h1 := inc (show (t.a,t.b) ∈ t.edges by simp [edges])
  have h2 := inc (show (t.a,t.c) ∈ t.edges by simp [edges])
  have h3 := inc (show (t.b,t.d) ∈ t.edges by simp [edges])
  simp only [edges,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h1 h2 h3
  have := t.bc
  have := t.ab
  have := s.ab
  grind

theorem forced {s t u v : Fork}
    (st : s.Separate t) (su : s.Separate u) (tu : t.Separate u)
    (tv : t.Separate v) (uv : u.Separate v) :
    s.a = v.a ∧ s.b = v.b ∧ s.d = v.d := by
  apply common
  intro i hi
  rcases cover st su tu i with hx | hx | hx
  · exact hx
  · exact False.elim (tv i hx i hi rfl)
  · exact False.elim (uv i hx i hi rfl)

end Fork
end Ternary
