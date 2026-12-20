import Cover

namespace Cycles

def wrap (N x : A) :=
  if x.b < 0 then x.add N else if N.b ≤ x.b then x.sub N else x

theorem wrap_eq (N x : A) (q : ℕ) :
    (wrap N x).val q = x.val q + N.val q ∨
    (wrap N x).val q = x.val q - N.val q ∨ (wrap N x).val q = x.val q := by
  unfold wrap
  split_ifs <;> simp [A.add_val,A.sub_val]

structure Row where
  c : A
  j : A
  n : A
  s : ℤ
  single : Bool

namespace Row

def cs (r : Row) : AP := ⟨r.c,r.s,r.n⟩
def js (r : Row) : AP := ⟨r.j,if r.s = 0 then 0 else 2,r.n⟩

def side (N : A) (r : Row) (right : Bool) : AP :=
  if right then ⟨wrap N (r.c.add r.j), r.s + r.js.d,r.n⟩
  else ⟨wrap N (r.c.sub r.j), r.s - r.js.d,r.n⟩

def spread (N : A) (r : Row) : List AP :=
  if r.single then [side N r true] else [side N r true,side N r false]

def marks (q : ℕ) (r : Row) : List Mark :=
  (List.range (r.n.val q).toNat).map (fun i => (r.cs.term q i, r.js.term q i))

theorem center (r : Row) (q : ℕ) : (marks q r).map Prod.fst = r.cs.values q := by
  rw [marks,List.map_map]; rfl

theorem label (r : Row) (q : ℕ) : (marks q r).map Prod.snd = r.js.values q := by
  rw [marks,List.map_map]; rfl

theorem side_arc {N : A} {r : Row} {q i : ℕ} {right : Bool}
    (hc : Vertex (N.val q) (r.cs.term q i))
    (hj : 0 ≤ r.js.term q i ∧ 2 * r.js.term q i ≤ N.val q)
    (hx : Vertex (N.val q) ((side N r right).term q i)) :
    arc (N.val q) (r.cs.term q i) ((side N r right).term q i) = r.js.term q i := by
  unfold arc Vertex at *
  cases right
  · have h := wrap_eq N (r.c.sub r.j) q
    rw [A.sub_val] at h
    simp only [side,Bool.false_eq_true,↓reduceIte,cs,AP.term,show r.js.f = r.j by rfl,sub_mul] at *
    omega
  · have h := wrap_eq N (r.c.add r.j) q
    rw [A.add_val] at h
    simp only [side,↓reduceIte,cs,AP.term,show r.js.f = r.j by rfl,add_mul] at *
    omega

theorem side_hits {N : A} {r : Row} {q : ℕ} {x : ℤ} {right : Bool}
    (bound : ∀ p ∈ marks q r, Vertex (N.val q) p.1 ∧ 0 ≤ p.2 ∧ 2*p.2 ≤ N.val q)
    (hx : Vertex (N.val q) x) (mem : x ∈ (side N r right).values q) :
    ∃ p ∈ marks q r, arc (N.val q) p.1 x = p.2 := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
  have hi' : i ∈ List.range (r.n.val q).toNat := by
    cases right <;> exact hi
  have h : (r.cs.term q i,r.js.term q i) ∈ marks q r := List.mem_map.mpr ⟨i,hi',rfl⟩
  exact ⟨_,h,side_arc (bound _ h).1 (bound _ h).2 hx⟩

end Row

def labeling (rs : List Row) (q : ℕ) := rs.flatMap (Row.marks q)

def verified (M : A) (rs : List Row) :=
  ok (M.add M) (rs.map Row.cs) &&
  complete (M.add ⟨0,1⟩) (rs.map Row.js) &&
  complete (M.add M) (rs.flatMap (Row.spread (M.add M)))

theorem centers (rs : List Row) (q : ℕ) :
    (labeling rs q).map Prod.fst = atoms (rs.map Row.cs) q := by
  simp only [labeling,List.map_flatMap,Row.center,atoms,List.flatMap_map]

theorem labels (rs : List Row) (q : ℕ) :
    (labeling rs q).map Prod.snd = atoms (rs.map Row.js) q := by
  simp only [labeling,List.map_flatMap,Row.label,atoms,List.flatMap_map]

theorem verified_cover {M : A} {rs : List Row} {q : ℕ}
    (h : verified M rs) (pos : 0 < M.val q) :
    Extended ((M.add M).val q) (labeling rs q) ∧
    ((labeling rs q).length : ℤ) = M.val q + 1 := by
  simp only [verified,Bool.and_eq_true] at h
  have good := h.1.2
  simp only [complete,Bool.and_eq_true] at good
  obtain ⟨len,lab⟩ := exact_cover h.1.2 q
  have e : (M.add ⟨0,1⟩).val q = M.val q + 1 := by
    rw [A.add_val]; simp [A.val]
  rw [← labels, List.length_map, e] at len
  have both : ∀ p ∈ labeling rs q,
      Vertex ((M.add M).val q) p.1 ∧ 0 ≤ p.2 ∧ 2*p.2 ≤ (M.add M).val q := by
    intro p hp
    refine ⟨atoms_bounds h.1.1 q _ (by rw [← centers]; exact List.mem_map_of_mem hp),?_⟩
    have b := atoms_bounds good.1.1 q p.2 (by rw [← labels]; exact List.mem_map_of_mem hp)
    rw [e] at b
    rw [A.add_val]
    unfold Vertex at b
    omega
  refine ⟨⟨?_,?_,fun p hp => ⟨(both p hp).1,(both p hp).2.1⟩,?_,?_⟩,len⟩
  · rw [centers]; exact atoms_unique h.1.1 q
  · rw [labels]; exact atoms_unique good.1.1 q
  · rw [labels]; exact lab _ (by rw [e]; unfold Vertex; omega)
  · intro x hx
    have mem := (exact_cover h.2 q).2 x hx
    obtain ⟨ap,hap,hm⟩ := List.mem_flatMap.mp mem
    obtain ⟨r,hr,ha⟩ := List.mem_flatMap.mp hap
    have hr' : ∀ p ∈ Row.marks q r, p ∈ labeling rs q :=
      fun _ hp => List.mem_flatMap.mpr ⟨r,hr,hp⟩
    have hh : ∃ p ∈ Row.marks q r, arc ((M.add M).val q) p.1 x = p.2 := by
      unfold Row.spread at ha
      split at ha <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      · subst ap
        exact Row.side_hits (fun p hp => both p (hr' p hp)) hx hm
      · rcases ha with rfl|rfl <;> exact Row.side_hits (fun p hp => both p (hr' p hp)) hx hm
    obtain ⟨p,hp,he⟩ := hh
    exact ⟨p,hr' p hp,he⟩

theorem sound {M : A} {rs : List Row} {q n : ℕ} (h : verified M rs)
    (e : M.val q = 2*n) (hn : 3 ≤ n) :
    Optimal (4*n) (labeling rs q) ∧ (labeling rs q).length = 2*n + 1 := by
  have hv := verified_cover h (q := q) (by omega)
  rw [A.add_val,show M.val q + M.val q = 4*n by omega] at hv
  refine ⟨⟨hv.1,?_⟩,by omega⟩
  intro T ht
  have := lower ht
  omega

end Cycles
