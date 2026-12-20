import USP.Defs

/-!
The list presentation of balanced three-dimensional matching.  Candidate
lists may contain duplicates.  Only membership, not the input order, is
required of a matching.  The same bridge applies to lists of structures
with three coordinate projections.
-/

namespace SUSP

abbrev Triple := ℕ × ℕ × ℕ

variable {α : Type} {size : ℕ}

def listEdges (size : ℕ) (ts : List Triple) : Edges (Fin size) :=
  fun i j k => (i.val, j.val, k.val) ∈ ts

instance listEdges_decidable (size : ℕ) (ts : List Triple) (i j k : Fin size) :
    Decidable (listEdges size ts i j k) := by
  unfold listEdges
  infer_instance

def ValidInput (size : ℕ) (ts : List Triple) : Prop :=
  ∀ t ∈ ts, t.1 < size ∧ t.2.1 < size ∧ t.2.2 < size

instance validInput_decidable (size : ℕ) (ts : List Triple) :
    Decidable (ValidInput size ts) := by
  unfold ValidInput
  infer_instance

/-- The list witness with arbitrary coordinate functions. -/
def ListWitness (size : ℕ) (ts M : List α) (x y z : α → ℕ) : Prop :=
  (∀ t ∈ M, t ∈ ts) ∧
  (M.map x).Perm (List.range size) ∧
  (M.map y).Perm (List.range size) ∧
  (M.map z).Perm (List.range size)

abbrev ListMatch (size : ℕ) (ts M : List Triple) :=
  ListWitness size ts M Prod.fst (fun t => t.2.1) (fun t => t.2.2)

theorem perm_val (f : Fin size → Fin size)
    (hinj : Function.Injective f) (hsur : Function.Surjective f) :
    ((List.finRange size).map fun i => (f i).val).Perm (List.range size) := by
  have hinj' : Function.Injective (fun i => (f i).val) :=
    fun _ _ h => hinj (Fin.ext h)
  refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map hinj')
    List.nodup_range).mpr fun n => ?_
  rw [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i,_,rfl⟩
    exact (f i).isLt
  · intro hn
    obtain ⟨i,hi⟩ := hsur ⟨n,hn⟩
    exact ⟨i,List.mem_finRange _,congrArg Fin.val hi⟩

theorem perm_coord (w : Fin size → α) (a : α → ℕ)
    (f : Fin size → Fin size) (ha : ∀ i, a (w i) = (f i).val)
    (hinj : Function.Injective f) (hsur : Function.Surjective f) :
    (((List.finRange size).map w).map a).Perm (List.range size) := by
  rw [List.map_map, show a ∘ w = (fun i => (f i).val) from funext ha]
  exact perm_val f hinj hsur

theorem hasPM_map_listEdges_iff (size : ℕ) (ts : List α) (x y z : α → ℕ) :
    HasPM (listEdges size (ts.map fun t => (x t,y t,z t))) ↔
      ∃ M, ListWitness size ts M x y z := by
  constructor
  · rintro ⟨M,hM⟩
    choose f g h using hM.coverX
    have pick (i : Fin size) : ∃ t ∈ ts,
        x t = i.val ∧ y t = (f i).val ∧ z t = (g i).val := by
      have he := hM.sub (h i)
      simpa only [listEdges, List.mem_map, Prod.mk.injEq] using he
    choose w hw hx hy hz using pick
    refine ⟨(List.finRange size).map w,?_,?_,?_,?_⟩
    · intro t ht
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
      exact hw i
    · exact perm_coord w x id hx Function.injective_id Function.surjective_id
    · refine perm_coord w y f hy ?_ ?_
      · intro i j hij
        have hm := h i
        rw [hij] at hm
        exact (hM.uniqY hm (h j)).1
      · intro j
        obtain ⟨i,k,hm⟩ := hM.coverY j
        exact ⟨i,(hM.uniqX (h i) hm).1⟩
    · refine perm_coord w z g hz ?_ ?_
      · intro i j hij
        have hm := h i
        rw [hij] at hm
        exact (hM.uniqZ hm (h j)).1
      · intro k
        obtain ⟨i,j,hm⟩ := hM.coverZ k
        exact ⟨i,(hM.uniqX (h i) hm).2⟩
  · rintro ⟨M,hsub,hx,hy,hz⟩
    let R : Edges (Fin size) := fun i j k =>
      ∃ t ∈ M, x t = i.val ∧ y t = j.val ∧ z t = k.val
    have bound (a : α → ℕ) (ha : (M.map a).Perm (List.range size))
        {t : α} (ht : t ∈ M) : a t < size :=
      List.mem_range.mp (ha.subset (List.mem_map.mpr ⟨t,ht,rfl⟩))
    have pick (a : α → ℕ) (ha : (M.map a).Perm (List.range size)) (i : Fin size) :
        ∃ t ∈ M, a t = i.val :=
      List.mem_map.mp (ha.symm.subset (List.mem_range.mpr i.isLt))
    refine ⟨R,?_⟩
    constructor
    · rintro i j k ⟨t,ht,h1,h2,h3⟩
      exact List.mem_map.mpr ⟨t, hsub _ ht, by rw [h1,h2,h3]⟩
    · intro i
      obtain ⟨t,ht,h1⟩ := pick x hx i
      exact ⟨⟨_,bound y hy ht⟩,⟨_,bound z hz ht⟩,t,ht,h1,rfl,rfl⟩
    · intro j
      obtain ⟨t,ht,h2⟩ := pick y hy j
      exact ⟨⟨_,bound x hx ht⟩,⟨_,bound z hz ht⟩,t,ht,rfl,h2,rfl⟩
    · intro k
      obtain ⟨t,ht,h3⟩ := pick z hz k
      exact ⟨⟨_,bound x hx ht⟩,⟨_,bound y hy ht⟩,t,ht,rfl,rfl,h3⟩
    · rintro i j k j' k' ⟨t,ht,h1,h2,h3⟩ ⟨u,hu,g1,g2,g3⟩
      obtain rfl := List.inj_on_of_nodup_map (hx.nodup_iff.mpr List.nodup_range)
        ht hu (h1.trans g1.symm)
      exact ⟨Fin.ext (h2.symm.trans g2),Fin.ext (h3.symm.trans g3)⟩
    · rintro i j k i' k' ⟨t,ht,h1,h2,h3⟩ ⟨u,hu,g1,g2,g3⟩
      obtain rfl := List.inj_on_of_nodup_map (hy.nodup_iff.mpr List.nodup_range)
        ht hu (h2.trans g2.symm)
      exact ⟨Fin.ext (h1.symm.trans g1),Fin.ext (h3.symm.trans g3)⟩
    · rintro i j k i' j' ⟨t,ht,h1,h2,h3⟩ ⟨u,hu,g1,g2,g3⟩
      obtain rfl := List.inj_on_of_nodup_map (hz.nodup_iff.mpr List.nodup_range)
        ht hu (h3.trans g3.symm)
      exact ⟨Fin.ext (h1.symm.trans g1),Fin.ext (h2.symm.trans g2)⟩

theorem hasPM_listEdges_iff (size : ℕ) (ts : List Triple) :
    HasPM (listEdges size ts) ↔ ∃ M, ListMatch size ts M := by
  have h := hasPM_map_listEdges_iff size ts Prod.fst (fun t => t.2.1) (fun t => t.2.2)
  change HasPM (listEdges size (ts.map id)) ↔ ∃ M, ListMatch size ts M at h
  simpa only [List.map_id] using h

def paddedEdges (size : ℕ) (ts : List Triple) : Edges (Fin (size+1)) :=
  listEdges (size+1) ((size,size,size) :: ts)

instance paddedEdges_decidable (size : ℕ) (ts : List Triple) (i j k : Fin (size+1)) :
    Decidable (paddedEdges size ts i j k) := listEdges_decidable _ _ _ _ _

theorem perm_succ {ns : List ℕ} :
    (size :: ns).Perm (List.range (size+1)) ↔ ns.Perm (List.range size) := by
  have hp : (List.range (size+1)).Perm (size :: List.range size) := by
    rw [List.range_succ]
    simpa only [List.append_nil] using
      (List.perm_middle (a := size) (l₁ := List.range size) (l₂ := []))
  exact ⟨fun h => (h.trans hp).cons_inv,fun h => (h.cons _).trans hp.symm⟩

/-- The last vertex on each axis occurs in exactly one candidate triple.
    This works even when size is zero or the input list has repetitions. -/
theorem hasPM_paddedEdges_iff {size : ℕ} {ts : List Triple} (hv : ValidInput size ts) :
    HasPM (paddedEdges size ts) ↔ HasPM (listEdges size ts) := by
  unfold paddedEdges
  rw [hasPM_listEdges_iff,hasPM_listEdges_iff]
  let d : Triple := (size,size,size)
  constructor
  · rintro ⟨M,hs,hx,hy,hz⟩
    have hd : d ∈ M := by
      obtain ⟨t,ht,he⟩ := List.mem_map.mp
        (hx.symm.subset (List.mem_range.mpr (Nat.lt_succ_self size)))
      rcases List.mem_cons.mp (hs t ht) with heq | hm
      · subst t
        exact ht
      exact False.elim ((hv _ hm).1.ne he)
    obtain ⟨l,r,rfl⟩ := List.append_of_mem hd
    have hp : (l ++ d :: r).Perm (d :: (l ++ r)) := List.perm_middle
    have hcoord (a : Triple → ℕ) (ha : a d = size)
        (h : ((l ++ d :: r).map a).Perm (List.range (size+1))) :
        ((l ++ r).map a).Perm (List.range size) := by
      apply perm_succ.mp
      simpa only [List.map_cons,ha] using (hp.symm.map a).trans h
    have hx' := hcoord Prod.fst rfl hx
    refine ⟨l ++ r,?_,hx',hcoord _ rfl hy,hcoord _ rfl hz⟩
    intro t ht
    rcases List.mem_cons.mp (hs t (hp.symm.subset (List.mem_cons_of_mem d ht))) with ht' | ht'
    · subst t
      have hlt : size < size :=
        List.mem_range.mp (hx'.subset (List.mem_map.mpr ⟨d, ht, rfl⟩))
      exact (Nat.lt_irrefl _ hlt).elim
    · exact ht'
  · rintro ⟨M,hs,hx,hy,hz⟩
    refine ⟨d :: M,?_,perm_succ.mpr hx,perm_succ.mpr hy,perm_succ.mpr hz⟩
    intro t ht
    exact List.mem_cons.mpr ((List.mem_cons.mp ht).imp_right (hs t))

/-- Invalid candidates are rejected by disabling all edges, including
    the padding edge. The index set is inhabited even for size zero. -/
def inputEdges (size : ℕ) (ts : List Triple) : Edges (Fin (size+1)) :=
  fun i j k => ValidInput size ts ∧ paddedEdges size ts i j k

instance inputEdges_decidable (size : ℕ) (ts : List Triple) (i j k : Fin (size+1)) :
    Decidable (inputEdges size ts i j k) := by
  unfold inputEdges
  infer_instance

theorem hasPM_inputEdges_iff (size : ℕ) (ts : List Triple) :
    HasPM (inputEdges size ts) ↔ ValidInput size ts ∧ HasPM (listEdges size ts) := by
  have heq (hv : ValidInput size ts) : inputEdges size ts = paddedEdges size ts := by
    funext i j k
    simp [inputEdges,hv]
  constructor
  · intro h
    have hv : ValidInput size ts := by
      obtain ⟨M,hM⟩ := h
      obtain ⟨_,_,ht⟩ := hM.coverX 0
      exact (hM.sub ht).1
    rw [heq hv] at h
    exact ⟨hv,(hasPM_paddedEdges_iff hv).mp h⟩
  · rintro ⟨hv,h⟩
    rw [heq hv]
    exact (hasPM_paddedEdges_iff hv).mpr h

theorem hasPM_input_iff (size : ℕ) (ts : List Triple) :
    HasPM (inputEdges size ts) ↔ ValidInput size ts ∧ ∃ M, ListMatch size ts M := by
  rw [hasPM_inputEdges_iff,hasPM_listEdges_iff]

theorem hasPM_map_inputEdges_iff (size : ℕ) (ts : List α) (x y z : α → ℕ) :
    HasPM (inputEdges size (ts.map fun t => (x t,y t,z t))) ↔
      (∀ t ∈ ts, x t < size ∧ y t < size ∧ z t < size) ∧
      ∃ M, ListWitness size ts M x y z := by
  rw [hasPM_inputEdges_iff, hasPM_map_listEdges_iff]
  simp only [ValidInput, List.forall_mem_map]

end SUSP
