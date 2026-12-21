import Products

/-!
# Characterizing equality in the union-closed sets conjecture

The two inputs say that in a family with no strict majority every used
column is balanced, and two such columns occur together in at least a
quarter of the rows. We show that this makes the rows exactly the patterns
respecting unused and repeated columns. In particular, a separating family
on its support is the full power set.
-/

namespace StrictMajority
open Finset

def Balanced : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (F : Family I),
    (∀ x ∈ F, ∀ y ∈ F, join x y ∈ F) →
    (∀ i, 2 * freq F i ≤ F.card) →
    ∀ i, 0 < freq F i → 2 * freq F i = F.card

def PairLower : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (F : Family I),
    (∀ x ∈ F, ∀ y ∈ F, join x y ∈ F) →
    (∀ i, 2 * freq F i ≤ F.card) →
    (∀ i, 0 < freq F i → 2 * freq F i = F.card) →
    ∀ i j, 0 < freq F i → 0 < freq F j →
      F.card ≤ 4 * freq (F.filter fun x => x i = true) j

def Poonen : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (F : Family I),
    F.Nonempty →
    (∀ x ∈ F, ∀ y ∈ F, join x y ∈ F) →
    (∀ i, 2 * freq F i ≤ F.card) →
    (∀ i, 0 < freq F i) →
    (∀ i j, i ≠ j → ∃ x ∈ F, x i ≠ x j) →
    F = Finset.univ

variable {I : Type} {F : Family I}

def ones (F : Family I) (i : I) := F.filter fun x => x i = true

def zeros (F : Family I) (i : I) := F.filter fun x => ¬ x i = true

theorem split_card (F : Family I) (i : I) :
    (ones F i).card + (zeros F i).card = F.card :=
  card_filter_add_card_filter_not _

theorem split_freq (F : Family I) (i j : I) :
    freq (ones F i) j + freq (zeros F i) j = freq F j := by
  have h := split_card (ones F j) i
  unfold ones zeros at h
  rw [filter_comm, filter_comm (fun x : I → Bool => x j = true)
    (fun x => ¬x i = true)] at h
  exact h

theorem positive_iff (F : Family I) (i : I) :
    0 < freq F i ↔ ∃ x ∈ F, x i = true := by simp [freq,card_pos,Finset.Nonempty]

theorem closed_zeros (hc : ∀ x ∈ F, ∀ y ∈ F, join x y ∈ F) (i : I) :
    ∀ x ∈ zeros F i, ∀ y ∈ zeros F i, join x y ∈ zeros F i := by
  intro x hx y hy
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hc _ hx _ hy, by simp [join,hx',hy']⟩

/-- A candidate row must be zero in every unused column and agree on
each pair of columns with identical incidence sets. -/
def Pattern (F : Family I) (x : I → Bool) : Prop :=
  (∀ i, x i = true → 0 < freq F i) ∧
  ∀ i j, (∀ y ∈ F, y i = y j) → x i = x j

theorem pattern_of_mem {x : I → Bool} (hx : x ∈ F) : Pattern F x :=
  ⟨fun i hi => (positive_iff F i).mpr ⟨x,hx,hi⟩,fun _ _ h => h x hx⟩

variable [Fintype I] [DecidableEq I]

theorem half_zeros (hb : Balanced) (hp : PairLower)
    (hc : ∀ x ∈ F, ∀ y ∈ F, join x y ∈ F)
    (hh : ∀ i, 2 * freq F i ≤ F.card)
    (i : I) (hi : 0 < freq F i) :
    ∀ j, 2 * freq (zeros F i) j ≤ (zeros F i).card := by
  intro j
  have h := hb I F hc hh
  have hci : 2 * (ones F i).card = F.card := h i hi
  have hsum := split_card F i
  have hfj := split_freq F i j
  by_cases hj : 0 < freq F j
  · have hij : F.card ≤ 4 * freq (ones F i) j := hp I F hc hh h i j hi hj
    have := hh j
    omega
  · omega

omit [Fintype I] [DecidableEq I] in
theorem vanishes_or_copy
    (h : ∀ i, 0 < freq F i → 2 * freq F i = F.card)
    {i j : I} (hi : 0 < freq F i) (hj : 0 < freq F j)
    (hz : ¬ 0 < freq (zeros F i) j) : ∀ x ∈ F, x j = x i := by
  have hsub : ones F j ⊆ ones F i := by
    intro x hx
    obtain ⟨hx,hxj⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hx,?_⟩
    by_contra hxi
    exact hz ((positive_iff _ _).mpr ⟨x,mem_filter.mpr ⟨hx,hxi⟩,hxj⟩)
  have heq : ones F j = ones F i := by
    apply eq_of_subset_of_card_le hsub
    change freq F i ≤ freq F j
    have := h i hi
    have := h j hj
    omega
  intro x hx
  have hm : x ∈ ones F j ↔ x ∈ ones F i := by rw [heq]
  exact Bool.eq_iff_iff.mpr (by simpa [ones,hx] using hm)

theorem pair_exact (hb : Balanced) (hp : PairLower)
    (hc : ∀ x ∈ F, ∀ y ∈ F, join x y ∈ F)
    (hh : ∀ i, 2 * freq F i ≤ F.card)
    {i j : I} (hi : 0 < freq F i) (hj : 0 < freq F j)
    (hne : ¬ ∀ x ∈ F, x i = x j) :
    4 * freq (ones F i) j = F.card := by
  have h := hb I F hc hh
  have hz : 0 < freq (zeros F i) j := by
    by_contra hn
    exact hne (fun x hx => (vanishes_or_copy h hi hj hn x hx).symm)
  have hu := hb I (zeros F i) (closed_zeros hc i) (half_zeros hb hp hc hh i hi) j hz
  have hci : 2 * (ones F i).card = F.card := h i hi
  have hj' := h j hj
  have hsum := split_card F i
  have hfj := split_freq F i j
  omega

/-- No new equalities between surviving columns can arise upon deleting
the rows through one point. The rows containing both columns in the
smaller family would account for all their joint occurrences, leaving
no room for their union with a row through the deleted point. -/
theorem same_zeros (hb : Balanced) (hp : PairLower)
    (hc : ∀ x ∈ F, ∀ y ∈ F, join x y ∈ F)
    (hh : ∀ i, 2 * freq F i ≤ F.card)
    {i j k : I} (hi : 0 < freq F i) (hj : 0 < freq (zeros F i) j)
    (he : ∀ x ∈ zeros F i, x j = x k) : ∀ x ∈ F, x j = x k := by
  by_contra hne
  obtain ⟨x,hx,hxj⟩ := (positive_iff _ _).mp hj
  have hxk := (he x hx).symm.trans hxj
  have hxF := (mem_filter.mp hx).1
  have hjF : 0 < freq F j := (positive_iff _ _).mpr ⟨x,hxF,hxj⟩
  have hkF : 0 < freq F k := (positive_iff _ _).mpr ⟨x,hxF,hxk⟩
  have hsize := pair_exact hb hp hc hh hjF hkF hne
  have hsub : ones (zeros F i) j ⊆ ones (ones F j) k := by
    intro y hy
    obtain ⟨hy,hyj⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hy).1,hyj⟩,
      (he y hy).symm.trans hyj⟩
  have hcard : (ones (ones F j) k).card ≤ (ones (zeros F i) j).card := by
    change freq (ones F j) k ≤ freq (zeros F i) j
    have hu := hb I (zeros F i) (closed_zeros hc i) (half_zeros hb hp hc hh i hi) j hj
    have hci : 2 * (ones F i).card = F.card := hb I F hc hh i hi
    have := split_card F i
    omega
  obtain ⟨y,hy,hyi⟩ := (positive_iff _ _).mp hi
  have hz : join x y ∈ ones (ones F j) k := by
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hc _ hxF _ hy,by simp [join,hxj]⟩,
      by simp [join,hxk]⟩
  rw [← eq_of_subset_of_card_le hsub hcard] at hz
  exact (mem_filter.mp (mem_filter.mp hz).1).2 (by simp [join,hyi])

def restrictRow (F : Family I) (x : I → Bool) : I → Bool :=
  fun j => if 0 < freq F j then x j else false

theorem pattern_restrict (hb : Balanced) (hp : PairLower)
    (hc : ∀ x ∈ F, ∀ y ∈ F, join x y ∈ F)
    (hh : ∀ i, 2 * freq F i ≤ F.card)
    {i : I} (hi : 0 < freq F i) {x : I → Bool} (hx : Pattern F x) :
    Pattern (zeros F i) (restrictRow (zeros F i) x) := by
  constructor
  · intro j hj
    by_contra h
    simp [restrictRow,h] at hj
  · intro j k he
    have hfreq : freq (zeros F i) j = freq (zeros F i) k := by
      unfold freq
      congr 1
      exact filter_congr (fun y hy => by rw [he y hy])
    unfold restrictRow
    rw [← hfreq]
    split
    · exact hx.2 _ _ (same_zeros hb hp hc hh hi ‹_› he)
    · rfl

omit [Fintype I] [DecidableEq I] in
theorem restrict_inj
    (h : ∀ i, 0 < freq F i → 2 * freq F i = F.card)
    {i : I} (hi : 0 < freq F i) {x y : I → Bool}
    (hx : Pattern F x) (hy : Pattern F y) (hxy : x i = y i)
    (he : restrictRow (zeros F i) x = restrictRow (zeros F i) y) :
    x = y := by
  funext j
  by_cases hj : 0 < freq (zeros F i) j
  · simpa [restrictRow,hj] using congrFun he j
  by_cases hu : 0 < freq F j
  · have hji := vanishes_or_copy h hi hu hj
    exact (hx.2 j i hji).trans (hxy.trans (hy.2 j i hji).symm)
  · exact Bool.eq_iff_iff.mpr ⟨fun h => (hu (hx.1 _ h)).elim, fun h => (hu (hy.1 _ h)).elim⟩

/-- With the two frequency hypotheses, a nonempty family with no strict
majority contains every pattern respecting its unused and repeated columns. -/
theorem equality_patterns (hb : Balanced) (hp : PairLower)
    (F : Family I) (hne : F.Nonempty)
    (hc : ∀ x ∈ F, ∀ y ∈ F, join x y ∈ F)
    (hh : ∀ i, 2 * freq F i ≤ F.card) :
    ∀ x, Pattern F x ↔ x ∈ F := by
  suffices aux : ∀ x, Pattern F x → x ∈ F from
    fun x => ⟨aux x,pattern_of_mem⟩
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases hs : ∃ i, 0 < freq F i
    · obtain ⟨i,hi⟩ := hs
      have h := hb I F hc hh
      have hcard : (ones F i).card = (zeros F i).card := by
        have hei : 2 * (ones F i).card = F.card := h i hi
        have := split_card F i
        omega
      have hpos : 0 < (ones F i).card := hi
      have hne' : (zeros F i).Nonempty := card_pos.mp (hcard ▸ hpos)
      have hlt : zeros F i ⊂ F := by
        refine ssubset_def.mpr ⟨filter_subset _ _,?_⟩
        intro hsub
        have hle := card_le_card hsub
        have := split_card F i
        omega
      have hrest (x : I → Bool) (hx : Pattern F x) :
          restrictRow (zeros F i) x ∈ zeros F i :=
        ih _ hlt hne' (closed_zeros hc i) (half_zeros hb hp hc hh i hi) _
          (pattern_restrict hb hp hc hh hi hx)
      have hs : (ones F i).image (restrictRow (zeros F i)) ⊆ zeros F i := by
        intro z hz
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
        exact hrest _ (pattern_of_mem (mem_filter.mp hx).1)
      have hinj : Set.InjOn (restrictRow (zeros F i)) (↑(ones F i)) := by
        intro x hx y hy
        obtain ⟨hx,hxi⟩ := mem_filter.mp hx
        obtain ⟨hy,hyi⟩ := mem_filter.mp hy
        exact restrict_inj h hi (pattern_of_mem hx) (pattern_of_mem hy) (hxi.trans hyi.symm)
      have he : (ones F i).image (restrictRow (zeros F i)) = zeros F i :=
        eq_of_subset_of_card_le hs (by rw [card_image_of_injOn hinj,hcard])
      intro x hx
      have hz := hrest x hx
      by_cases hxi : x i = true
      · have hz' : restrictRow (zeros F i) x ∈ (ones F i).image (restrictRow (zeros F i)) := by
          rw [he]
          exact hz
        obtain ⟨y,hy,hey⟩ := mem_image.mp hz'
        obtain ⟨hy,hyi⟩ := mem_filter.mp hy
        exact (restrict_inj h hi (pattern_of_mem hy) hx (hyi.trans hxi.symm) hey) ▸ hy
      · obtain ⟨hy,hyi⟩ := mem_filter.mp hz
        have hey : restrictRow (zeros F i) (restrictRow (zeros F i) x) =
            restrictRow (zeros F i) x := by
          funext j
          simp [restrictRow]
        have hix := (Bool.eq_false_iff.mpr hyi).trans (Bool.eq_false_iff.mpr hxi).symm
        exact (restrict_inj h hi (pattern_of_mem hy) hx hix hey) ▸ hy
    · obtain ⟨y,hy⟩ := hne
      intro x hx
      have he : y = x := by
        funext j
        exact Bool.eq_iff_iff.mpr
          ⟨fun h => (hs ⟨j,(pattern_of_mem hy).1 _ h⟩).elim,fun h => (hs ⟨j,hx.1 _ h⟩).elim⟩
      exact he ▸ hy

theorem equality_cube (hb : Balanced) (hp : PairLower) (F : Family I)
    (hne : F.Nonempty) (hc : ∀ x ∈ F, ∀ y ∈ F, join x y ∈ F)
    (hh : ∀ i, 2 * freq F i ≤ F.card)
    (hu : ∀ i, 0 < freq F i)
    (hs : ∀ i j, i ≠ j → ∃ x ∈ F, x i ≠ x j) : F = Finset.univ := by
  apply eq_univ_iff_forall.mpr
  intro x
  refine (equality_patterns hb hp F hne hc hh x).mp ⟨fun i _ => hu i,?_⟩
  intro i j he
  by_cases hij : i = j
  · rw [hij]
  · obtain ⟨y,hy,hy'⟩ := hs i j hij
    exact (hy' (he _ hy)).elim

theorem poonen_of_pair (hb : Balanced) (hp : PairLower) : Poonen :=
  fun _ _ _ => equality_cube hb hp

theorem cube_balanced (i : I) :
    2 * freq (univ : Family I) i = (univ : Family I).card := by
  have he : (ones (univ : Family I) i).card = (zeros (univ : Family I) i).card := by
    refine card_bij' (fun x _ j => !(x j)) (fun x _ j => !(x j)) ?_ ?_ ?_ ?_
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _, by simp [(mem_filter.mp hx).2]⟩
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _, by simp [(mem_filter.mp hx).2]⟩
    · intro x _
      funext j
      simp
    · intro x _
      funext j
      simp
  change 2 * (ones (univ : Family I) i).card = _
  have := split_card (univ : Family I) i
  omega

/-- The strict version implies Frankl's conjecture. Removing unused and
repeated columns preserves both the number of rows and the frequencies
of the remaining columns. The full cube is balanced. -/
theorem Poonen.bound (h : Poonen) : Bound 1 2 := by
  intro J _ _ G hg hc
  by_contra hbad
  have hlt (j : J) : 2 * freq G j < G.card := by
    have hh := lt_of_not_ge (fun hj : 1 * G.card ≤ 2 * freq G j => hbad ⟨j,hj⟩)
    simpa using hh
  let S := (univ.filter (fun j => 0 < freq G j)).image (ones G)
  let K := ↥S
  have hex (k : K) : ∃ j, 0 < freq G j ∧ ones G j = k.val := by
    obtain ⟨j,hj,he⟩ := mem_image.mp k.property
    exact ⟨j,(mem_filter.mp hj).2,he⟩
  choose r hr hre using hex
  let proj : (J → Bool) → K → Bool := fun x k => x (r k)
  let F := G.image proj
  have hi : Set.InjOn proj ↑G := by
    intro x hx y hy he
    funext j
    by_cases hu : 0 < freq G j
    · let k : K := ⟨ones G j,mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hu⟩)⟩
      have he' (z : J → Bool) (hz : z ∈ G) : z (r k) = z j := by
        have hm : z ∈ ones G (r k) ↔ z ∈ ones G j := by rw [hre k]
        exact Bool.eq_iff_iff.mpr (by simpa [ones,hz] using hm)
      exact (he' x hx).symm.trans ((congrFun he k).trans (he' y hy))
    · exact Bool.eq_iff_iff.mpr
        ⟨fun e => (hu ((pattern_of_mem hx).1 j e)).elim,
         fun e => (hu ((pattern_of_mem hy).1 j e)).elim⟩
  have hsize : F.card = G.card := card_image_of_injOn hi
  have hf (k : K) : freq F k = freq G (r k) := by
    unfold freq F
    rw [filter_image]
    exact card_image_of_injOn (hi.mono fun _ hx => (mem_filter.mp hx).1)
  have hsep (k l : K) (hne : k ≠ l) : ∃ x ∈ F, x k ≠ x l := by
    by_contra! he
    apply hne
    apply Subtype.ext
    rw [← hre k,← hre l]
    exact filter_congr (fun x hx => by
      rw [show x (r k) = x (r l) from he (proj x) (mem_image_of_mem _ hx)])
  have hcl : ∀ x ∈ F, ∀ y ∈ F, join x y ∈ F := by
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨join a b,hc a ha b hb,rfl⟩
  obtain ⟨x,hx,j,hj⟩ := hg
  have hj' := (positive_iff _ _).mpr ⟨x,hx,hj⟩
  let k : K := ⟨ones G j,mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hj'⟩)⟩
  have he : F = univ := h K F ⟨_,mem_image_of_mem _ hx⟩ hcl
    (fun l => by rw [hf,hsize]; exact (hlt _).le)
    (fun l => by rw [hf]; exact hr l) hsep
  have hh := hlt (r k)
  rw [← hsize,← hf,he] at hh
  exact hh.ne (cube_balanced k)

end StrictMajority
