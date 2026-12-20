import USP.Puzzle

/-!
# Explicit numeric certificates for non-strong puzzles

The checker takes a table, its width and a list of triples of numeric rows.
It never queries an abstract puzzle or a purported underlying 3DM instance.
The correctness theorem is for tables containing each row of a puzzle once,
with distinct row words and every column enumerated.
-/

namespace SUSP.Cert
open Family

abbrev Word := List ℕ
abbrev Table := List Word
abbrev Triple := Word × Word × Word
abbrev Witness := List Triple

def code : Family → ℕ
  | X => 0
  | Y => 1
  | Z => 2

def slotOK (t : Triple) (i : ℕ) : Bool :=
  let x := t.1.getD i 0
  let y := t.2.1.getD i 0
  let z := t.2.2.getD i 0
  decide ((x = 0 → y = 1 → z = 2) ∧
    (x = 0 → z = 2 → y = 1) ∧ (y = 1 → z = 2 → x = 0))

def rowOK (k : ℕ) (t : Triple) : Bool :=
  (List.range k).all (slotOK t)

def different (t : Triple) : Bool :=
  decide (¬ (t.1 = t.2.1 ∧ t.2.1 = t.2.2))

/-- A concrete verifier. Its arguments require no dependent witnesses. -/
def check (T : Table) (k : ℕ) (w : Witness) : Bool :=
  (w.map Prod.fst).isPerm T &&
  (w.map fun t => t.2.1).isPerm T &&
  (w.map fun t => t.2.2).isPerm T &&
  w.all (rowOK k) && w.any different

theorem check_iff (T : Table) (k : ℕ) (w : Witness) :
    check T k w = true ↔
    (w.map Prod.fst).Perm T ∧
    (w.map fun t => t.2.1).Perm T ∧
    (w.map fun t => t.2.2).Perm T ∧
    (∀ t ∈ w, rowOK k t = true) ∧
    ∃ t ∈ w, ¬ (t.1 = t.2.1 ∧ t.2.1 = t.2.2) := by
  simp only [check, Bool.and_eq_true, List.isPerm_iff, List.all_eq_true,
    List.any_eq_true, different, decide_eq_true_eq, and_assoc]

theorem witness_length {T : Table} {k : ℕ} {w : Witness} (h : check T k w = true) :
    w.length = T.length := by
  simpa using ((check_iff T k w).mp h).1.length_eq

theorem witness_rows {T : Table} {k : ℕ} {w : Witness} (h : check T k w = true)
    {t : Triple} (ht : t ∈ w) : t.1 ∈ T ∧ t.2.1 ∈ T ∧ t.2.2 ∈ T := by
  obtain ⟨hx,hy,hz,_⟩ := (check_iff _ _ _).mp h
  exact ⟨hx.mem_iff.mp (List.mem_map.mpr ⟨t,ht,rfl⟩),
    hy.mem_iff.mp (List.mem_map.mpr ⟨t,ht,rfl⟩),
    hz.mem_iff.mp (List.mem_map.mpr ⟨t,ht,rfl⟩)⟩

/-- Total number of ternary symbols, excluding list separators. -/
def symbols (w : Witness) : ℕ :=
  (w.map fun t => t.1.length + t.2.1.length + t.2.2.length).sum

theorem witness_symbols {T : Table} {k : ℕ} {w : Witness} (h : check T k w = true)
    (hwidth : ∀ u ∈ T, u.length = k) :
    symbols w = T.length * (k + k + k) := by
  have hw (t : Triple) (ht : t ∈ w) :
      t.1.length + t.2.1.length + t.2.2.length = k + k + k := by
    obtain ⟨hx,hy,hz⟩ := witness_rows h ht
    rw [hwidth _ hx, hwidth _ hy, hwidth _ hz]
  have count (v : Witness) (hv : ∀ t ∈ v, t.1.length + t.2.1.length + t.2.2.length = k + k + k) :
      symbols v = v.length * (k + k + k) := by
    induction v with
    | nil => simp [symbols]
    | cons t v ih =>
      have h1 := hv t (List.mem_cons_self ..)
      have h2 := ih (fun a ha => hv _ (List.mem_cons_of_mem _ ha))
      change t.1.length + t.2.1.length + t.2.2.length + symbols v =
        (v.length + 1) * (k + k + k)
      rw [h1,h2,Nat.add_mul,Nat.one_mul,Nat.add_comm]
  exact (count w hw).trans (congrArg (· * (k + k + k)) (witness_length h))

variable {R C : Type}

def word (p : R → C → Family) (cols : List C) (i : R) : Word :=
  cols.map fun j => code (p i j)

def table (p : R → C → Family) (rows : List R) (cols : List C) : Table :=
  rows.map (word p cols)

@[simp] theorem word_length (p : R → C → Family) (cols : List C) (i : R) :
    (word p cols i).length = cols.length := List.length_map _

@[simp] theorem table_length (p : R → C → Family) (rows : List R) (cols : List C) :
    (table p rows cols).length = rows.length := List.length_map _

theorem table_valid (p : R → C → Family) (rows : List R) (cols : List C)
    (u : Word) (hu : u ∈ table p rows cols) :
    u.length = cols.length ∧ ∀ a ∈ u, a < 3 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
  refine ⟨word_length _ _ _,?_⟩
  intro a ha
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
  cases p i j <;> decide

theorem code_injective : Function.Injective code := by
  intro a b
  cases a <;> cases b <;> simp [code]

theorem word_injective {p : R → C → Family} (hp : Function.Injective p)
    {cols : List C} (hc : ∀ j, j ∈ cols) : Function.Injective (word p cols) := by
  intro i j heq
  apply hp
  funext v
  exact code_injective (List.map_inj_left.mp heq v (hc v))

theorem word_getD (p : R → C → Family) {cols : List C} (i : R) {j : ℕ}
    (hj : j < cols.length) :
    (word p cols i).getD j 0 = code (p i cols[j]) := by
  simp [word, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

theorem slot_iff (p : R → C → Family) {cols : List C} (x y z : R) {j : ℕ}
    (hj : j < cols.length) :
    slotOK (word p cols x, word p cols y, word p cols z) j = true ↔
    good (p x cols[j] = X) (p y cols[j] = Y) (p z cols[j] = Z) := by
  have h0 (a : Family) : code a = 0 ↔ a = X := code_injective.eq_iff (b := X)
  have h1 (a : Family) : code a = 1 ↔ a = Y := code_injective.eq_iff (b := Y)
  have h2 (a : Family) : code a = 2 ↔ a = Z := code_injective.eq_iff (b := Z)
  simp only [slotOK, decide_eq_true_eq, word_getD p _ hj, h0, h1, h2, good]

theorem rowOK_iff (p : R → C → Family) {cols : List C} (hc : ∀ j, j ∈ cols)
    (x y z : R) :
    rowOK cols.length (word p cols x, word p cols y, word p cols z) = true ↔
    survives p x y z := by
  simp only [rowOK, List.all_eq_true, List.mem_range]
  constructor
  · intro h v
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp (hc v)
    exact (slot_iff p x y z hj).mp (h j hj)
  · intro h j hj
    exact (slot_iff p x y z hj).mpr (h cols[j])

theorem paired {a b c : Prop} : good a b c ↔ ¬ exactlyTwo a b c := by
  unfold good exactlyTwo
  tauto

theorem notStrong_iff (p : R → C → Family) :
    ¬ Strong p ↔ ∃ f g h : Equiv.Perm R,
      (∀ i, survives p (f i) (g i) (h i)) ∧
      ∃ i, ¬ (f i = g i ∧ g i = h i) := by
  classical
  constructor
  · intro hn
    unfold Strong at hn
    obtain ⟨f,hf⟩ := not_forall.mp hn
    obtain ⟨g,hg⟩ := not_forall.mp hf
    obtain ⟨h,hh⟩ := not_forall.mp hg
    refine ⟨f,g,h,fun i j => paired.mpr (fun he => hh (.inr ⟨i,j,he⟩)),?_⟩
    by_contra! he
    exact hh (.inl ⟨Equiv.ext fun i => (he i).1, Equiv.ext fun i => (he i).2⟩)
  · rintro ⟨f,g,h,hs,i,hne⟩ hp
    rcases hp f g h with ⟨hfg,hgh⟩ | ⟨u,v,huv⟩
    · exact hne ⟨Equiv.congr_fun hfg i, Equiv.congr_fun hgh i⟩
    · exact paired.mp (hs u v) huv

theorem perm_map {rows : List R} (hn : rows.Nodup) (hr : ∀ i, i ∈ rows)
    (f : Equiv.Perm R) (enc : R → Word) :
    (rows.map (enc ∘ f)).Perm (rows.map enc) := by
  have hp : (rows.map f).Perm rows := by
    apply (List.perm_ext_iff_of_nodup (hn.map f.injective) hn).mpr
    intro i
    exact ⟨fun _ => hr i, fun _ => List.mem_map.mpr ⟨f.symm i, hr _, f.apply_symm_apply i⟩⟩
  simpa only [List.map_map] using hp.map enc

theorem project {rows : List R} (hn : rows.Nodup) (hr : ∀ i, i ∈ rows)
    {enc : R → Word} (hi : Function.Injective enc) (w : Witness) (π : Triple → Word)
    (hp : (w.map π).Perm (rows.map enc)) :
    ∃ f : {t : Triple // t ∈ w} ≃ R, ∀ t, enc (f t) = π t.val := by
  classical
  have hex (t : {t : Triple // t ∈ w}) : ∃ i, enc i = π t.val := by
    obtain ⟨i,_,he⟩ := List.mem_map.mp (hp.mem_iff.mp (List.mem_map.mpr ⟨t.val,t.property,rfl⟩))
    exact ⟨i,he⟩
  choose f hf using hex
  have hbij : Function.Bijective f := by
    constructor
    · intro a b he
      apply Subtype.ext
      exact List.inj_on_of_nodup_map (hp.nodup_iff.mpr (hn.map hi)) a.property b.property
        ((hf a).symm.trans ((congrArg enc he).trans (hf b)))
    · intro i
      obtain ⟨t,ht,he⟩ := List.mem_map.mp (hp.mem_iff.mpr (List.mem_map.mpr ⟨i,hr i,rfl⟩))
      exact ⟨⟨t,ht⟩,hi ((hf ⟨t,ht⟩).trans he)⟩
  exact ⟨Equiv.ofBijective f hbij,hf⟩

/-- Correctness for any injective row assignment and complete enumerations.
In fact, duplicates in the column enumeration do not affect the equivalence. -/
theorem certificate_iff {p : R → C → Family} (hp : Function.Injective p)
    {rows : List R} {cols : List C} (hn : rows.Nodup) (hr : ∀ i, i ∈ rows)
    (hc : ∀ j, j ∈ cols) :
    ¬ Strong p ↔ ∃ w : Witness, check (table p rows cols) cols.length w = true := by
  have hi := word_injective hp hc
  rw [notStrong_iff]
  constructor
  · rintro ⟨f,g,h,hs,i,hne⟩
    let enc := word p cols
    let emit (j : R) : Triple := (enc (f j), enc (g j), enc (h j))
    refine ⟨rows.map emit, (check_iff _ _ _).mpr ⟨?_,?_,?_,?_,?_⟩⟩
    · rw [List.map_map]
      exact perm_map hn hr f enc
    · rw [List.map_map]
      exact perm_map hn hr g enc
    · rw [List.map_map]
      exact perm_map hn hr h enc
    · intro t ht
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
      exact (rowOK_iff p hc _ _ _).mpr (hs j)
    · exact ⟨emit i,List.mem_map.mpr ⟨i,hr i,rfl⟩,fun he => hne ⟨hi he.1,hi he.2⟩⟩
  · rintro ⟨w,hw⟩
    obtain ⟨hx,hy,hz,hs,t,ht,hne⟩ := (check_iff _ _ _).mp hw
    obtain ⟨x,ex⟩ := project hn hr hi w Prod.fst hx
    obtain ⟨y,ey⟩ := project hn hr hi w (fun t => t.2.1) hy
    obtain ⟨z,ez⟩ := project hn hr hi w (fun t => t.2.2) hz
    refine ⟨x.symm.trans x,x.symm.trans y,x.symm.trans z,?_,?_⟩
    · intro i
      apply (rowOK_iff p hc _ _ _).mp
      simp only [Equiv.trans_apply, ex, ey, ez]
      exact hs _ (x.symm i).property
    · let j : {t : Triple // t ∈ w} := ⟨t,ht⟩
      refine ⟨x j,?_⟩
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
      rintro ⟨hxy,hyz⟩
      apply hne
      exact ⟨(ex j).symm.trans ((congrArg (word p cols) hxy).trans (ey j)),
        (ey j).symm.trans ((congrArg (word p cols) hyz).trans (ez j))⟩

end SUSP.Cert
