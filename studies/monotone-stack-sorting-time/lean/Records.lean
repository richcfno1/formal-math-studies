import Distance

open List
namespace MonoStack

def Record (p : Word) (a : ℤ) := ∃ u v, p = u++a::v ∧ Endpt a v

theorem record_mem {p : Word} {a : ℤ} (h : Record p a) : a ∈ p := by
  obtain ⟨u,v,rfl,_⟩ := h
  simp

theorem record_neg {a : ℤ} {p : Word} : Record (neg p) (-a) ↔ Record p a := by
  have flip {p : Word} {a : ℤ} (h : Record p a) : Record (neg p) (-a) := by
    obtain ⟨u,v,rfl,h⟩ := h
    exact ⟨neg u,neg v,by simp,endpt_neg.mpr h⟩
  exact ⟨fun h => by simpa using flip h,flip⟩

theorem record_end {a : ℤ} {s : Word} (e : Endpt a s) : Record (a::s) a :=
  ⟨[],s,rfl,e⟩

theorem record_last {a : ℤ} {s : Word} (e : Last s a) : Record s a := by
  obtain ⟨u,rfl⟩ := e
  exact ⟨u,[],rfl,Or.inl (by simp [Small])⟩

theorem record_head {a : ℤ} {s : Word} (d : (a::s).Nodup) (e : Record (a::s) a) :
    Endpt a s := by
  obtain ⟨u,v,h,h'⟩ := e
  cases u with
  | nil => exact (cons.inj h).2.symm ▸ h'
  | cons x u =>
    exact False.elim ((nodup_cons.mp d).1 (by rw [(cons.inj h).2]; simp))

theorem record_cut {a b : ℤ} {q : Word} (e : Record (q++[a]) b) (ne : b ≠ a) :
    Record q b := by
  obtain ⟨u,v,h,h'⟩ := e
  obtain he | ⟨v,y,he⟩ := eq_nil_or_concat v
  · rw [he] at h
    exact False.elim (ne (last_uniq (s:=q++[a]) ⟨u,h⟩ ⟨q,rfl⟩))
  · rw [concat_eq_append] at he
    rw [he,←cons_append,←append_assoc] at h
    have : y = a := last_uniq (s:=q++[a]) ⟨_,h⟩ ⟨q,rfl⟩
    subst y
    rw [he] at h'
    exact ⟨_,_,append_cancel_right h,h'.imp
      (fun z => (small_append.mp z).1) (fun z => (large_append.mp z).1)⟩

theorem middle_preserved {a b : ℤ} {u v : Word} (h : (a::u++b::v).Nodup)
    (endp : Endpt b v) (ha : b < a) :
    Record (t (a::u++b::v)) b := by
  have h' : (a::u++[b]).Nodup := by
    simp only [nodup_append,nodup_cons] at h ⊢
    grind
  obtain ⟨o,s,e,hs,ls,_⟩ := stack_prefix h'
  have hh := mono_last_max hs ls ha
  have ne : s ≠ [] := by intro e; have := last_mem ls; simp [e] at this
  rw [cons_append,t_cons,e]
  rcases endp with hu|hl
  · have pr := run_perm (b::s) v
    have hb : Small b (v++s) := small_append.mpr ⟨hu,hh⟩
    have m : b ∈ run (b::s) v := (pr.trans perm_middle).mem_iff.mpr (by simp)
    obtain ⟨l,r,eq,_⟩ := eq_append_cons_of_mem m
    have hr : Small b r := by
      have pe : l++r ~ v++s :=
        (perm_middle.symm.trans (eq ▸ pr.trans perm_middle : (l++b::r) ~ b::(v++s))).cons_inv
      exact fun c hc => hb c (pe.mem_iff.mp (mem_append_right _ hc))
    rw [eq,←append_assoc]
    exact ⟨_,_,rfl,.inl hr⟩
  · rw [barrier hh ne hl]
    obtain ⟨w,hw⟩ := t_last (a:=b) (p:=b::v) ⟨_,rfl⟩
    rw [t_cons] at hw
    rw [hw,append_assoc,singleton_append,← append_assoc]
    exact ⟨_,_,rfl,.inl hh⟩

theorem record_step {p : Word} {a : ℤ} (h : p.Nodup) (hr : Record p a) :
    Record (t p) a := by
  obtain ⟨u,v,rfl,he⟩ := hr
  cases u with
  | nil => exact record_last (t_last (p:=a::v) ⟨_,rfl⟩)
  | cons x u =>
    have hn : x ≠ a := by
      intro e
      rw [cons_append] at h
      exact (nodup_cons.mp h).1 (by simp [e])
    rcases lt_or_gt_of_ne hn with hl|hl
    · rw [←record_neg,←t_neg,neg_append,neg_cons,neg_cons]
      exact middle_preserved (by simpa only [neg_append,neg_cons] using nodup_neg.mpr h)
        (endpt_neg.mpr he) (by omega)
    · exact middle_preserved h he hl

noncomputable section
open scoped Classical

def records (p : Word) := p.toFinset.filter (Record p)
def countR (p : Word) := (records p).card
def fuel (p : Word) := 2*p.length - countR p

@[simp] theorem mem_records {p : Word} {a : ℤ} : a ∈ records p ↔ Record p a := by
  simp [records]
  exact record_mem

theorem count_le (p : Word) : countR p ≤ p.length := by
  exact le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (toFinset_card_le _)

@[simp] theorem count_neg (p : Word) : countR (neg p) = countR p := by
  have eq : records (neg p) = (records p).image (-·) := by
    ext a
    simp only [mem_records,Finset.mem_image]
    constructor
    · intro h
      exact ⟨-a,(record_neg.mpr h) |> (fun z => by simpa using z),by simp⟩
    · rintro ⟨b,h,rfl⟩
      exact record_neg.mpr h
  unfold countR
  rw [eq,Finset.card_image_of_injective _ (by intro a b e; change -a = -b at e; omega)]

theorem count_step {p : Word} (h : p.Nodup) : countR p ≤ countR (t p) := by
  apply Finset.card_le_card
  intro a ha
  exact mem_records.mpr (record_step h (mem_records.mp ha))

theorem passive_gain {a : ℤ} {p : Word} (h : (a::p).Nodup) (e : ¬ Endpt a p) :
    countR (a::p) + 1 ≤ countR (t (a::p)) := by
  have ha : a ∉ records (a::p) := fun z => e (record_head h (mem_records.mp z))
  unfold countR
  rw [←Finset.card_insert_of_notMem ha]
  apply Finset.card_le_card
  intro b hb
  rcases Finset.mem_insert.mp hb with rfl|hm
  · exact mem_records.mpr (record_last (t_last ⟨_,rfl⟩))
  · exact mem_records.mpr (record_step h (mem_records.mp hm))

theorem count_cut (a : ℤ) (q : Word) : countR (q++[a]) ≤ countR q + 1 := by
  have h : records (q++[a]) ⊆ insert a (records q) := by
    intro b hb
    by_cases e : b = a
    · simp [e]
    exact Finset.mem_insert_of_mem (mem_records.mpr (record_cut (mem_records.mp hb) e))
  exact le_trans (Finset.card_le_card h) (Finset.card_insert_le _ _)

end

end MonoStack
