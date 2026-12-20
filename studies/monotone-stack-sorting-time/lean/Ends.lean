import Records

open List
namespace MonoStack

theorem record_two {u : Word} {a b : ℤ} (d : (u++[a,b]).Nodup) :
    Record (u++[a,b]) a ∧ Record (u++[a,b]) b ∧ a ≠ b := by
  have hn : a ≠ b := by simpa using (nodup_append.mp d).2.1
  have he : Endpt a [b] := by simp [Endpt,Small,Large]; omega
  exact ⟨⟨u,[b],rfl,he⟩,record_last ⟨u++[a],by simp⟩,hn⟩

theorem split_two {p : Word} (n : 2 ≤ p.length) : ∃ u a b, p = u++[a,b] := by
  obtain ⟨v,b,h⟩ := (eq_nil_or_concat p).resolve_left (by intro e; simp [e] at n)
  rw [concat_eq_append] at h
  obtain ⟨u,a,g⟩ := (eq_nil_or_concat v).resolve_left (by intro e; simp [e,h] at n)
  exact ⟨u,a,b,by simp [h,g]⟩

theorem count_two {p : Word} (d : p.Nodup) (n : 2 ≤ p.length) : 2 ≤ countR p := by
  obtain ⟨u,a,b,rfl⟩ := split_two n
  obtain ⟨ha,hb,ne⟩ := record_two d
  exact Finset.one_lt_card.mpr ⟨_,mem_records.mpr ha,_,mem_records.mpr hb,ne⟩

theorem min_end {p : Word} (d : p.Nodup) (ne : p ≠ []) :
    ∃ a, Record p a ∧ ∀ b ∈ p, a ≤ b := by
  have h : p.toFinset.Nonempty := by simpa
  let a := p.toFinset.min' h
  have hl (b : ℤ) (hb : b ∈ p) : a ≤ b :=
    Finset.min'_le _ _ (mem_toFinset.mpr hb)
  refine ⟨a,?_,hl⟩
  obtain ⟨u,v,he,_⟩ := eq_append_cons_of_mem
    (show a ∈ p from mem_toFinset.mp (Finset.min'_mem _ _))
  refine ⟨u,v,he,.inl ?_⟩
  intro b hb
  have hle := hl b (by rw [he]; simp [hb])
  have hne : a ≠ b := by
    intro e
    have hd : (u++a::v).Nodup := he ▸ d
    exact (nodup_cons.mp (nodup_append.mp hd).2.1).1 (e.symm ▸ hb)
  omega

theorem min_penult {u : Word} {a b : ℤ} (d : (u++[a,b]).Nodup)
    (c : countR (u++[a,b]) = 2) (ab : a < b) : ∀ z ∈ u++[a,b], a ≤ z := by
  obtain ⟨ra,rb,ne⟩ := record_two d
  obtain ⟨y,hy,hmin⟩ := min_end d (by simp)
  by_cases e : y = a
  · rwa [e] at hmin
  have hy' : y < b := lt_of_le_of_lt (hmin a (by simp)) ab
  have : 2 < countR (u++[a,b]) :=
    Finset.two_lt_card.mpr ⟨_,mem_records.mpr ra,_,mem_records.mpr rb,_,
      mem_records.mpr hy,ne,Ne.symm e,ne_of_gt hy'⟩
  omega

theorem min_stack {a : ℤ} {s : Word} (h : Last s a) (m : Mono s)
    (ha : ∀ z ∈ s, z ≤ a) : Asc s := by
  rcases m with m|m
  · exact m
  obtain ⟨u,rfl⟩ := h
  have he : u = [] := by
    by_contra hne
    obtain ⟨b,hb⟩ := exists_mem_of_ne_nil _ hne
    exact (not_lt_of_ge (ha b (by simp [hb]))) ((pairwise_append.mp m).2.2 b hb a (by simp))
  simp [he,Asc]

theorem last_stack_len {u : Word} {a : ℤ} (ne : u ≠ []) :
    2 ≤ (scan [a] u).2.length := by
  obtain ⟨v,b,h⟩ := (eq_nil_or_concat u).resolve_left ne
  rw [concat_eq_append] at h
  rw [h,scan_append]
  simp only [scan]
  have hl := trim_last (scan_last (a:=a) (s:=[a]) ⟨[],rfl⟩ v) b
  obtain ⟨w,hw⟩ := hl
  simp [hw]

theorem maximal_suffix {a z : ℤ} {u v : Word}
    (h : (a::u++z::v).Nodup) (l : 4 ≤ (a::u++z::v).length)
    (ha : Large a (u++z::v)) (hz : ∀ b ∈ a::u++z::v, z ≤ b)
    (ne : v ≠ []) :
    ∃ o r, t (a::u++z::v) = o++z::r ∧ 3 ≤ r.length := by
  let s := (scan [a] u).2
  have dd := (nodup_append.mp h).1
  have pr : run [a] u ~ a::u := (run_perm [a] u).trans (by simp)
  have hs := scan_mono (s:=[a]) (p:=u) (.inl (by simp [Asc]))
    ((run_perm [a] u).nodup (pr.nodup_iff.mpr dd))
  have sl : Last s a := scan_last ⟨[],rfl⟩ u
  have hm (b : ℤ) (hb : b ∈ s) : b ∈ a::u :=
    pr.mem_iff.mp (mem_append_right _ hb)
  have hv : Small z v := by
    intro b hb
    have hle := hz b (by simp [hb])
    have hne := (nodup_cons.mp (nodup_append.mp h).2.1).1
    exact lt_of_le_of_ne hle (by intro e; exact hne (e.symm ▸ hb))
  have hs' : Small z s := by
    intro b hb
    have hle := hz b (mem_append_left _ (hm b hb))
    have hne := (nodup_append.mp h).2.2 b (hm b hb) z (by simp)
    omega
  have asc : Asc s := min_stack sl hs (fun b hb => by
    rcases mem_cons.mp (hm b hb) with rfl|hm
    · exact le_rfl
    exact le_of_lt (ha b (by simp [hm])))
  have ep : Fits z s := mono_fits (.inl (pairwise_cons.mpr ⟨hs',asc⟩))
  have ez : run (z::s) v = z :: run s v := by
    obtain ⟨w,f,he⟩ := exists_cons_of_ne_nil (show s ≠ [] by
      have := last_mem sl; intro e; simp [e] at this)
    obtain ⟨b,v,rfl⟩ := exists_cons_of_ne_nil ne
    have wz := hs' w (by simp [he])
    have zb := hv b (by simp)
    rw [he]
    exact pop (by simp only [Fits]; omega)
  refine ⟨(scan [a] u).1,run s v,?_,?_⟩
  · rw [cons_append,t_cons,run_append,push ep,ez]
  · rw [(run_perm s v).length_eq,length_append]
    have hp := length_pos_iff.mpr ne
    by_cases he : u = []
    · subst u
      change 3 ≤ v.length + 1
      simp at l
      omega
    · have : 2 ≤ s.length := last_stack_len he
      omega

theorem pivot_unique {a : ℤ} {u v s r : Word} (d : (u++a::v).Nodup)
    (e : u++a::v = s++a::r) : u = s ∧ v = r := by
  have ns : a ∉ s :=
    (nodup_cons.mp (perm_middle.nodup_iff.mp (e ▸ d : (s++a::r).Nodup))).1 ∘
      mem_append_left r
  have nu : a ∉ u := (nodup_cons.mp (perm_middle.nodup_iff.mp d)).1 ∘ mem_append_left v
  rcases append_eq_append_iff.mp e with ⟨l,rfl,h⟩|⟨l,rfl,h⟩
  · cases l with
    | nil => simp_all
    | cons b l =>
      have hb := (cons.inj h).1
      exact False.elim (ns (by simp [hb]))
  · cases l with
    | nil => simp_all
    | cons b l =>
      have hb := (cons.inj h).1
      exact False.elim (nu (by simp [hb]))

theorem tail_prev_max {p q : Word} {a : ℤ} (d : (a::p).Nodup)
    (ha : Large a p) (l : 4 ≤ (a::p).length) (e : t (a::p) = q++[a])
    (c : countR q = 2) : Tail (a::p) := by
  have n : 3 ≤ p.length := by simp at l; omega
  obtain ⟨⟨y,u,rfl,hy⟩,_⟩ := contract_max e ha d (by omega)
  have pe := tail_perm e
  have ll := pe.length_eq
  obtain ⟨w,z,hw⟩ := (eq_nil_or_concat u).resolve_left (by intro eu; simp [eu] at ll; omega)
  rw [concat_eq_append] at hw
  subst u
  have zy := hy z (by simp)
  rw [append_assoc] at pe e c
  have dn := pe.nodup_iff.mpr (nodup_cons.mp d).2
  have hmin := min_penult (u:=w) dn c zy
  have zm : z ∈ p := pe.mem_iff.mp (by simp)
  have za := ha z zm
  have lo (b : ℤ) (hb : b ∈ a::p) : z ≤ b := by
    rcases mem_cons.mp hb with rfl|hb
    · exact le_of_lt za
    · exact hmin _ (pe.mem_iff.mpr hb)
  obtain ⟨u,v,rfl,_⟩ := eq_append_cons_of_mem zm
  by_cases hv : v = []
  · subst v
    refine ⟨z,a::u,rfl,.inl ?_⟩
    intro b hb
    have le := lo b (mem_append_left [z] hb)
    have ne := (nodup_append.mp (show (a::u++[z]).Nodup from d)).2.2 b hb z (by simp)
    omega
  obtain ⟨o,r,hr,lr⟩ := maximal_suffix (a:=a) (u:=u) d l ha lo hv
  have d' := (t_perm _).nodup_iff.mpr d
  rw [cons_append] at hr
  rw [hr] at d'
  have he : o++z::r = w++z::[y,a] := hr.symm.trans (e.trans (by simp))
  have h := (pivot_unique d' he).2
  simp [h] at lr

theorem tail_prev {p q : Word} {a : ℤ} (d : (a::p).Nodup)
    (ha : Endpt a p) (l : 4 ≤ (a::p).length) (e : t (a::p) = q++[a])
    (c : countR q = 2) : Tail (a::p) := by
  rcases ha with h|h
  · have eq : t (-a::neg p) = neg q++[-a] := by rw [←neg_cons,t_neg,e]; simp
    exact tail_neg.mp (tail_prev_max (nodup_neg.mpr d) (large_neg.mpr h)
      (by simpa using l) eq (by simpa))
  · exact tail_prev_max d h l e c

end MonoStack
