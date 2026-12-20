import Ends

open List
namespace MonoStack

theorem trim_stays {s : Word} {a : ℤ} (e : (trim a s).1 = []) :
    (trim a s).2 = s := by simpa [e] using trim_eq s a

theorem scan_stays {p s : Word} (e : (scan s p).1 = []) :
    (scan s p).2 = p.reverse ++ s := by
  induction p generalizing s with
  | nil => rfl
  | cons a p ih =>
    simp only [scan,append_eq_nil_iff] at e
    simp only [scan,ih e.2,reverse_cons,append_assoc,singleton_append]
    rw [trim_stays e.1]

theorem no_pop_prefix {a : ℤ} {u v : Word} (d : (u++a::v).Nodup)
    (h : First (t (u++a::v)) a) :
    Mono (u++[a]) := by
  have dp : (u++[a]).Nodup := by
    simp only [nodup_append,nodup_cons] at d ⊢
    grind
  have dm := scan_mono (s:=[]) (p:=u++[a]) (.inl (by simp [Asc])) (by simpa)
  have e : (scan [] (u++[a])).1 = [] := by
    by_contra ne
    obtain ⟨b,s,hs⟩ := exists_cons_of_ne_nil ne
    obtain ⟨w,hw⟩ := h
    unfold t at hw
    rw [show u++a::v = (u++[a])++v by simp,run_append,hs,cons_append] at hw
    have hm : a ∈ (scan [] (u++[a])).1 := by simp [hs,(cons.inj hw).1]
    have hh := (t_perm (u++[a])).nodup_iff.mpr dp
    have h2 : a ∈ (scan [] (u++[a])).2 := by simp [scan_append,scan]
    exact (nodup_append.mp (show ((scan [] (u++[a])).1 ++ (scan [] (u++[a])).2).Nodup
      from hh)).2.2 a hm a h2 rfl
  rw [scan_stays e,append_nil] at dm
  exact (mono_reverse _).mp dm

theorem first_of_last {p : Word} {a : ℤ} (d : p.Nodup) (e : Last p a)
    (h : First (t p) a) : Mono p := by
  obtain ⟨u,rfl⟩ := e
  exact no_pop_prefix (v:=[]) d h

theorem last_turn {p : Word} {a : ℤ} (d : p.Nodup) (e : Last p a) :
    ∃ u v, t p = u++a::v ∧ Mono (a::v) := by
  obtain ⟨u,rfl⟩ := e
  have dm := scan_mono (s:=[]) (p:=u++[a]) (.inl (by simp [Asc])) (by simpa)
  exact ⟨(scan [] (u++[a])).1,(trim a (scan [] u).2).2,
    by simp only [t,run,scan_append,scan],by simpa only [scan_append,scan] using dm⟩

theorem run_sorted {s p : Word} {a : ℤ} (hs : Asc s) (hp : Asc p)
    (la : Last s a) (ha : Large a p) (d : (p++s).Nodup) : Asc (run s p) := by
  match p,s with
  | [],_ => exact hs
  | _::_,[] => have := last_mem la; simp at this
  | x::p,[y] =>
    have : y = a := last_uniq ⟨[],rfl⟩ la
    subst y
    have e := large_cons.mp ha
    rw [push (show Fits x [a] by trivial)]
    exact run_sorted (s:=[x,a]) (by simpa [Asc] using e.1)
      (pairwise_cons.mp hp).2 ⟨[x],rfl⟩ e.2 (perm_middle.nodup_iff.mpr d)
  | x::p,y::z::s =>
    have hn : x ≠ y := by intro e; exact (nodup_cons.mp d).1 (by simp [e])
    have yz := (pairwise_cons.mp hs).1 z (by simp)
    rcases lt_or_gt_of_ne hn with lt|lt
    · have ns : Asc (x::y::z::s) := pairwise_cons.mpr ⟨fun b hb => by
        rcases mem_cons.mp hb with rfl|hb
        · exact lt
        · exact lt_trans lt ((pairwise_cons.mp hs).1 b hb),hs⟩
      rw [push (mono_fits (.inl ns))]
      obtain ⟨u,he⟩ := la
      exact run_sorted ns (pairwise_cons.mp hp).2 ⟨x::u,by rw [he,cons_append]⟩
        (large_cons.mp ha).2 (perm_middle.nodup_iff.mpr d)
    · rw [pop (show ¬Fits x (y::z::s) by simp only [Fits]; omega)]
      apply pairwise_cons.mpr
      constructor
      · intro b hb
        rcases mem_append.mp ((run_perm _ _).mem_iff.mp hb) with h|h
        · rcases mem_cons.mp h with rfl|h
          · exact lt
          · exact lt_trans lt ((pairwise_cons.mp hp).1 b h)
        · exact (pairwise_cons.mp hs).1 b h
      · exact run_sorted (pairwise_cons.mp hs).2 hp (last_cons la (by simp)) ha
          (nodup_cons.mp (perm_middle.nodup_iff.mp d)).2
termination_by 2*p.length + s.length
decreasing_by
  all_goals simp
  all_goals omega

theorem valley {p : Word} {a b : ℤ} (d : p.Nodup) (ha : First p a)
    (amax : ∀ x ∈ p, x ≤ a) (bmin : ∀ x ∈ p, b ≤ x)
    (turn : ∃ u v, p = u++b::v ∧ Mono (b::v)) (h : First (t p) b) :
    Mono (t p) := by
  obtain ⟨u,v,rfl,m⟩ := turn
  have mp := no_pop_prefix d h
  have hs : Asc (u++[b]).reverse := by
    have hm := (mono_reverse _).mpr mp
    have hl : Last (u++[b]).reverse a := by
      have hu : First (u++[b]) a := by
        cases u with
        | nil => obtain ⟨w,e⟩ := ha; exact ⟨[],by simp [(cons.inj e).1]⟩
        | cons c u => obtain ⟨w,e⟩ := ha; exact ⟨_,by rw [cons_append,(cons.inj e).1]⟩
      obtain ⟨w,e⟩ := hu
      exact ⟨w.reverse,by rw [e,reverse_cons]⟩
    exact min_stack hl hm (fun x hx => amax x (by
      simp at hx ⊢; tauto))
  have hv : Asc v := by
    rcases m with m|m
    · exact (pairwise_cons.mp m).2
    · have he : v = [] := by
        by_contra ne
        obtain ⟨x,hx⟩ := exists_mem_of_ne_nil v ne
        exact not_lt_of_ge (bmin x (by simp [hx])) ((pairwise_cons.mp m).1 x hx)
      simp [he,Asc]
  rw [show u++b::v = (u++[b])++v by simp,prefix_mono mp]
  left
  have d1 : ((u++[b])++v).Nodup := by simpa
  have hm : a ∈ u++[b] := by
    obtain ⟨w,e⟩ := ha
    cases u with
    | nil => simp [(cons.inj e).1]
    | cons c u => simp [(cons.inj e).1]
  have hl : Last (u++[b]).reverse a := by
    obtain ⟨w,e⟩ := ha
    cases u with
    | nil => exact ⟨[],by simp [(cons.inj e).1]⟩
    | cons c u => exact ⟨(u++[b]).reverse,by simp [(cons.inj e).1]⟩
  apply run_sorted hs hv hl
  · intro x hx
    have ne := (nodup_append.mp d1).2.2 a hm x hx
    have := amax x (by simp [hx])
    omega
  · exact (perm_append_comm.trans ((reverse_perm _).append_right _)).nodup_iff.mpr d1

end MonoStack
