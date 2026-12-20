import Outer

open List
namespace MonoStack

/-- Expand the maximum y with a new maximum x. Insert x before y, or
after y when y is last. -/
inductive Twin (x y : ℤ) : Word → Word → Prop where
  | before (u v : Word) (ne : v ≠ []) (h : Large y (u++v)) :
      Twin x y (u++x::y::v) (u++y::v)
  | after (u : Word) (h : Large y u) : Twin x y (u++[y,x]) (u++[y])

theorem y_not_mem {y : ℤ} {p : Word} (h : Large y p) : y ∉ p :=
  fun e => (lt_irrefl y) (h y e)

theorem twin_mono {x y : ℤ} {p q : Word} (ht : Twin x y p q) (hy : y < x)
    (l : 2 ≤ q.length) : Mono p ↔ Mono q := by
  cases ht with
  | before u v nv h =>
    obtain ⟨hu,hv⟩ := large_append.mp h
    constructor
    · intro H
      have hsub : u++y::v <+ u++x::y::v := (Sublist.cons _ (.refl _)).append_left _
      exact H.imp (fun z => z.sublist hsub) (fun z => z.sublist hsub)
    · intro H
      rcases H with ha|hd
      · have he : v = [] := by
          by_contra ne
          obtain ⟨a,hm⟩ := exists_mem_of_ne_nil v ne
          exact not_lt_of_gt (hv a hm)
            ((pairwise_cons.mp (pairwise_append.mp ha).2.1).1 a hm)
        contradiction
      · have he : u = [] := by
          by_contra ne
          obtain ⟨a,hm⟩ := exists_mem_of_ne_nil u ne
          exact not_lt_of_gt (hu a hm) ((pairwise_append.mp hd).2.2 a hm y (by simp))
        subst u
        right
        simp only [nil_append] at hd ⊢
        rw [Desc,pairwise_cons]
        refine ⟨?_,hd⟩
        intro z hz
        rcases mem_cons.mp hz with rfl|hz
        · exact hy
        · exact lt_trans (hv z hz) hy
  | after u h =>
    constructor
    · intro H
      have hsub : u++[y] <+ u++[y,x] :=
        (Sublist.cons_cons _ (Sublist.cons _ (.refl _))).append_left _
      exact H.imp (fun z => z.sublist hsub) (fun z => z.sublist hsub)
    · intro H
      rcases H with ha|hd
      · left
        rw [show u++[y,x] = (u++[y])++[x] by simp,Asc,pairwise_append]
        refine ⟨ha,by simp,?_⟩
        intro z hz w hw
        obtain rfl := mem_singleton.mp hw
        rcases mem_append.mp hz with hz|hz
        · exact lt_trans (h z hz) hy
        · rwa [mem_singleton.mp hz]
      · obtain ⟨a,hm⟩ := exists_mem_of_ne_nil u (by intro e; simp [e] at l)
        exact False.elim (not_lt_of_gt (h a hm) ((pairwise_append.mp hd).2.2 a hm y (by simp)))

theorem large_scan {u : Word} {y : ℤ} (h : Large y u) :
    Large y (scan [] u).1 ∧ Large y (scan [] u).2 := by
  apply large_append.mp
  exact fun a ha => h a ((t_perm u).mem_iff.mp ha)

theorem scan_ne {u : Word} (h : u ≠ []) : (scan [] u).2 ≠ [] := by
  cases u with
  | nil => contradiction
  | cons a u =>
    have hm := last_mem (scan_last (s:=[a]) (a:=a) ⟨[],rfl⟩ u)
    change (scan [a] u).2 ≠ []
    intro e
    simp [e] at hm

theorem twin_nonfirst {u v : Word} {x y : ℤ} (hy : y < x) (hu : Large y u)
    (hv : Large y v) (hn : u ≠ []) :
    Twin x y (t (u++x::y::v)) (t (u++y::v)) ∧
    (v = [] → Twin x y (t (u++[y,x])) (t (u++[y]))) := by
  obtain ⟨ho,hs⟩ := large_scan hu
  have hx := large_trim (x:=x) (s:=(scan [] u).2)
    (fun a ha => lt_trans (hs a ha) hy) hs
  let w := (trim y (scan [] u).2).1
  let s := (trim y (scan [] u).2).2
  have he : w++s = (scan [] u).2 := trim_eq _ _
  rw [←he] at hs
  obtain ⟨hw,hs⟩ := large_append.mp hs
  have ne : s ≠ [] := nonempty_trim (scan_ne hn)
  obtain ⟨b,s',es⟩ := exists_cons_of_ne_nil ne
  change (trim y (scan [] u).2).2 = b::s' at es
  have hb := hs b (by change b ∈ (trim y (scan [] u).2).2; rw [es]; simp)
  have heq : t (u++y::v) = ((scan [] u).1++w) ++ y::run (b::s') v := by
    unfold t
    rw [run_append,run_cons,es,peel_top hb hv,append_assoc]
  constructor
  · have heq' : t (u++x::y::v) = ((scan [] u).1++w) ++ x::y::run (b::s') v := by
      unfold t
      rw [run_append,run_cons,hx,es,pop (not_top (lt_trans hb hy) hy),
        push (show Fits y (b::s') by rw [←es]; apply trim_fits),peel_top hb hv,append_assoc]
    rw [heq',heq]
    apply Twin.before
    · intro e
      have hh := (run_perm (b::s') v).length_eq
      simp [e] at hh
    · refine large_append.mpr ⟨large_append.mpr ⟨ho,hw⟩,?_⟩
      intro a ha
      have hm := (run_perm (b::s') v).mem_iff.mp ha
      rcases mem_append.mp hm with h|h
      · exact hv a h
      · exact hs a (by change a ∈ (trim y (scan [] u).2).2; rwa [es])
  · intro e
    subst v
    have htail : t (u++[y]) = ((scan [] u).1++w) ++ y::b::s' := heq
    have ht : t (u++[y,x]) = ((scan [] u).1++w) ++ x::y::b::s' := by
      unfold t
      rw [run_append,run_cons,es,push (show Fits x (y::b::s') from .inr ⟨hb,hy⟩),
        run_empty,append_assoc]
    rw [ht,htail]
    exact Twin.before _ _ (by simp) (large_append.mpr ⟨large_append.mpr ⟨ho,hw⟩,
      by change Large y (trim y (scan [] u).2).2 at hs; rwa [es] at hs⟩)

theorem twin_step {x y : ℤ} {p q : Word} (ht : Twin x y p q) (hy : y < x)
    (l : 2 ≤ q.length) : Twin x y (t p) (t q) := by
  cases ht with
  | before u v nv h =>
    obtain ⟨hu,hv⟩ := large_append.mp h
    by_cases e : u = []
    · subst u
      simp only [nil_append,t_cons]
      rw [push (show Fits y [x] by trivial),
        show run [y,x] v = run [y] v ++ [x] from
          peel_bottom (s:=[]) hy (by simp [Large]) hv]
      obtain ⟨z,hz⟩ := t_last (p:=y::v) (a:=y) ⟨_,rfl⟩
      have perm := t_perm (y::v)
      rw [hz] at perm
      have hv' : z ~ v := ((show z++[y] ~ y::z by simp).symm.trans perm).cons_inv
      rw [t_cons] at hz
      rw [hz,append_assoc]
      exact Twin.after z (fun a ha => hv a (hv'.mem_iff.mp ha))
    · exact (twin_nonfirst hy hu hv e).1
  | after u h =>
    exact (twin_nonfirst (v:=[]) hy h (by simp [Large])
      (by intro e; simp [e] at l)).2 rfl

end MonoStack
