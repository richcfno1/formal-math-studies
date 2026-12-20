import Prefix

open List
namespace MonoStack

theorem mem_of_trim {a x : ℤ} {s : Word} (h : a ∈ (trim x s).2) : a ∈ s := by
  rw [←trim_eq s x]
  exact mem_append_right _ h

theorem not_top {a x y : ℤ} {s : Word} (ha : a < x) (hy : y < x) :
    ¬ Fits y (x::a::s) := by simp only [Fits]; omega

theorem peel_top {a x : ℤ} {s p : Word} (ha : a < x) (hp : Large x p) :
    run (x::a::s) p = x :: run (a::s) p := by
  cases p with
  | nil => rfl
  | cons y p => exact pop (not_top ha (hp y (by simp)))

theorem peel_bottom {a x : ℤ} {s p : Word} (ha : a < x) (hs : Large a s)
    (hp : Large a p) :
    run (s++[a,x]) p = run (s++[a]) p ++ [x] := by
  match s,p with
  | _,[] => simp
  | [],b::p =>
    have h := large_cons.mp hp
    rw [nil_append,nil_append,push (show Fits b [a,x] from .inl ⟨h.1,ha⟩),
      push (show Fits b [a] by trivial)]
    exact peel_bottom ha (large_cons.mpr ⟨h.1,hs⟩) h.2
  | c::s,b::p =>
    have H : Fits b (c::(s++[a,x])) ↔ Fits b (c::(s++[a])) := by
      cases s <;> rfl
    rw [cons_append,cons_append]
    by_cases f : Fits b (c::(s++[a]))
    · rw [push (H.mpr f),push f]
      exact peel_bottom ha (large_cons.mpr ⟨(large_cons.mp hp).1,hs⟩)
        (large_cons.mp hp).2
    · rw [pop (mt H.mp f),pop f,cons_append,peel_bottom ha (large_cons.mp hs).2 hp]
termination_by 2*p.length + s.length
decreasing_by
  all_goals simp
  all_goals omega

theorem barrier {a : ℤ} {s p : Word} (hs : Small a s)
    (ha' : s ≠ []) (hp : Large a p) :
    run (a::s) p = run [a] p ++ s := by
  match s with
  | [] => simp at ha'
  | b::s =>
    clear ha'
    have hb := (small_cons.mp hs).1
    suffices H : ∀ (v : Word), Large a v →
        run (v++a::b::s) p = run (v++[a]) p ++ (b::s) from
      H [] (by simp [Large])
    intro v hv
    clear hs
    induction p generalizing v with
    | nil => simp
    | cons y p ih =>
      obtain ⟨hy,hp⟩ := large_cons.mp hp
      induction v with
      | nil =>
        rw [nil_append,nil_append,push (show Fits y (a::b::s) from .inl ⟨hy,hb⟩),
          push (show Fits y [a] by trivial)]
        exact ih hp [y] (by simpa [Large])
      | cons z v iv =>
        have H : Fits y (z::(v++a::b::s)) ↔ Fits y (z::(v++[a])) := by cases v <;> rfl
        rw [cons_append,cons_append]
        by_cases f : Fits y (z::(v++[a]))
        · rw [push (H.mpr f),push f]
          exact ih hp (y::z::v) (large_cons.mpr ⟨hy,hv⟩)
        · rw [pop (mt H.mp f),pop f,cons_append,iv (large_cons.mp hv).2]

theorem nonempty_trim {s : Word} {x : ℤ} (h : s ≠ []) : (trim x s).2 ≠ [] := by
  obtain ⟨a,ha⟩ : ∃ a, Last s a := by
    obtain he|⟨l,b,he⟩ := eq_nil_or_concat s
    · contradiction
    exact ⟨b,l,by simpa using he⟩
  have := last_mem (trim_last ha x)
  intro e
  simp [e] at this

theorem large_trim {s : Word} {x y : ℤ} (hx : Large x s) (hy : Large y s) :
    trim x s = trim y s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    obtain ⟨ax,hx⟩ := large_cons.mp hx
    obtain ⟨ay,hy⟩ := large_cons.mp hy
    have eq : Fits x (a::s) ↔ Fits y (a::s) := by
      cases s with
      | nil => exact Iff.rfl
      | cons b s => simp only [Fits]; omega
    simp only [trim,eq,ih hx hy]

theorem mono_last_max {a y : ℤ} {s : Word} (h : Mono (y::s)) (e : Last s a)
    (hy : y < a) : Small y s := by
  rcases mono_cons h with d|d
  · exact d
  · exact False.elim ((not_lt_of_gt hy) (d a (last_mem e)))

theorem last_maximal {a y : ℤ} {p q : Word} (h : (a::p++y::q).Nodup)
    (ha : y < a) (hy : Large y (p++q)) :
    ∃ u, t (a::p++y::q) = u ++ [y,a] := by
  obtain ⟨hp,hq⟩ := large_append.mp hy
  have h' : (a::p++[y]).Nodup := by
    simp only [nodup_append,nodup_cons] at h ⊢
    simp only [mem_singleton,nodup_nil,not_mem_nil]
    grind
  obtain ⟨o,s,e,hs,ls,perm⟩ := stack_prefix h'
  have hh := mono_last_max hs ls ha
  obtain ⟨u,rfl⟩ := ls
  have hu : u = [] := by
    by_contra he
    obtain ⟨b,hb⟩ := exists_mem_of_ne_nil _ he
    have mem := perm.mem_iff.mp (show b ∈ o++y::(u++[a]) by simp [hb])
    have hb' : b ≠ a := by
      have z := perm.nodup_iff.mpr h'
      exact (nodup_append.mp (nodup_cons.mp (nodup_append.mp z).2.1).2).2.2 b hb a (by simp)
    have lt := hh b (by simp [hb])
    simp only [mem_append,mem_cons] at mem
    grind [Large]
  subst u
  rw [cons_append,t_cons,e]
  change ∃ v, o ++ run [y,a] q = _
  rw [show run [y,a] q = run [y] q ++ [a] from
    peel_bottom (s:=[]) ha (by simp [Large]) hq]
  obtain ⟨v,hv⟩ := t_last (p:=y::q) (a:=y) ⟨q,rfl⟩
  rw [t_cons] at hv
  exact ⟨o++v,by simp [hv]⟩

end MonoStack
