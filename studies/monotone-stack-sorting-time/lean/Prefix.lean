import Orientation

open List
namespace MonoStack

theorem trim_fits (s : Word) (x : ℤ) : Fits x (trim x s).2 := by
  induction s with
  | nil => trivial
  | cons a s ih => by_cases h : Fits x (a::s) <;> simp [trim,h,ih]

theorem trim_last {s : Word} {a : ℤ} (h : Last s a) (x : ℤ) :
    Last (trim x s).2 a := by
  obtain ⟨p,rfl⟩ := h
  induction p with
  | nil => exact ⟨[],by simp [trim,Fits]⟩
  | cons b p ih =>
    by_cases f : Fits x (b::(p++[a]))
    · exact ⟨b::p,by simp [trim,f]⟩
    · simpa [trim,f] using ih

theorem scan_last {s : Word} {a : ℤ} (h : Last s a) (p : Word) :
    Last (scan s p).2 a := by
  induction p generalizing s with
  | nil => exact h
  | cons x p ih =>
    apply ih
    obtain ⟨u,e⟩ := trim_last h x
    exact ⟨x::u,by rw [e,cons_append]⟩

theorem t_last {a : ℤ} {p : Word} (h : First p a) : Last (t p) a := by
  obtain ⟨s,rfl⟩ := h
  rw [t_cons,run]
  obtain ⟨w,e⟩ := scan_last (s:=[a]) (a:=a) ⟨[],rfl⟩ s
  exact ⟨_,by rw [e,← append_assoc]⟩

theorem scan_mono {s p : Word} (h : Mono s) (d : (p++s).Nodup) :
    Mono (scan s p).2 := by
  induction p generalizing s with
  | nil => exact h
  | cons x p ih =>
    have ds : (x :: p ++ (trim x s).2).Nodup := by
      have : (x::p ++ ((trim x s).1 ++ (trim x s).2)).Nodup := by rwa [trim_eq]
      simp only [←append_assoc, nodup_append, mem_append] at this
      simp only [nodup_append]
      grind
    have h' : Mono (trim x s).2 := by
      rw [← trim_eq s x] at h
      exact h.imp (fun z => (pairwise_append.mp z).2.1)
        (fun z => (pairwise_append.mp z).2.1)
    have dh : (p ++ x :: (trim x s).2).Nodup :=
      perm_middle.nodup_iff.mpr ds
    apply ih _ dh
    exact mono_push h' (nodup_append.mp dh).2.1 (trim_fits s x)

theorem trim_mono {s : Word} {x : ℤ} (h : Mono s) (d : (x::s).Nodup) :
    Mono (x::(trim x s).2) := scan_mono (p:=[x]) h d

theorem stack_prefix {a x : ℤ} {p : Word} (d : (a::p++[x]).Nodup) :
    ∃ o s, (∀ v, run [a] (p++x::v) = o ++ run (x::s) v) ∧
      Mono (x::s) ∧ Last s a ∧ (o++x::s) ~ (a::p++[x]) := by
  let f := scan [a] p
  let r := trim x f.2
  have hm : Mono f.2 := by
    exact scan_mono (s:=[a]) (.inl (by simp [Asc]))
      (perm_middle.nodup_iff.mpr (by simpa using (nodup_append.mp d).1))
  have d1 := (nodup_append.mp d).1
  have d2 : x ∉ a::p := by
    intro e
    exact (nodup_append.mp d).2.2 x e x (by simp) rfl
  have perm : (f.1 ++ f.2) ~ (a::p) :=
    (run_perm [a] p).trans (by simp)
  have d3 : (x::f.2).Nodup :=
    ((nodup_append (l₁:=f.1) (l₂:=x::f.2)).mp
      (perm_middle.nodup_iff.mpr ((perm.cons x).nodup_iff.mpr
        (nodup_cons.mpr ⟨d2,d1⟩)))).2.1
  have eq (v : Word) : run [a] (p++x::v) = (f.1 ++ r.1) ++ run (x::r.2) v := by
    rw [run_append,run_cons,append_assoc]
  refine ⟨_,_,eq,trim_mono hm d3,trim_last (scan_last ⟨[],rfl⟩ p) x,?_⟩
  rw [← show run [a] (p++[x]) = (f.1 ++ r.1) ++ (x::r.2) from eq []]
  exact (run_perm _ _).trans (by
    simpa only [append_nil,cons_append] using
      (perm_middle (l₁:=p++[x]) (l₂:=[]) (a:=a)))

theorem last_mem {a : ℤ} {s : Word} (h : Last s a) : a ∈ s := by
  obtain ⟨p,rfl⟩ := h
  simp

theorem last_uniq {a b : ℤ} {s : Word} (ha : Last s a) (hb : Last s b) : a = b := by
  obtain ⟨p,rfl⟩ := ha
  obtain ⟨q,he⟩ := hb
  have h := congrArg List.reverse he
  simp at h
  exact h.1

theorem last_cons {a b : ℤ} {s : Word} (ha : Last (b::s) a) (hne : s ≠ []) :
    Last s a := by
  obtain ⟨p,e⟩ := ha
  cases p with
  | nil => simp [hne] at e
  | cons c p => exact ⟨p,(cons.inj e).2⟩

end MonoStack
