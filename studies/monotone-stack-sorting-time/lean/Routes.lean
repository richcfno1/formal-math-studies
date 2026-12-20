import Equality

open List
namespace MonoStack

theorem flush {s p : Word} {a b : ℤ} (hs : Asc (s++[a])) (hb : Large b s) :
    run (s++[a]) (b::p) = s ++ run [a] (b::p) := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    obtain ⟨xb,hb⟩ := large_cons.mp hb
    rw [cons_append] at hs ⊢
    obtain ⟨h1,h2⟩ := pairwise_cons.mp hs
    have hf : ¬ Fits b (x::(s++[a])) := by
      cases s with
      | nil => have := h1 a (by simp); simp only [nil_append,Fits]; omega
      | cons y s =>
        have := h1 y (by simp)
        simp only [cons_append,Fits]
        omega
    rw [pop hf,ih h2 hb,cons_append]

theorem flush_rev {s p : Word} {a b : ℤ} (hs : Desc (s++[a])) (hb : Small b s) :
    run (s++[a]) (b::p) = s ++ run [a] (b::p) := by
  have eq := flush (p:=neg p) (a:=-a) (b:=-b) (s:=neg s)
    (by simpa only [neg_append,neg_cons,neg_nil] using asc_neg.mpr hs)
    (large_neg.mpr hb)
  have he : neg (run (s++[a]) (b::p)) = neg (s ++ run [a] (b::p)) := by
    rw [←run_neg,neg_append,neg_append,←run_neg]
    simpa only [neg_cons,neg_nil] using eq
  simpa using congrArg neg he

theorem turn_down {s p : Word} {a b : ℤ} (hs : Asc (a::s)) (hb : Small b s) :
    t (a::s++b::p) = s.reverse ++ run [a] (b::p) := by
  rw [prefix_mono (.inl hs),reverse_cons]
  apply flush_rev
  · rw [←reverse_cons]
    exact pairwise_reverse.mpr hs
  · simpa [Small] using hb

theorem turn_up {s p : Word} {a b : ℤ} (hs : Desc (a::s)) (hb : Large b s) :
    t (a::s++b::p) = s.reverse ++ run [a] (b::p) := by
  rw [prefix_mono (.inr hs),reverse_cons]
  apply flush
  · rw [←reverse_cons]
    exact pairwise_reverse.mpr hs
  · simpa [Large] using hb

theorem run_change {a b c : ℤ} (h : b < a) (g : a < c) :
    run [a] [b,c] = [b,c,a] := by
  rw [push (show Fits b [a] by trivial),pop (by simp only [Fits]; omega),
    push (show Fits c [a] by trivial),run_empty]

theorem run_change_rev {a b c : ℤ} (h : c < a) (g : a < b) :
    run [a] [b,c] = [b,c,a] := by
  rw [push (show Fits b [a] by trivial),pop (by simp only [Fits]; omega),
    push (show Fits c [a] by trivial),run_empty]

theorem run_up {a b c : ℤ} (h : a < b) (g : b < c) :
    run [a] [b,c] = [c,b,a] := by
  rw [push (show Fits b [a] by trivial),push (show Fits c [b,a] from .inr ⟨h,g⟩),
    run_empty]

theorem run_down {a b c : ℤ} (h : b < a) (g : c < b) :
    run [a] [b,c] = [c,b,a] := by
  rw [push (show Fits b [a] by trivial),push (show Fits c [b,a] from .inl ⟨g,h⟩),
    run_empty]

theorem asc_wrap {s : Word} {b c : ℤ} (hs : Asc s) (lo : Small b s)
    (hi : Large c s) (bc : b < c) : Asc (b::s++[c]) := by
  rw [cons_append,Asc,pairwise_cons,pairwise_append]
  exact ⟨small_append.mpr ⟨lo,by simpa [Small]⟩,hs,by simp,
    fun x hx y hy => (mem_singleton.mp hy).symm ▸ hi _ hx⟩

theorem small_weaken {s : Word} {a b : ℤ} (ab : a < b) (hb : Small b s) :
    Small a s := fun _ h => lt_trans ab (hb _ h)

theorem large_weaken {s : Word} {a b : ℤ} (ab : a < b) (ha : Large a s) :
    Large b s := fun _ h => lt_trans (ha _ h) ab

theorem route1 {s : Word} {a b c d : ℤ} (hs : Asc s) (lo : Small b s)
    (hi : Large c s) (ab : a < b) (bc : b < c) (cd : c < d) :
    t (b::s++[c,a,d]) = c::s.reverse++[a,d,b] := by
  have h := turn_down (b:=a) (p:=[d]) (s:=s++[c]) (a:=b)
    (asc_wrap hs lo hi bc) (small_append.mpr ⟨small_weaken ab lo,
      by simpa [Small] using lt_trans ab bc⟩)
  simpa only [cons_append,append_assoc,nil_append,reverse_append,reverse_singleton,
    run_change ab (lt_trans bc cd)] using h

theorem route2 {s : Word} {a b c d : ℤ} (hs : Asc s) (lo : Small b s)
    (hi : Large c s) (ab : a < b) (bc : b < c) (cd : c < d) :
    t (c::s.reverse++[a,d,b]) = a::s++[d,b,c] := by
  have he : Desc (c::(s.reverse++[a])) := by
    have h' := asc_wrap hs (small_weaken ab lo) hi (lt_trans ab bc)
    simpa only [Desc,reverse_append,reverse_cons,reverse_nil,nil_append,singleton_append] using (show Desc (a::s++[c]).reverse from pairwise_reverse.mpr h')
  have hg : Large d (s.reverse++[a]) :=
    large_append.mpr ⟨by simpa [Large] using large_weaken cd hi,
      by simp [Large]; omega⟩
  simpa only [cons_append,append_assoc,nil_append,reverse_append,reverse_reverse,
    reverse_singleton,run_change_rev bc cd] using (turn_up (p:=[b]) he hg)

theorem route3 {s : Word} {a b c d : ℤ} (hs : Asc s) (lo : Small b s)
    (hi : Large c s) (ab : a < b) (bc : b < c) (cd : c < d) :
    t (a::s++[d,b,c]) = d::s.reverse++[c,b,a] := by
  have he : Asc (a::(s++[d])) := asc_wrap hs (small_weaken ab lo) (large_weaken cd hi)
    (by omega)
  have hg : Small b (s++[d]) := small_append.mpr ⟨lo,by simp [Small]; omega⟩
  simpa only [cons_append,append_assoc,nil_append,reverse_append,reverse_singleton,
    run_up ab bc] using (turn_down (p:=[c]) he hg)

theorem route4 {s : Word} {b c d : ℤ} (hs : Asc s) (hi : Large c s)
    (bc : b < c) (cd : c < d) :
    t (d::s.reverse++[c,b]) = s++[b,c,d] := by
  have he : Desc (d::s.reverse) :=
    pairwise_cons.mpr ⟨by simpa [Large] using large_weaken cd hi,pairwise_reverse.mpr hs⟩
  have hg : Large c s.reverse := by simpa [Large]
  simpa only [reverse_reverse,run_down cd bc] using (turn_up (p:=[b]) he hg)

end MonoStack
