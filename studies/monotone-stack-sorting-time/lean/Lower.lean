import Routes

open List
namespace MonoStack

theorem interior_head {x a b : ℤ} {p : Word} (ha : a ∈ p) (hb : b ∈ p)
    (lo : a < x) (hi : x < b) : ¬Mono (x::p) := by
  intro hm
  rcases mono_cons hm with h|h
  · exact not_lt_of_gt lo (h a ha)
  · exact not_lt_of_gt hi (h b hb)

theorem not_three {a b c : ℤ} {s : Word} (ab : a < b) (bc : b < c) :
    ¬Mono (a::s++[c,b]) := by
  intro h
  rcases h with h|h
  · exact not_lt_of_gt bc ((pairwise_cons.mp (pairwise_append.mp h).2.1).1 b (by simp))
  · rw [cons_append] at h
    exact not_lt_of_gt ab ((pairwise_cons.mp h).1 b (by simp))

theorem not_four {d c b : ℤ} {s : Word} (ne : s ≠ []) (hi : Large c s)
    (cd : c < d) : ¬Mono (d::s.reverse++[c,b]) := by
  intro h
  rcases h with h|h
  · rw [cons_append] at h
    exact not_lt_of_gt cd ((pairwise_cons.mp h).1 c (by simp))
  · obtain ⟨z,hz⟩ := exists_mem_of_ne_nil s ne
    exact not_lt_of_gt (hi z hz) ((pairwise_append.mp h).2.2 z (by simp [hz]) c (by simp))

theorem slow_cycle {s : Word} {a b c d : ℤ} {k : ℕ}
    (hs : Asc s) (ne : s ≠ []) (lo : Small b s) (hi : Large c s)
    (ab : a < b) (bc : b < c) (cd : c < d) (h : Slow (s++[b,c]) k) :
    Slow (b::s++[c,a,d]) (k+4) := by
  have n : 2 ≤ (s++[b,c]).length := by simp
  have h4 : Slow (d::s.reverse++[c,b]) (k+1) := by
    apply slow_twin (not_four ne hi cd) _ h
    rw [route4 hs hi bc cd]
    have ht : Twin d c (s++[b,c,d]) (s++[b,c]) := by
      simpa using Twin.after (x:=d) (u:=s++[b]) (y:=c)
        (large_append.mpr ⟨hi,by simpa [Large]⟩)
    exact twin_iter ht cd n
  have h3 : Slow (a::s++[d,b,c]) (k+2) := by
    have hm : ¬Mono (a::s++[d,b,c]) := by
      intro m
      have e : (a::s++[d,b,c]) = (a::s++[d,b])++[c] := by simp
      rw [e] at m
      exact not_three ab (lt_trans bc cd)
        (m.imp (fun z => (pairwise_append.mp z).1) (fun z => (pairwise_append.mp z).1))
    apply slow_twin hm _ h4
    rw [route3 hs lo hi ab bc cd]
    have hx : Small b (d::s.reverse++[c]) := by
      simp [Small,lt_trans bc cd]
      grind [Small]
    apply equiv_neg.mp
    have ht : Twin (-a) (-b) (neg (d::s.reverse++[c,b,a])) (neg (d::s.reverse++[c,b])) := by
      simpa using Twin.after (x:= -a) _ (large_neg.mpr hx)
    exact twin_iter ht (by omega) (by simp)
  have h2 : Slow (c::s.reverse++[a,d,b]) (k+3) := by
    rw [cons_append]
    apply slow_step (interior_head (a:=a) (b:=d) (by simp) (by simp) (lt_trans ab bc) cd)
    rw [←cons_append]
    rwa [route2 hs lo hi ab bc cd]
  rw [cons_append]
  apply slow_step (interior_head (a:=a) (b:=c) (by simp) (by simp) ab bc)
  rw [←cons_append]
  rwa [route1 hs lo hi ab bc cd]

theorem slow_start {a b c : ℤ} (ab : a < b) (bc : b < c) : Slow [b,a,c] 2 := by
  apply slow_step (interior_head (a:=a) (b:=c) (by simp) (by simp) ab bc)
  rw [t_cons,run_change ab bc]
  apply slow_step (not_three (s:=[]) ab bc)
  change Slow (t [a,c,b]) 0
  rw [t_cons,push (show Fits c [a] by trivial),pop (show ¬ Fits b [c,a] by simp only [Fits]; omega),
    push (show Fits b [a] by trivial),run_empty]
  have hm : Desc [c,b,a] := by simp [Desc]; omega
  exact ⟨time_zero (.inr hm),hm⟩

theorem split_mid {s : Word} (h : Asc s) (l : 3 ≤ s.length) :
    ∃ b u c, s = b::u++[c] ∧ Asc u ∧ Small b u ∧ Large c u ∧ b < c ∧ u ≠ [] := by
  obtain ⟨b,v,rfl⟩ := exists_cons_of_ne_nil (show s ≠ [] by intro e; simp [e] at l)
  obtain ⟨u,c,e⟩ := (eq_nil_or_concat v).resolve_left (by intro e; simp [e] at l)
  rw [concat_eq_append] at e
  subst v
  obtain ⟨lo,hu⟩ := pairwise_cons.mp h
  obtain ⟨hs,_,hi⟩ := pairwise_append.mp hu
  refine ⟨b,u,c,rfl,hs,fun _ hm => lo _ (mem_append_left _ hm),
    fun _ hm => hi _ hm c (by simp),lo c (by simp),?_⟩
  intro he
  simp [he] at l

theorem slow_odd {a d : ℤ} {s : Word} (hs : Asc s) (lo : Small a s)
    (hi : Large d s) (len : s.length % 2 = 1) :
    Slow (s++[a,d]) (2*s.length) := by
  by_cases n : 3 ≤ s.length
  · obtain ⟨b,u,c,rfl,hu,hb,hc,bc,ne⟩ := split_mid hs n
    have ab := lo b (by simp)
    have cd := hi c (by simp)
    have l : u.length % 2 = 1 := by simp at len; omega
    have eq : 2*(b::u++[c]).length = 2*u.length+4 := by simp; omega
    rw [eq,append_assoc]
    exact slow_cycle hu ne hb hc ab bc cd (slow_odd hu hb hc l)
  · match s with
    | [] => simp at len
    | b::s =>
      have e : s = [] := by
        rw [length_cons] at len n
        exact length_eq_zero_iff.mp (by omega)
      subst s
      exact slow_start (lo _ (by simp)) (hi _ (by simp))
termination_by s.length
decreasing_by simp_all only [length_append,length_cons,length_nil]; omega

theorem even_path {a c d : ℤ} {s : Word} (hs : Asc s) (hi : Large c s)
    (ac : a < c) (cd : c < d) : run [d] (s++[c,a]) = s++[a,c,d] := by
  induction s with
  | nil => exact run_down cd ac
  | cons x s ih =>
    obtain ⟨xf,hs⟩ := pairwise_cons.mp hs
    obtain ⟨xc,hi⟩ := large_cons.mp hi
    have e : run (x::[d]) (s++[c,a]) = x::run [d] (s++[c,a]) := by
      cases s with
      | nil => exact pop (by simp only [Fits]; omega)
      | cons y s =>
        have := xf y (by simp)
        exact pop (by simp only [Fits]; omega)
    rw [cons_append,push (show Fits x [d] by trivial),e,ih hs hi,cons_append]

theorem slow_even {a c d : ℤ} {s : Word} (hs : Asc s) (lo : Small a s)
    (hi : Large c s) (ac : a < c) (cd : c < d) (len : s.length % 2 = 1) :
    Slow (d::s++[c,a]) (2*s.length+1) := by
  have hm : ¬ Mono (d::s++[c,a]) := by
    rintro (ha|hd)
    · exact not_lt_of_gt cd ((pairwise_append.mp ha).2.2 d (by simp) c (by simp))
    · obtain ⟨b,hb⟩ := exists_mem_of_ne_nil s (by intro he; simp [he] at len)
      exact not_lt_of_gt (hi b hb)
        ((pairwise_append.mp hd).2.2 b (by simp [hb]) c (by simp))
  apply slow_twin hm _ (slow_odd hs lo hi len)
  rw [cons_append,t_cons,even_path hs hi ac cd]
  have ht : Twin d c (s++[a,c,d]) (s++[a,c]) := by
    simpa using Twin.after (x:=d) (u:=s++[a]) (y:=c)
      (large_append.mpr ⟨hi,by simpa [Large]⟩)
  exact twin_iter ht cd (by simp)

theorem lower_exists {p : Word} (hp : Asc p) (n : 3 ≤ p.length) :
    ∃ w, w ~ p ∧ Slow w (limit p.length - 1) := by
  obtain ⟨a,s,d,rfl,hs,lo,hi,ad,ne⟩ := split_mid hp n
  by_cases h : s.length % 2 = 1
  · have le : limit (a::s++[d]).length - 1 = 2*s.length := by
      simp only [limit,length_append,length_cons,length_nil]
      split <;> omega
    rw [le]
    exact ⟨s++[a,d],perm_middle,slow_odd hs lo hi h⟩
  · obtain ⟨v,c,e⟩ := (eq_nil_or_concat s).resolve_left ne
    rw [concat_eq_append] at e
    subst s
    have h' : v.length % 2 = 1 := by simp at h; omega
    have le : limit (a::(v++[c])++[d]).length - 1 = 2*v.length+1 := by
      simp only [limit,length_append,length_cons,length_nil]
      split <;> omega
    rw [le]
    have he : Large c v := fun x hx => (pairwise_append.mp hs).2.2 x hx c (by simp)
    refine ⟨d::v++[c,a],?_,slow_even (pairwise_append.mp hs).1 (small_append.mp lo).1
      he (lo _ (by simp)) (hi _ (by simp)) h'⟩
    rw [cons_append,show v++[c,a] = (v++[c])++[a] by simp]
    have hlast (l : Word) (b : ℤ) : l++[b] ~ b::l := by simp
    exact ((hlast (v++[c]) a).cons d).trans (hlast (a::(v++[c])) d).symm

end MonoStack
