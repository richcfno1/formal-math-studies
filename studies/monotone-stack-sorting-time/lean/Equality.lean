import Obstructions

open List
namespace MonoStack

/-- Necessary conditions for reaching the full potential bound. -/
def Sharp (p : Word) :=
  (p.length % 2 = 0 → countR p = 3 ∧ Lead p ∧ Tail p) ∧
  (p.length % 2 = 1 → countR p ≤ 4 ∧
    (Tail p → countR p = 2) ∧
    (countR p = 4 → ∀ s, t s = p → Tail s → Mono s))

def Solved (p : Word) :=
  ∃ k, Time p k ∧ k+2 ≤ fuel p ∧ (k+2 = fuel p → 3 ≤ p.length → Sharp p)

theorem passive_tail {a : ℤ} {p : Word} (ha : ¬Endpt a p) : ¬Tail (t (a::p)) := by
  rintro ⟨b,u,eq,hb⟩
  have : b = a := last_uniq ⟨u,eq⟩ (t_last ⟨_,rfl⟩)
  subst b
  have hm := tail_perm eq
  exact ha (hb.imp (fun h x hx => h _ (hm.mem_iff.mpr hx))
    (fun h x hx => h _ (hm.mem_iff.mpr hx)))

theorem passive_sharp {a : ℤ} {p : Word} (ha : ¬ Endpt a p)
    (d : (a::p).Nodup) (h : Sharp (t (a::p))) (n : 3 ≤ (a::p).length) :
    Sharp (a::p) := by
  have hg := passive_gain d ha
  have hc := count_two d (by omega)
  constructor
  · intro even
    have ht := (h.1 (by rwa [t_length])).2.2
    exact False.elim (passive_tail ha ht)
  · intro odd
    obtain ⟨le,_,e⟩ := h.2 (by rwa [t_length])
    refine ⟨by omega,?_,by omega⟩
    intro ht
    by_contra ne
    exact ha (mono_cons (e (by omega) _ rfl ht))

theorem active_sharp {a : ℤ} {p q : Word} (d : (a::p).Nodup) (ha : Endpt a p)
    (hm : ¬Mono (a::p)) (l : 2 ≤ p.length) (e : t (a::p) = q++[a])
    (hq : Tail q) (hs : 3 ≤ q.length → Sharp q)
    (nc : countR (a::p) = countR q + 1)
    (nz : 3 ≤ q.length → ¬Mono q) :
    Sharp (a::p) := by
  have ll := (tail_perm e).length_eq
  have dn := ((tail_perm e).nodup_iff.mpr (nodup_cons.mp d).2)
  have cq := count_le q
  constructor
  · intro even
    rw [length_cons] at even
    have hq' := (((hs (by omega)).2 (by omega)).2.1 hq)
    refine ⟨by omega,⟨a,p,rfl,ha⟩,tail_prev d ha ?_ e hq'⟩
    simp only [length_cons]
    omega
  · intro odd
    rw [length_cons] at odd
    have lead : Lead q := by
      by_cases lq : 3 ≤ q.length
      · exact ((hs lq).1 (by omega)).2.1
      have mo := mono_length dn (by omega)
      cases q with
      | nil => simp at ll; omega
      | cons b q => exact ⟨b,q,rfl,mono_cons mo⟩
    have bound : countR q ≤ 3 := by
      by_cases lq : 3 ≤ q.length
      · exact le_of_eq ((hs lq).1 (by omega)).1
      omega
    refine ⟨by omega,fun ht => False.elim (hm (obstruct_active e ha d l lead ht)),?_⟩
    intro c s h ht
    by_contra ne
    exact nz (by omega) (obstruct_passive e ha d l lead h ht ne)

theorem fuel_ge (p : Word) : p.length ≤ fuel p := by
  have := count_le p
  unfold fuel
  omega

theorem active_solution {a : ℤ} {p : Word} (d : (a::p).Nodup)
    (hm : ¬Mono (a::p)) (l : 2 ≤ p.length) (ha : Endpt a p)
    (ih : ∀ q, fuel q < fuel (a::p) → q.Nodup → 2 ≤ q.length → Solved q) :
    Solved (a::p) := by
  obtain ⟨q,e⟩ := t_last (a:=a) (p:=a::p) ⟨_,rfl⟩
  obtain ⟨ht,htr⟩ := contract e ha d l
  have pe := tail_perm e
  have lq := pe.length_eq
  have hstep := count_step d
  rw [e] at hstep
  have hd := count_cut a q
  have le := count_le q
  have hfu : fuel q < fuel (a::p) := by unfold fuel; rw [length_cons]; omega
  obtain ⟨k,hk,hb,he⟩ := ih q hfu (pe.nodup_iff.mpr (nodup_cons.mp d).2) (by omega)
  refine ⟨k+1,time_step hm ((equiv_time htr k).mpr hk),by omega,?_⟩
  intro hk' _
  have eq : k+2 = fuel q := by omega
  have heq : countR (a::p) = countR q + 1 := by
    unfold fuel at hk' eq
    rw [length_cons] at hk'
    omega
  apply active_sharp d ha hm l e ht (he eq) heq
  intro n h
  have := time_unique hk (time_zero h)
  have := fuel_ge q
  omega

theorem solve {p : Word} (d : p.Nodup) (n : 2 ≤ p.length) : Solved p := by
  induction p using (measure fuel).wf.induction with
  | h p ih =>
    by_cases h : Mono p
    · have hge := fuel_ge p
      exact ⟨0,time_zero h,by omega,fun _ _ => by omega⟩
    have ln : 3 ≤ p.length := by
      by_contra e
      exact h (mono_length d (by omega))
    cases p with
    | nil => simp at n
    | cons a p =>
      by_cases he : Endpt a p
      · exact active_solution d h (by rw [length_cons] at ln; omega) he ih
      have g := passive_gain d he
      have hi := count_le (t (a::p))
      have hf : fuel (t (a::p)) < fuel (a::p) := by
        unfold fuel
        rw [t_length] at hi ⊢
        omega
      obtain ⟨k,hk,hb,hs⟩ := ih (t (a::p)) hf ((t_perm _).nodup_iff.mpr d)
        (by rwa [t_length])
      exact ⟨k+1,time_step h hk,by omega,
        fun eq l => passive_sharp he d (hs (by omega) (by rwa [t_length])) l⟩

def limit (n : ℕ) := if n % 2 = 0 then 2*n-4 else 2*n-3

theorem upper_mono {p : Word} (d : p.Nodup) (n : 3 ≤ p.length) :
    ∃ k, Time p k ∧ k+1 ≤ limit p.length := by
  obtain ⟨k,hk,hb,he⟩ := solve d (by omega)
  have h2 := count_two d (by omega)
  refine ⟨k,hk,?_⟩
  unfold limit
  split
  · rename_i even
    by_cases e : k+2 = fuel p
    · have := ((he e n).1 even).1
      unfold fuel at hb
      omega
    · unfold fuel at e hb
      omega
  · unfold fuel at hb
    omega

end MonoStack
