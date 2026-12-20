import Cover

namespace Roman

open SimpleGraph
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V}

structure Parts (G : SimpleGraph V) where
  conn : G.Connected
  size : 3 ≤ Fintype.card V
  home : V → V
  leaf : ∀ v, G.degree v=1 → G.Adj v (home v)
  center : ∀ v, G.degree v ≠ 1 → home v=v

theorem partsExist (c : G.Connected) (n : 3 ≤ Fintype.card V) : Nonempty (Parts G) := by
  have t (v : V) : ∃ y, (G.degree v=1 → G.Adj v y) ∧ (G.degree v ≠ 1 → y=v) := by
    by_cases e : G.degree v=1
    · obtain ⟨w,a⟩ := (G.degree_pos_iff_exists_adj v).mp (by omega)
      exact ⟨w,fun _ => a,fun h => (h e).elim⟩
    exact ⟨v,fun h => (e h).elim,fun _ => rfl⟩
  choose f l m using t
  exact ⟨c,n,f,l,m⟩

namespace Parts

variable (P : Parts G) {x y : V}

noncomputable def group (x : V) := Finset.univ.filter (fun v => P.home v=x)
noncomputable def k (x : V) := (P.group x).card
noncomputable def price (x : V) := if P.k x=1 then 2 else 1

theorem small (x : V) : P.price x ≤ 2 := by simp [price]; split <;> decide

theorem member : y ∈ P.group x ↔ P.home y=x := by simp [group]

theorem heavy (v : V) : 2 ≤ G.degree (P.home v) := by
  by_cases h : G.degree v=1
  · exact leafAdj P.conn P.size (P.leaf _ h) h
  rw [P.center _ h]
  have := posDegree P.conn (P.size.trans' (by decide)) v
  omega

theorem empty (h : G.degree x=1) : P.group x=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro y p
  have := P.heavy y
  rw [P.member.mp p] at this
  omega

theorem fixed (h : G.degree x ≠ 1) : x ∈ P.group x := P.member.mpr (P.center _ h)

theorem more (h : G.degree x=1) : 2 ≤ P.k (P.home x) := by
  have d := P.heavy x
  exact Finset.one_lt_card.mpr
    ⟨x,P.member.mpr rfl,P.home x,P.fixed (by omega),(P.leaf x h).ne⟩

theorem rests (m : y ∈ (P.group x).erase x) : G.degree y=1 := by
  obtain ⟨e,t⟩ := Finset.mem_erase.mp m
  by_contra q
  exact e ((P.center _ q).symm.trans (P.member.mp t))

theorem partition (f : V → ℕ) :
    ∑ x, ∑ y ∈ P.group x, f y=∑ y, f y := by
  simp only [group,Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

theorem total : ∑ x, P.k x=Fintype.card V := by
  simpa [k] using P.partition (fun _ => 1)

end Parts
end Roman
