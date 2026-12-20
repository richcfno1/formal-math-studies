import Turning

open List
namespace MonoStack

theorem head_low {a : ℤ} {p q : Word} (e : t (a::p) = q++[a])
    (ha : Large a p) (d : (a::p).Nodup) (l : 2 ≤ p.length) (hq : Lead q) :
    ∃ b, First (t (a::p)) b ∧ ∀ x ∈ a::p, b ≤ x := by
  obtain ⟨⟨y,u,hu,hy⟩,_⟩ := contract_max e ha d l
  have pe := tail_perm e
  obtain ⟨b,v,rfl,he⟩ := hq
  have hm : b ∈ u ∧ y ∈ v := by
    cases u with
    | nil =>
      have := pe.length_eq
      simp [hu] at this
      omega
    | cons c u =>
      obtain ⟨eq,hv⟩ := cons.inj hu
      simp [eq,hv]
  have sy : Small b v :=
    he.resolve_right (fun hi => not_lt_of_gt (hi y hm.2) (hy b hm.1))
  refine ⟨b,⟨_,by rw [e,cons_append]⟩,?_⟩
  intro x hx
  rcases mem_cons.mp hx with rfl|hx
  · exact le_of_lt (ha _ (pe.mem_iff.mp (by simp)))
  · rcases mem_cons.mp (pe.mem_iff.mpr hx) with rfl|hx
    · exact le_rfl
    · exact le_of_lt (sy _ hx)

theorem tail_min {p : Word} {a z : ℤ} (ht : Tail p) (h : Last p z)
    (m : a ∈ p) (lt : z < a) : ∀ x ∈ p, z ≤ x := by
  obtain ⟨b,u,rfl,hb⟩ := ht
  have eb : z = b := last_uniq h ⟨_,rfl⟩
  subst b
  have ma : a ∈ u := (mem_append.mp m).resolve_right (by simp; omega)
  have low : Small z u :=
    hb.resolve_right fun hi => not_lt_of_gt lt (hi a ma)
  intro x hx
  rcases mem_append.mp hx with hm|hm
  · exact le_of_lt (low _ hm)
  · exact le_of_eq (mem_singleton.mp hm).symm

theorem obstruct_active_max {a : ℤ} {p q : Word} (e : t (a::p) = q++[a])
    (ha : Large a p) (d : (a::p).Nodup) (l : 2 ≤ p.length) (hq : Lead q)
    (ht : Tail (a::p)) : Mono (a::p) := by
  obtain ⟨b,hb,hlo⟩ := head_low e ha d l hq
  have ⟨z,u,hu,_⟩ := ht
  have lz : Last (a::p) z := ⟨_,hu⟩
  have mz := last_mem lz
  have zmin := tail_min ht lz (a:=a) (by simp)
    (ha _ (last_mem (last_cons lz (by intro he; simp [he] at l))))
  have mb : b ∈ a::p := (t_perm _).mem_iff.mp (by obtain ⟨w,h⟩ := hb; simp [h])
  have eq := le_antisymm (hlo z mz) (zmin b mb)
  subst b
  exact first_of_last d lz hb

theorem obstruct_passive_max {a : ℤ} {p q s : Word} (e : t (a::p) = q++[a])
    (ha : Large a p) (d : (a::p).Nodup) (l : 2 ≤ p.length) (hq : Lead q)
    (hs : t s = a::p) (ht : Tail s) (hn : ¬Mono s) : Mono q := by
  have ds := (t_perm s).nodup (hs.symm ▸ d)
  obtain ⟨b,hb,hlo⟩ := head_low e ha d l hq
  have ⟨z,u,hu,_⟩ := ht
  have lz : Last s z := ⟨_,hu⟩
  have pe : a::p ~ s := hs ▸ t_perm s
  have mz := pe.mem_iff.mpr (last_mem lz)
  have ne : z ≠ a := by
    rintro rfl
    exact hn (first_of_last ds lz ⟨_,hs⟩)
  have zmin := tail_min ht lz ((pe.mem_iff (a:=a)).mp (by simp))
    (ha _ ((mem_cons.mp mz).resolve_left ne))
  have mb : b ∈ a::p := (t_perm _).mem_iff.mp (by obtain ⟨w,h⟩ := hb; simp [h])
  have eq := le_antisymm (hlo z mz) (zmin b (pe.mem_iff.mp mb))
  subst b
  have hi : ∀ x ∈ a::p, x ≤ a := by
    intro x hx
    rcases mem_cons.mp hx with rfl|hx
    · exact le_rfl
    · exact le_of_lt (ha _ hx)
  have h := valley d ⟨_,rfl⟩ hi hlo (hs ▸ last_turn ds lz) hb
  rw [e] at h
  exact h.imp (fun z => (pairwise_append.mp z).1) (fun z => (pairwise_append.mp z).1)

theorem obstruct_active {a : ℤ} {p q : Word} (e : t (a::p) = q++[a])
    (ha : Endpt a p) (d : (a::p).Nodup) (l : 2 ≤ p.length) (hq : Lead q)
    (ht : Tail (a::p)) : Mono (a::p) := by
  rcases ha with lo|hi
  · have eq : t (-a::neg p) = neg q++[-a] := by rw [←neg_cons,t_neg,e]; simp
    exact mono_neg.mp (obstruct_active_max eq (large_neg.mpr lo) (nodup_neg.mpr d)
      (by simpa) (lead_flip hq) (tail_flip ht))
  · exact obstruct_active_max e hi d l hq ht

theorem obstruct_passive {a : ℤ} {p q s : Word} (e : t (a::p) = q++[a])
    (ha : Endpt a p) (d : (a::p).Nodup) (l : 2 ≤ p.length) (hq : Lead q)
    (hs : t s = a::p) (ht : Tail s) (hn : ¬Mono s) : Mono q := by
  rcases ha with lo|hi
  · have eq : t (-a::neg p) = neg q++[-a] := by rw [←neg_cons,t_neg,e]; simp
    exact mono_neg.mp (obstruct_passive_max eq (large_neg.mpr lo) (nodup_neg.mpr d)
      (by simpa) (lead_flip hq) (by rw [t_neg,hs]; rfl : t (neg s) = _)
      (tail_flip ht) (mt mono_neg.mp hn))
  · exact obstruct_passive_max e hi d l hq hs ht hn

end MonoStack
