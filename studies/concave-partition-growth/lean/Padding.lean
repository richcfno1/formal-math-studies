import Bands

noncomputable section
namespace ConeCount
open Finset


variable {n s : ℕ} {e f : Edge} {l t : Chain}

theorem Good.nodup (u : Good l) : l.Nodup :=
  u.2.imp (fun h a => by rw [a] at h; exact lt_irrefl _ h)

theorem Good.set_inj (u : Good l) (v : Good t) (h : l.toFinset = t.toFinset) : l = t := by
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ a b => (a.not_ge b.le).elim) u.2 v.2 ?_
  exact (List.perm_ext_iff_of_nodup u.nodup v.nodup).mpr (by
    intro x; rw [← List.mem_toFinset,h,List.mem_toFinset])

theorem ordered {S : Finset Edge} (h : S ⊆ pool s) :
    ∃ l : Chain, Good l ∧ l.toFinset = S := by
  let R (a b : Edge) := slope b ≤ slope a
  let : Std.Total R := ⟨fun a b => le_total (slope b) (slope a)⟩
  let : IsTrans Edge R := ⟨fun _ _ _ a b => le_trans b a⟩
  let : DecidableRel R := fun a b => inferInstanceAs (Decidable (slope b ≤ slope a))
  let l := S.toList.insertionSort R
  have p := List.perm_insertionSort R S.toList
  have a (e : Edge) : e ∈ l ↔ e ∈ S := p.mem_iff.trans mem_toList
  have b (e : Edge) (he : e ∈ l) := pool_good (h ((a e).mp he))
  have d : l.Nodup := p.nodup_iff.mpr (nodup_toList S)
  refine ⟨l,⟨fun e he => (b e he).1,?_⟩,by ext e; rw [List.mem_toFinset,a]⟩
  have q := List.pairwise_and_iff.mpr (And.intro (List.pairwise_insertionSort R S.toList)
    (show l.Pairwise (· ≠ ·) from d))
  refine q.imp_of_mem ?_
  intro e f u v w
  exact lt_of_le_of_ne w.1 (fun eq => w.2 (primitive_unique (b e u).1 (b f v).1
    (b e u).2 (b f v).2 eq.symm))

theorem tail_cross (g : Good (e::t)) :
    ∑ f ∈ t.toFinset, cross e f = e.1 * height t := by
  induction t with
  | nil => simp [height]
  | cons f t ih =>
    have u := (good_cons.mp g).2.1
    have v := List.forall_mem_cons.mp (good_cons.mp g).2.2
    have w := (slope_lt (good_cons.mp g).1 (good_cons.mp u).1).mp v.1
    have a : Good (e::t) := good_cons.mpr
      ⟨(good_cons.mp g).1,(good_cons.mp u).2.1,v.2⟩
    have d : f ∉ t.toFinset := by
      simpa only [List.mem_toFinset] using (List.nodup_cons.mp u.nodup).1
    rw [height,List.toFinset_cons,sum_insert d,ih a,mul_add,cross,
      min_eq_left (by rw [mul_comm e.1]; exact w.le)]

theorem cheap (g : Good l) (h : l.toFinset ⊆ pool s) :
    energy 0 l ≤ l.toFinset.card * (4*16^s*16^s) := by
  induction l with
  | nil => simp [energy]
  | cons e t ih =>
    have u := (good_cons.mp g).2.1
    have b : e ∈ pool s := h (by simp)
    have a : t.toFinset ⊆ pool s := by rw [List.toFinset_cons] at h; exact (insert_subset_iff.mp h).2
    have v := (sum_le_sum_of_subset (f := cross e) h).trans (row_bound b)
    have d : e ∉ t.toFinset := by
      simpa only [List.mem_toFinset] using (List.nodup_cons.mp g.nodup).1
    rw [List.toFinset_cons,sum_insert d,tail_cross g,cross,mul_comm e.2,min_self] at v
    rw [energy,zero_add,energy_shift e.1,List.toFinset_cons,card_insert_of_notMem d,Nat.succ_mul]
    have := ih u a
    omega

def cap (s : ℕ) : ℕ := 16*(s+1)*(16^s)^3

theorem light (g : Good l) (h : l.toFinset ⊆ pool s) : 4*mass l ≤ cap s := by
  have u := ((comparison g).1.trans (cheap g h)).trans
    (Nat.mul_le_mul_right _ ((card_le_card h).trans (pool_size s).2))
  exact (Nat.mul_le_mul_left 4 u).trans (by unfold cap; exact le_of_eq (by ring))

theorem padded (g : Good l) (a : 0 < n) (b : 4*mass l ≤ n) :
    ∃ e : Edge, Good (e::l) ∧ mass (e::l) = n := by
  let y := n - mass l - height l
  have u := height_le g
  have v : height l < y := by unfold y; omega
  have w : Valid (1,y) := ⟨Nat.one_pos,by omega⟩
  refine ⟨(1,y),good_cons.mpr ⟨w,g,?_⟩,?_⟩
  · intro f hf
    rw [slope_lt w (g.1 f hf)]
    change f.2*1 < y*f.1
    rw [mul_one]
    exact ((edge_le hf).2.trans_lt v).trans_le (Nat.le_mul_of_pos_right _ (g.1 _ hf).1)
  rw [mass_cons]
  simp [rise,y]
  omega

theorem many (h : cap s ≤ n) : 2^(pool s).card ≤ count n := by
  have a : 0 < n := lt_of_lt_of_le (show 0 < cap s by unfold cap; positivity) h
  let D := (pool s).powerset
  have r (S : D) : ∃ l : Chain, Good l ∧ mass l = n ∧ l.tail.toFinset = S.1 := by
    have w : S.val ⊆ pool s := mem_powerset.mp S.2
    obtain ⟨t,g,c⟩ := ordered w
    obtain ⟨e,u,v⟩ := padded g a ((light g (c ▸ w : t.toFinset ⊆ pool s)).trans h)
    exact ⟨e::t,u,v,c⟩
  let L (S : D) := (r S).choose
  have d (S : D) : Good (L S) ∧ mass (L S) = n ∧ (L S).tail.toFinset = S.1 :=
    (r S).choose_spec
  have b (S : D) : width (L S) ≤ n := (width_le (d S).1).trans (d S).2.1.le
  let P (S : D) : Part n := ⟨path (L S),path_concave (d S).1,
    fun _ u => path_stop _ ((b S).trans u),(mass_eq (b S)).symm.trans (d S).2.1⟩
  have q : Function.Injective P := by
    intro S T e
    have z := faithful (d S).1 (d T).1 (congrArg Subtype.val e)
    apply Subtype.ext
    rw [← (d S).2.2,← (d T).2.2,z]
  have t := Nat.card_le_card_of_injective P q
  rw [Nat.card_eq_finsetCard,card_powerset] at t
  exact t

end ConeCount
