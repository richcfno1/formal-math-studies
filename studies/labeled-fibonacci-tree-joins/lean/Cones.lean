import Band

namespace FibTrees
noncomputable section
open scoped goldenRatio
open Real
variable {p q x y z : Point} {d : Bool}

theorem prefix_cancel (u v w : List Bool) :
    (u++v).IsPrefix (u++w) ↔ v.IsPrefix w := by
  induction u with
  | nil => rfl
  | cons d u h => simp only [List.cons_append,List.prefix_cons_inj,h]

theorem tail_prefix {m n : ℕ} (h : (tailCode m).IsPrefix (tailCode n)) : m=n := by
  have e := h.length_le
  simp only [tailCode,List.length_append,List.length_replicate,List.length_cons,List.length_nil] at e
  by_contra ne
  have a : 2*m < (List.replicate (2*n) false).length := by rw [List.length_replicate];omega
  have b : (List.replicate (2*m) false).length ≤ 2*m := by rw [List.length_replicate]
  have k := h.getElem (i:=2*m) (by simp [tailCode])
  unfold tailCode at k
  rw [List.getElem_append_right b,List.getElem_append_left a,List.getElem_replicate] at k
  simp at k

theorem gate_chain (h : Band x) {m n : ℕ} :
    Sub (gate x m) (gate x n) ↔ m=n := by
  obtain ⟨v,hv⟩ := (coding _).mp (stem_inside h)
  rw [gate_code hv.symm,gate_code hv.symm,sub_prefix,prefix_cancel]
  exact ⟨tail_prefix,by rintro rfl;exact List.prefix_refl _⟩

theorem gate_injective (h : Band x) : Function.Injective (gate x) := by
  intro m n e
  exact (gate_chain h).mp (by rw [e];exact sub_refl _)

theorem from_inside (hp : Inside p) : Sub O p ∧ Sub E p := by
  simp only [correspondence]
  have a : Path O pivot := step pivot false
  have b : Path E pivot := step pivot true
  exact ⟨trans a (toward p hp),trans b (toward p hp)⟩

theorem gate_inside (h : Band x) (n : ℕ) : Inside (gate x n) :=
  (entrance (rail_band h n)).1

theorem joint (h : Band x) (n : ℕ) : Common O x (gate x n) :=
  ⟨(from_inside (gate_inside h n)).1,(correspondence _ _).mpr (path_gate x n)⟩

theorem common_gate (h : Band x) (hp : Common O x p) : ∃ n, Sub (gate x n) p := by
  obtain ⟨a,b⟩ := hp
  rw [correspondence] at a b
  rcases dichotomy b with ⟨n,rfl⟩|⟨n,t⟩
  · have v := (rail_band h n).2
    have e := left_bound a v.le
    rw [val_o] at e
    exact (v.not_ge e).elim
  · exact ⟨n,(correspondence _ _).mpr t⟩

theorem disjoint (h : Band x) {m n : ℕ} (a : Sub (gate x m) p)
    (b : Sub (gate x n) p) : m=n := by
  have e := (compare_iff (gate_inside h m) (gate_inside h n)).mp ⟨p,a,b⟩
  rw [gate_chain h,gate_chain h] at e
  exact e.elim id Eq.symm

theorem description (h : Band x) (p : Point) :
    Common O x p ↔ ∃! n, Sub (gate x n) p := by
  constructor
  · intro hp
    obtain ⟨n,t⟩ := common_gate h hp
    exact ⟨n,t,fun _ b => disjoint h b t⟩
  · rintro ⟨n,t,_⟩
    exact ⟨sub_trans (joint h n).1 t,sub_trans (joint h n).2 t⟩

theorem minimal_gate (h : Band x) (n : ℕ) : Minimal O x (gate x n) := by
  refine ⟨joint h n,?_⟩
  intro p a b
  obtain ⟨m,t⟩ := common_gate h a
  obtain rfl := (gate_chain h).mp (sub_trans t b)
  exact sub_anti b t

theorem all_minimal (h : Band x) : {p | Minimal O x p} = Set.range (gate x) := by
  ext p
  constructor
  · intro a
    obtain ⟨f,g⟩ := (show Minimal O x p from a)
    obtain ⟨n,t⟩ := common_gate h f
    exact ⟨n,g _ (joint h n) t⟩
  · rintro ⟨n,rfl⟩
    exact minimal_gate h n

theorem many_minima (h : Band x) : Set.Infinite {p | Minimal O x p} := by
  rw [all_minimal h]
  exact Set.infinite_range_of_injective (gate_injective h)

theorem no_least (h : Band x) : ¬ ∃ p, Least O x p := by
  rintro ⟨p,a,b⟩
  have e (n : ℕ) := (minimal_gate h n).2 p a (b _ (joint h n))
  exact Nat.zero_ne_one (gate_injective h ((e 0).symm.trans (e 1)))

theorem witness : Band (-1,0) := by
  simp only [Band,val,Int.cast_neg,Int.cast_one,Int.cast_zero,zero_mul,add_zero]
  constructor <;> linarith [small]

end
end FibTrees
