import Certificate

namespace Overlap

theorem row_true {w : Word} (hf : Free w) (hlen : w.length = 24) : row w = true := by
  have hs := List.all_eq_true.mp certificate _ (appears (free_drop hf 18) (by simp [hlen]))
  have ht : (w.take 18).length = 18 := by simp [hlen]
  have hs' : scan row (w.take 18).length (w.drop 18) = true := by rwa [ht]
  have h := scan_spec (u := w.take 18) (v := w.drop 18)
    (by rw [List.take_append_drop];exact hf) hs'
  rwa [List.take_append_drop] at h

theorem no_middle {u v : Word} (h : Free (u ++ v)) (a : Bool)
    (hu : 5 ≤ u.length) (hv : 5 ≤ v.length) : ¬ Free (u ++ a::v) := by
  intro hf
  let x := u.drop (u.length - 5)
  let y := v.take 5
  have lx : x.length = 5 := by simp [x];omega
  have ly : y.length = 5 := by simp [y,hv]
  have sub (z : Word) : List.IsInfix (x ++ z ++ y) (u ++ z ++ v) := by
    refine ⟨u.take (u.length-5),v.drop 5,?_⟩
    simp [x,y,← List.append_assoc]
    rw [List.append_assoc,List.take_append_drop]
  have hxy : Free (x ++ y) := subfree h (by simpa using sub [])
  have hmid : Free (x ++ a::y) := subfree hf (by simpa using sub [a])
  have valid := List.all_eq_true.mp interior_certificate (x ++ y)
    (appears hxy (by simp [lx,ly]))
  have result := List.all_eq_true.mp valid a (by cases a <;> simp)
  have hi : ins (x ++ y) 5 a = x ++ a::y := by rw [← lx];exact insert_at a
  rw [hi,starts_of_free hmid] at result
  contradiction

theorem near_end {w : Word} {p : ℕ} {a : Bool} (h : Free w) (hf : Free (ins w p a)) :
    p < 5 ∨ w.length - p < 5 := by
  by_contra! hh
  exact no_middle (u := w.take p) (v := w.drop p) (by simpa using h) a
    (by simp;omega) (by simp;omega) hf

def front (w : Word) := rank (w.take 24)

theorem front_le {w : Word} (h : Free w) (hl : 24 ≤ w.length) : front w ≤ 32 := by
  have test := row_true (free_take h 24) (by simp [hl])
  rw [row,Bool.and_eq_true] at test
  exact of_decide_eq_true test.1

theorem front_down {w : Word} {p : ℕ} {a : Bool} (h : Free w)
    (hl : 24 ≤ w.length) (hp : p < 5) (hf : Free (ins w p a))
    (choose : p = 0 → a = true → ¬ Free (ins w p false)) :
    front (ins w p a) < front w := by
  have test := row_true (free_take h 24) (by simp [hl])
  rw [row,Bool.and_eq_true] at test
  have good := List.all_eq_true.mp test.2 p (List.mem_range.mpr hp)
  have g := List.all_eq_true.mp good a (by cases a <;> simp)
  have sub := insert_prefix_free hf (by omega) hl
  simp only [rule,starts_of_free sub,Bool.not_true,Bool.false_or,
    Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at g
  rcases g with lt|⟨⟨rfl,rfl⟩,f⟩
  · unfold front
    rwa [insert_front _ (by omega)]
  exact (choose rfl rfl (by rw [ins_zero]; exact forced_free h f)).elim

end Overlap
