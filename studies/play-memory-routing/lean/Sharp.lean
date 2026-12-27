import Boundary

noncomputable section
namespace Memory
variable {ι : Type*}

namespace Witness

variable {n : ℕ}

def ladder (n : ℕ) : Bank (Fin n) where
  r i := (i.val:ℝ)
  pos _ := Nat.cast_nonneg _

def zig (i : Fin n) : ℝ := if i.val % 2 = 0 then 1/2 else -(1/2)

theorem compatible (n : ℕ) : (ladder n).regular zig := by
  intro i j
  by_cases he : i = j
  · subst j; simp
  have h : 1 ≤ |(ladder n).r i - (ladder n).r j| := by
    change (1:ℝ) ≤ |(i.val:ℝ) - j.val|
    have hn : i.val ≠ j.val := fun h => he (Fin.ext h)
    rcases lt_or_gt_of_ne hn with h|h
    · have hc : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast h
      linarith [neg_le_abs ((i.val:ℝ)-j.val)]
    have hc : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast h
    linarith [le_abs_self ((i.val:ℝ)-j.val)]
  apply le_trans _ h
  unfold zig
  split <;> split <;> norm_num

def exactTube (n : ℕ) : (ladder n).Tube :=
  ⟨zig,zig,le_rfl,compatible n,compatible n⟩

def behind (q : Fin n → ℝ) (i : Fin n) :=
  (0 < zig i ∧ q i < zig i) ∨ (zig i < 0 ∧ zig i < q i)

theorem previous {i j : Fin n} (hij : i.val = j.val+1) :
    zig j = -zig i ∧ (ladder n).r i = (ladder n).r j + 1 := by
  constructor
  · unfold zig
    split <;> split <;> first | norm_num; done | omega
  change (i.val:ℝ) = j.val + 1
  rw [hij]
  push_cast
  rfl

theorem peel {q : Fin n → ℝ} {i : Fin n} {w : List ℝ}
    (hq : behind q i) (hw : (ladder n).run q w = zig) :
    ∃ (p : Fin n → ℝ) (v : List ℝ), v.length < w.length ∧ (ladder n).run p v = zig ∧
      ∀ j : Fin n, i.val = j.val + 1 → behind p j := by
  let R := ladder n
  let T := exactTube n
  have ht : T.done (R.run q w) := by rw [hw]; exact ⟨le_rfl,le_rfl⟩
  rcases hq with ⟨hi,h⟩|⟨hi,h⟩
  · obtain ⟨u,a,v,rfl,he⟩ := T.force_up (i := i) h ht
    rw [Bank.append,Bank.cons] at hw
    refine ⟨_,v,by simp; omega,hw,?_⟩
    intro j hij
    obtain ⟨hz,hr⟩ := previous hij
    change zig i + (ladder n).r i ≤ a at he
    right
    constructor
    · linarith
    linarith only [hi,he,hr,hz,((ladder n).seat ((ladder n).run q u) a j).1]
  · obtain ⟨u,a,v,rfl,he⟩ := T.force_down (i := i) h ht
    rw [Bank.append,Bank.cons] at hw
    refine ⟨_,v,by simp; omega,hw,?_⟩
    intro j hij
    obtain ⟨hz,hr⟩ := previous hij
    change a ≤ zig i - (ladder n).r i at he
    left
    constructor
    · linarith
    linarith only [hi,he,hr,hz,((ladder n).seat ((ladder n).run q u) a j).2]

theorem steps (k : ℕ) {i : Fin n} (hi : i.val = k) {q : Fin n → ℝ} {w : List ℝ}
    (hq : behind q i) (hw : (ladder n).run q w = zig) : k < w.length := by
  induction k generalizing q i w with
  | zero =>
    obtain ⟨_,v,hv,_⟩ := peel hq hw
    omega
  | succ k ih =>
    obtain ⟨p,v,hv,he,hp⟩ := peel hq hw
    let j : Fin n := ⟨k,by omega⟩
    exact lt_of_le_of_lt (ih (i := j) rfl (hp j hi) he) hv

theorem sharp_count (n : ℕ) :
    (∃ w, w.length = n ∧ (ladder n).run 0 w = zig) ∧
      ∀ v, (ladder n).run 0 v = zig → n ≤ v.length := by
  have lower : ∀ v, (ladder n).run 0 v = zig → n ≤ v.length := by
    intro v hv
    cases n with
    | zero => omega
    | succ k =>
      have h : behind 0 (Fin.last k) := by
        simp only [behind,zig,Pi.zero_apply]
        split <;> norm_num
      exact steps k rfl h hv
  have h0 : (ladder n).regular 0 := by intro i j; simp
  obtain ⟨w,hw,hn⟩ := (exactTube n).produce h0
  have hh := (exactTube n).writes hw
  have he : (ladder n).run 0 w = zig := le_antisymm hh.2 hh.1
  rw [Fintype.card_fin] at hn
  exact ⟨⟨w,le_antisymm hn (lower w he),he⟩,lower⟩

end Witness
end Memory
