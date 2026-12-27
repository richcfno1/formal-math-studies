import Grid

noncomputable section
namespace Memory
variable {ι : Type*}

namespace Grid

/-- An exact average over a common set of thresholds for finitely many arguments. -/
def mass (l u x : ℝ) :=
  (u-l) * (⌊x⌋:ℝ) + min u (Int.fract x) - min l (Int.fract x)

def inside (S : Finset ℝ) (l u : ℝ) :=
  S.filter fun x => l < Int.fract x ∧ Int.fract x < u

structure Rule (S : Finset ℝ) (l u : ℝ) where
  nodes : Finset ℝ
  wt : ℝ → ℝ
  right : u ∈ nodes
  live : ∀ t ∈ nodes, l < t ∧ t ≤ u ∧ 0 < wt t
  total : ∑ t ∈ nodes, wt t = u-l
  exactness : ∀ x ∈ S, ∑ t ∈ nodes, wt t * snap t x = mass l u x

variable {l u c : ℝ} {S : Finset ℝ}

def flat (hl : l < u) (h : inside S l u = ∅) : Rule S l u where
  nodes := {u}
  wt _ := u-l
  right := by simp
  live := by simp [hl]
  total := by simp
  exactness := by
    intro x hx
    have ho : ¬ (l < Int.fract x ∧ Int.fract x < u) :=
      fun he => by
        have hm : x ∈ inside S l u := Finset.mem_filter.mpr ⟨hx,he⟩
        rw [h] at hm
        exact Finset.notMem_empty x hm
    simp only [Finset.sum_singleton,mass,snap]
    split
    · rename_i ht
      rw [min_eq_left ht,min_eq_left (hl.le.trans ht)]
      ring
    · rename_i ht
      have he : Int.fract x ≤ l := le_of_not_gt fun h' => ho ⟨h',lt_of_not_ge ht⟩
      rw [min_eq_right he,min_eq_right (he.trans hl.le)]
      ring

def combine (A : Rule S l c) (B : Rule S c u) (t : ℝ) :=
  if t ≤ c then A.wt t else B.wt t

theorem disjoint (A : Rule S l c) (B : Rule S c u) : Disjoint A.nodes B.nodes :=
  Finset.disjoint_left.mpr fun t ha hb => (B.live t hb).1.not_ge (A.live t ha).2.1

theorem combine_sum (A : Rule S l c) (B : Rule S c u) (f : ℝ → ℝ) :
    ∑ t ∈ A.nodes ∪ B.nodes, combine A B t * f t =
      (∑ t ∈ A.nodes, A.wt t * f t) + ∑ t ∈ B.nodes, B.wt t * f t := by
  rw [Finset.sum_union (disjoint A B)]
  congr 1
  · exact Finset.sum_congr rfl fun t ht => by simp [combine,(A.live t ht).2.1]
  exact Finset.sum_congr rfl fun t ht => by simp [combine,(B.live t ht).1.not_ge]

def join (hl : l < c) (hu : c < u) (A : Rule S l c) (B : Rule S c u) : Rule S l u where
  nodes := A.nodes ∪ B.nodes
  wt := combine A B
  right := Finset.mem_union_right _ B.right
  live := by
    intro t ht
    rcases Finset.mem_union.mp ht with ha|hb
    · obtain ⟨h₁,h₂,h₃⟩ := A.live t ha
      exact ⟨h₁,h₂.trans hu.le,by simpa [combine,h₂] using h₃⟩
    obtain ⟨h₁,h₂,h₃⟩ := B.live t hb
    exact ⟨hl.trans h₁,h₂,by simpa [combine,h₁.not_ge] using h₃⟩
  total := by
    have h := combine_sum A B (fun _ => 1)
    simp only [mul_one,A.total,B.total] at h
    linarith
  exactness := by
    intro x hx
    rw [combine_sum A B (fun t => snap t x),A.exactness x hx,B.exactness x hx]
    unfold mass
    ring

theorem available (S : Finset ℝ) (hl : l < u) : Nonempty (Rule S l u) := by
  suffices ∀ n : ℕ, ∀ a b : ℝ, a < b → (inside S a b).card ≤ n → Nonempty (Rule S a b) from
    this _ l u hl le_rfl
  intro n
  induction n with
  | zero =>
    intro a b h hn
    exact ⟨flat h (Finset.card_eq_zero.mp (by omega))⟩
  | succ n ih =>
    intro a b h hn
    rcases (inside S a b).eq_empty_or_nonempty with he|⟨x,hx⟩
    · exact ⟨flat h he⟩
    obtain ⟨_,ha,hb⟩ := Finset.mem_filter.mp hx
    have h₁ : inside S a (Int.fract x) ⊂ inside S a b := by
      constructor
      · intro y hy
        obtain ⟨hy,h₁,h₂⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨hy,h₁,h₂.trans hb⟩
      exact fun he => lt_irrefl _ (Finset.mem_filter.mp (he hx)).2.2
    have h₂ : inside S (Int.fract x) b ⊂ inside S a b := by
      constructor
      · intro y hy
        obtain ⟨hy,h₁,h₂⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨hy,ha.trans h₁,h₂⟩
      exact fun he => lt_irrefl _ (Finset.mem_filter.mp (he hx)).2.1
    obtain ⟨A⟩ := ih _ _ ha (Nat.le_of_lt_succ ((Finset.card_lt_card h₁).trans_le hn))
    obtain ⟨B⟩ := ih _ _ hb (Nat.le_of_lt_succ ((Finset.card_lt_card h₂).trans_le hn))
    exact ⟨join ha hb A B⟩

theorem prescribed (S : Finset ℝ) (ht : 0 < c) (hc : c ≤ 1) :
    ∃ A : Rule S 0 1, c ∈ A.nodes := by
  rcases hc.eq_or_lt with e|h
  · subst c
    obtain ⟨A⟩ := available S zero_lt_one
    exact ⟨A,A.right⟩
  obtain ⟨A⟩ := available S ht
  obtain ⟨B⟩ := available S h
  exact ⟨join ht h A B,Finset.mem_union_left _ A.right⟩

theorem moment (A : Rule S 0 1) {x : ℝ} (h : x ∈ S) :
    ∑ t ∈ A.nodes, A.wt t * snap t x = x := by
  rw [A.exactness x h,mass,min_eq_right (Int.fract_lt_one x).le,
    min_eq_left (Int.fract_nonneg x),sub_zero,sub_zero,one_mul,Int.floor_add_fract]

end Grid
end Memory
