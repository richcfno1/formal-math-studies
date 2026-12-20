import Windows

noncomputable section
namespace Beatty
open scoped Classical

variable {a r t : ℝ} {x y z : ℤ} {n p : ℕ}


def Small (a : ℝ) (n p : ℕ) (x : ℤ) :=
  ∃ l : List ℤ, (∀ z ∈ l, InTail a n z) ∧ l.sum=x ∧ l.length≤p

/-- All large integers, even if they require p terms, have sparse representations. -/
theorem sharp_order (ha : 1≤a) (hp : 0<p) (hu : Upper a p) (hl : Lower a p)
    (d : ℤ) (hd : 0≤d) (n : ℕ) :
    (∃ B : ℤ, ∀ x, B≤x → Sparse a n p d x) ∧
    (∀ B : ℤ, ∃ x, B≤x ∧ Sparse a n p d x ∧ ¬Small a n (p-1) x) := by
  obtain ⟨C,_,hC⟩ := sparse_upper ha hp hu
  let b := p*coin a n+C+(p:ℤ)*(p-1)*d
  have hh : ∀ x, b≤x → Sparse a n p d x := hC d hd n
  refine ⟨⟨b,hh⟩,fun B => ?_⟩
  obtain ⟨W,_,hW⟩ := obstacle ha hl
  obtain ⟨x,hx,_,h⟩ := hW (max B b+W)
  refine ⟨x,by omega,hh x (by omega),?_⟩
  rintro ⟨l,hg,hs,hj⟩
  have := h n l hg hs
  omega

theorem compression (ha : 1≤a) (hp : 0<p) (hu : Upper a p) :
    ∃ N : ℕ, ∀ n≥N, ∀ x, Can a n x ↔ Small a n p x := by
  obtain ⟨C,_,hC⟩ := sparse_upper ha hp hu
  refine ⟨C.toNat,fun n hn x => ⟨?_,?_⟩⟩
  · rintro ⟨l,h,rfl⟩
    by_cases hj : l.length≤p
    · exact ⟨l,h,rfl,hj⟩
    have h1 : (p:ℤ)+1≤l.length := by omega
    have h2 : C≤coin a n := by have := coin_ge ha n;omega
    have h3 : 0≤coin a n := by have := coin_ge ha n;omega
    obtain ⟨l',h',he,hj,_⟩ := hC 0 le_rfl n l.sum
      (by linarith [sum_lower ha h,mul_le_mul_of_nonneg_right h1 h3])
    exact ⟨l',h',he,hj⟩
  rintro ⟨l,h,he,_⟩
  exact ⟨l,h,he⟩

theorem missing (ha : 1≤a) (hl : Lower a p) :
    ∃ C : ℤ, 0<C ∧ ∀ n, ∃ x, p*coin a n-C≤x ∧ x<p*coin a n ∧ ¬Can a n x := by
  obtain ⟨C,hC,ho⟩ := obstacle ha hl
  refine ⟨C,hC,fun n => ?_⟩
  obtain ⟨x,hx,hb,h⟩ := ho (p*coin a n)
  refine ⟨x,hx,hb,?_⟩
  rintro ⟨l,hg,hs⟩
  have hj : (p:ℤ)≤l.length := by exact_mod_cast h n l hg hs
  have hc : 0≤coin a n := by have := coin_ge ha n;omega
  linarith [sum_lower ha hg,mul_le_mul_of_nonneg_right hj hc]

/-- Any representation rule sandwiched between sparse sums and unrestricted sums. -/
def Rule (a : ℝ) (p : ℕ) (d : ℕ→ℤ) (P : ℕ→ℤ→Prop) :=
  ∀ n, 0≤d n ∧ ∀ x, (Sparse a n p (d n) x → P n x) ∧ (P n x → Can a n x)

def lastGap (P : ℕ→ℤ→Prop) (n : ℕ) := sSup {x : ℤ | ¬P n x}

theorem max_gap {P : ℤ→Prop} (h : ∃ x, ¬P x) (hu : ∃ b, ∀ x, b≤x → P x) :
    IsGreatest {x : ℤ | ¬P x} (sSup {x : ℤ | ¬P x}) := by
  obtain ⟨b,hb⟩ := hu
  obtain ⟨g,hg,hmax⟩ := Int.exists_greatest_of_bdd (P:=fun x => ¬P x)
    ⟨b,fun x h => le_of_not_gt (fun hx => h (hb x hx.le))⟩ h
  have hh : IsGreatest {x : ℤ | ¬P x} g := ⟨hg,fun x hx => hmax x hx⟩
  rw [hh.csSup_eq];exact hh

theorem rule_bounds (ha : 1≤a) (hp : 0<p) (hu : Upper a p) (hl : Lower a p) :
    ∃ C : ℤ, 0<C ∧ ∀ d P, Rule a p d P → ∀ n,
      IsGreatest {x : ℤ | ¬P n x} (lastGap P n) ∧
      p*coin a n-C≤lastGap P n ∧ lastGap P n<p*coin a n+C+(p:ℤ)*(p-1)*d n := by
  obtain ⟨C,hC,h1⟩ := sparse_upper ha hp hu
  obtain ⟨K,hK,h2⟩ := missing ha hl
  refine ⟨C+K,by omega,fun d P hr n => ?_⟩
  obtain ⟨x,hx,_,h⟩ := h2 n
  have hx' : ¬P n x := fun h' => h (((hr n).2 x).2 h')
  have hg : ∀ y, p*coin a n+C+(p:ℤ)*(p-1)*d n≤y → P n y :=
    fun y hy => ((hr n).2 y).1 (h1 _ (hr n).1 n y hy)
  have hh : IsGreatest {x : ℤ | ¬P n x} (lastGap P n) := max_gap ⟨x,hx'⟩ ⟨_,hg⟩
  refine ⟨hh,le_trans (by omega : p*coin a n-(C+K)≤x) (hh.2 hx'),?_⟩
  by_contra! hb
  exact hh.1 (hg _ (by linarith))

theorem ordinary (a : ℝ) (p : ℕ) : Rule a p (fun _ => 0) (Can a) :=
  fun _ => ⟨le_rfl,fun _ => ⟨Sparse.can,id⟩⟩

theorem bounds (ha : 1≤a) (hp : 0<p) (hu : Upper a p) (hl : Lower a p) :
    ∃ C : ℤ, 0<C ∧ ∀ n, IsGreatest (Gap a n) (G a n) ∧ |G a n-p*coin a n|≤C := by
  obtain ⟨C,hC,h⟩ := rule_bounds ha hp hu hl
  refine ⟨C,hC,fun n => ?_⟩
  obtain ⟨hh,h1,h2⟩ := h _ _ (ordinary a p) n
  refine ⟨hh,?_⟩
  change |lastGap (Can a) n-p*coin a n|≤C
  rw [abs_le]
  constructor <;> linarith

end Beatty
