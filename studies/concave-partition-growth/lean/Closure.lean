import Upper

noncomputable section
namespace ConeCount
open Finset


/-- An ideal is integrally closed when every integer point whose m-fold multiple
is a sum of m ideal points lies in the ideal. First coordinate is the row index. -/
def ClosedIdeal (p : ℕ → ℕ) : Prop :=
  ∀ m x y : ℕ, 0 < m → ∀ a b : ℕ → ℕ,
    (∀ r < m, p (a r) ≤ b r) →
    (∑ r ∈ range m, a r) = m*x →
    (∑ r ∈ range m, b r) = m*y → p x ≤ y

variable {p : ℕ → ℕ} {n : ℕ}

theorem path_closed {l : Chain} (g : Good l) : ClosedIdeal (path l) := by
  intro m x y hm a b u h k
  obtain ⟨v,w,hv,t,_⟩ := touches g x
  have z (r : ℕ) (hr : r ∈ range m) :
      cost v w l ≤ v*b r + w*a r :=
    (support v w g _).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (u r (mem_range.mp hr))) _)
  have f := sum_le_sum z
  rw [sum_const,card_range,smul_eq_mul,sum_add_distrib,← mul_sum,← mul_sum,h,k] at f
  have d : cost v w l ≤ v*y+w*x := by apply le_of_mul_le_mul_left _ hm; nlinarith
  by_contra! r
  nlinarith [Nat.mul_le_mul_left v (show y+1 ≤ path l x by omega)]

theorem ClosedIdeal.dominated (g : ClosedIdeal p) {m x y : ℕ} (hm : 0 < m) (a : ℕ → ℕ)
    (h : (∑ r ∈ range m, a r) = m*x) (k : (∑ r ∈ range m, p (a r)) ≤ m*y) : p x ≤ y := by
  let c := m*y - ∑ r ∈ range m, p (a r)
  let b (r : ℕ) := p (a r) + if r = 0 then c else 0
  apply g _ _ _ hm a b (fun _ _ => Nat.le_add_right _ _) h
  unfold b
  rw [sum_add_distrib]
  simp only [sum_ite_eq',mem_range,ite_eq_left hm]
  exact Nat.add_sub_of_le k

theorem two_points (a b i j : ℕ) (p : ℕ → ℕ) :
    ∑ r ∈ range (a+b), p (if r < a then i else j) = a*p i + b*p j := by
  rw [sum_range_add]
  have h : (∑ r ∈ range a, p (if r < a then i else j)) = ∑ _ ∈ range a, p i := by
    exact sum_congr rfl (fun r hr => by rw [ite_eq_left (mem_range.mp hr)])
  rw [h]
  simp

theorem ClosedIdeal.triples (g : ClosedIdeal p) (h : Antitone p) : Concave p := by
  refine ⟨h,?_⟩
  intro i j k u v
  let a := k-j
  let b := j-i
  have w : k-i=a+b := by unfold a b; omega
  have e : a*i+b*k = (a+b)*j := by
    unfold a b
    zify [u.le,v.le]
    ring
  have t : 0 < a+b := by omega
  by_contra! r
  rw [w] at r
  have q : 0 < p j := by by_contra! z; rw [show p j=0 by omega,zero_mul] at r; omega
  have l := g.dominated (x := j) (y := p j-1) t (fun r => if r < a then i else k)
    (by simpa only [id] using (two_points a b i k id).trans e)
    (by rw [two_points,mul_comm (a+b),Nat.sub_mul (p j) 1,one_mul,mul_comm a,mul_comm b]
        exact Nat.le_sub_of_add_le r)
  omega

theorem closed_iff (h : Antitone p) (u : p n = 0) : ClosedIdeal p ↔ Concave p := by
  refine ⟨fun g => g.triples h,?_⟩
  intro g
  obtain ⟨l,a,rfl⟩ := chain_exists g u
  exact path_closed a

def Original (n : ℕ) :=
  {p : ℕ → ℕ // (Antitone p ∧ ClosedIdeal p) ∧
    (∀ i : ℕ, n ≤ i → p i = 0) ∧ ∑ i ∈ range n, p i = n}

theorem original_count (n : ℕ) : Nat.card (Original n) = count n := by
  apply Nat.card_congr
  exact ⟨fun p => ⟨p.val,p.2.1.2.triples p.2.1.1,p.2.2⟩,
    fun p => ⟨p.val,⟨p.2.1.1,(closed_iff p.2.1.1 (p.2.2.1 n le_rfl)).mpr p.2.1⟩,p.2.2⟩,
    fun _ => rfl,fun _ => rfl⟩

end ConeCount
