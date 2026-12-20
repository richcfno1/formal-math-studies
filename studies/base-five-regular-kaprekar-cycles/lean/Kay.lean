import Members

noncomputable section
namespace Kaprekar
open Finset


variable {u : Triple} {s m x y : ℕ} {i : Index}

def conditions (i : Index) :=
  i.d2%2=0 ∧ i.d3=i.d1 ∧ 2 ≤ i.d1 ∧
    (i.d1%2=0 ∨ (i.d1%2=1 ∧ i.d1 > i.d4))

def Admissible (i : Index) := i.primitive ∧ i.size%2=1 ∧ conditions i

theorem admissible_iff (i : Index) :
    Admissible i ↔ ∃ u, Good u ∧ i = packed 1 1 u := by
  constructor
  · obtain ⟨s,a,b,d,c⟩ := i
    intro h
    simp only [Admissible,conditions,Index.primitive,Index.regular,Index.size] at h
    refine ⟨⟨a,b,c-1⟩,?_⟩
    simp [Good,packed]
    omega
  rintro ⟨u,h,rfl⟩
  unfold Good at h
  simp [Admissible,conditions,Index.primitive,Index.regular,Index.size,packed]
  omega

def Conjecture : Prop := ∀ i : Index, Admissible i → ∃ x : ℕ, PrimitiveMember i x

theorem conjecture : Conjecture := by
  intro i h
  obtain ⟨u,t,rfl⟩ := (admissible_iff i).mp h
  obtain ⟨x,w⟩ := (packed_cycle t (by decide : 0<1) (by decide : 0<1)).member
  exact ⟨x,w.lift rfl⟩

theorem converse (e : i.size%2=1) (t : PrimitiveMember i x) : Admissible i := by
  have h := t.member.reg
  have z := t.2.2.now
  change (idx i.size x).primitive at z
  rw [t.2.1] at z
  have y := reduced h
  have w : mass (reduce i)%2=1 := by
    have q := congrArg Index.size (repack h)
    rw [packed_size,one_mul,z.2] at q
    omega
  exact (admissible_iff i).mpr ⟨reduce i,y.alternative.1 w,by simpa [z.2] using (repack h).symm⟩

theorem primitive_iff (e : i.size%2=1) :
    Admissible i ↔ ∃! x, PrimitiveMember i x := by
  constructor
  · intro h
    obtain ⟨x,t⟩ := conjecture _ h
    exact ⟨x,t,fun _ z => z.member.unique t.member⟩
  rintro ⟨x,t,_⟩
  exact converse e t

theorem all_regular (i : Index) :
    (∃! x, Member i x) ↔ ∃ s k u, 0<s ∧ Good u ∧ i=packed s (2^k) u := by
  rw [← classification]
  constructor
  · rintro ⟨x,t,_⟩
    exact t.reg
  intro h
  obtain ⟨x,t⟩ := h.member
  exact ⟨x,t,fun _ z => z.unique t⟩

theorem period_integer (h : Good u) (p : 0<s) (q : 0<m) (t : Member (packed s m u) x) :
    Function.minimalPeriod (T (m*mass u+2*s)) x = Function.minimalPeriod move u := by
  rw [← packed_size,t.period,period_pack h p q]

theorem test_integer (h : Good u) (p : 0<s) (q : 0<m) (t : Member (packed s m u) x) (j : ℕ) :
    (T (m*mass u+2*s))^[j] x=x ↔ returns u j := by
  change Function.IsPeriodicPt _ _ _ ↔ _
  rw [Function.isPeriodicPt_iff_minimalPeriod_dvd,period_integer h p q t,
    ← Function.isPeriodicPt_iff_minimalPeriod_dvd,← exact_test h]
  rfl

theorem length_integer (h : Good u) (p : 0<s) (q : 0<m) (t : Member (packed s m u) x) :
    0 < Function.minimalPeriod (T (m*mass u+2*s)) x ∧
    Function.minimalPeriod (T (m*mass u+2*s)) x ∣ sigma (mass u) := by
  rw [period_integer h p q t]
  exact bound h

theorem sharp_length (h : Good u) (p : 0<s) (q : 0<m) (t : Member (packed s m u) x)
    (c : content u=1) :
    ∃ d : ℕ, (d=1 ∨ d=2 ∨ d=3) ∧
      sigma (mass u) = Function.minimalPeriod (T (m*mass u+2*s)) x * d := by
  rw [period_integer h p q t]
  exact factor h c

end Kaprekar
