import Products.Decode
import Products.SmallSync
import Products.SmallTables

namespace Products
open Data Finite

abbrev Seven := Fin 7
abbrev Four := Fin 4

def phi (x : Seven) (i : Nat) : Seven := ⟨digit 8 (first x) i % 7,by omega⟩
def psi (x : Seven) (i : Nat) : Four := ⟨digit 4 (second x) i,Nat.mod_lt _ (by decide)⟩

def source (i : Nat) : Seven :=
  if h : i = 0 then 0 else phi (source (i/2)) (i%2)
termination_by i
decreasing_by omega

def target := image source psi 76

theorem fixed : source = image source phi 2 := by
  funext i
  change source i = phi (source (i/2)) (i%2)
  cases i with
  | zero => rw [source]; rfl
  | succ i =>
    conv => lhs; rw [source]
    simp

theorem step (i : Nat) : source i = phi (source (i/2)) (i%2) := congrFun fixed i

theorem edgesOK (i : Nat) : (source i,source (i+1)) ∈ edges := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : i%2 = 0
    · have eq : ∀ x : Seven, (phi x 0,phi x 1) ∈ edges := by decide +kernel
      rw [step i,step (i+1),h,show (i+1)/2=i/2 by omega,show (i+1)%2=1 by omega]
      exact eq _
    · have eq : ∀ x y : Seven, (x,y) ∈ edges → (phi x 1,phi y 0) ∈ edges := by decide +kernel
      rw [step i,step (i+1),show i%2=1 by omega,show (i+1)%2=0 by omega,
          show (i+1)/2=i/2+1 by omega]
      exact eq _ _ (ih (i/2) (by omega))

def eight (x : Seven) (i : Nat) := phi (phi (phi x (i/4%2)) (i/2%2)) (i%2)

theorem byEight : source = image source eight 8 := by
  funext i
  change source i = eight (source (i/8)) (i%8)
  rw [step i,step (i/2),step (i/2/2)]
  unfold eight
  rw [show i/2/2/2=i/8 by omega,show i/2/2%2=i%8/4%2 by omega,
      show i/2%2=i%8/2%2 by omega,show i%2=i%8%2 by omega]

/-- A double block of width q covers every factor of length q+1. -/
theorem ofPairs {q k B : Nat} {L : List Nat} (f : Seven → Nat → Fin k) (hq : 0 < q)
    (h : ∀ x y : Seven, (x,y) ∈ edges →
      L.any (fun v => (List.range (2*q)).all fun i =>
        digit B v i == (if i < q then f x i else f y (i-q)).val) = true) :
    Cover (image source f q) B q L := by
  intro x
  obtain ⟨v,hv,ok⟩ := List.any_eq_true.mp (h _ _ (edgesOK (x/q)))
  refine ⟨v,hv,?_⟩
  intro i hi
  have hx := Nat.mod_lt x hq
  have hb := base x q
  have eq := eq_of_beq (List.all_eq_true.mp ok (x%q+i) (List.mem_range.mpr (by omega)))
  by_cases h1 : x%q+i < q
  · rw [ite_eq_left h1] at eq
    rw [show x+i = x/q*q+(x%q+i) by omega,image_at source f h1]
    exact eq
  · rw [ite_eq_right h1] at eq
    rw [show x+i = (x/q+1)*q+(x%q+i-q) by rw [Nat.add_mul,Nat.one_mul]; omega,
      image_at source f (by omega : x%q+i-q < q)]
    exact eq

set_option maxRecDepth 4000
set_option maxHeartbeats 3000000

theorem coverSmall : Cover source 8 8 small := by
  rw [byEight]
  exact ofPairs eight (by decide) (by decide +kernel)

theorem coverLarge : Cover target 4 76 large :=
  ofPairs psi (by decide) (by decide +kernel)

private theorem phiMark (a : Nat) (ha : a < 2) : Marker phi 2 a a := by
  have det : ∀ i : Fin 2, ∀ x y, phi x i.val = phi y i.val → x = y := by decide +kernel
  exact ⟨Nat.le_refl _,ha,fun x y h => det ⟨a,ha⟩ x y (h a (by omega)),
    fun x y h => det ⟨a,ha⟩ x y (h a (by omega) ha),
    fun x y h => det ⟨a,ha⟩ x y (h a (by omega) (by omega))⟩

theorem sourceBound (p : Nat) (hp : 0 < p) (s : Chain source p ((p-1)/2)) : False := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    by_cases sm : p ≤ 7
    · exact excluded coverSmall (by decide) hp (by omega) (smallValid p hp sm) s
    have syn := syncOfCheck coverSmall (by decide) (by decide) (by decide) smallSyn
    have even := s.aligned syn (by decide) (by omega) (by omega) (by omega)
    let t := p/2
    have e : p = t*2 := by omega
    have ht : 0 < t := by omega
    apply ih t (by omega) ht
    have a : Chain (image source phi 2) (t*2) (t-1) := by
      rw [← fixed,← e,show t-1 = (p-1)/2 by omega]
      exact s
    have syn' : Sync (image source phi 2) 2 4 := by rw [← fixed]; exact syn
    exact a.decode syn' (by omega) (phiMark (a.atPos 0 % 2) (by omega)) 0 _
      (by omega) (by omega) rfl

end Products
