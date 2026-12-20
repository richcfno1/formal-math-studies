import Cells

open Finset
namespace Canyon

def pillar (i j h : ℕ) : Shape :=
  (range h).image fun a : ℕ => ((a:ℤ),(i:ℤ),(j:ℤ))

def terrace (x y : Line) (i : ℕ) :=
    (range y.length).biUnion fun j => pillar i j (min (ht x i) (ht y j))

def build (x y : Line) := (range x.length).biUnion (terrace x y)

theorem mem_pillar {i j h : ℕ} {a b c : ℤ} :
    (a,b,c) ∈ pillar i j h ↔ 0 ≤ a ∧ a < h ∧ b=i ∧ c=j := by
  simp only [pillar,mem_image,mem_range,Prod.mk.injEq]
  constructor
  · rintro ⟨u,hu,rfl,rfl,rfl⟩
    exact ⟨by omega,by omega,rfl,rfl⟩
  rintro ⟨p,g,rfl,rfl⟩
  exact ⟨a.toNat,by omega,by omega,rfl,rfl⟩

theorem mem_build {x y : Line} {a b c : ℤ} :
    (a,b,c) ∈ build x y ↔
    0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a < ht x b.toNat ∧ a < ht y c.toNat := by
  simp only [build,terrace,mem_biUnion,mem_range,mem_pillar,Nat.cast_min,lt_min_iff]
  constructor
  · rintro ⟨i,_,j,_,ha,⟨u,v⟩,rfl,rfl⟩
    simp [ha,u,v]
  rintro ⟨p,g,d,k,w⟩
  refine ⟨b.toNat,?_,c.toNat,?_,p,⟨k,w⟩,by omega,by omega⟩
  · by_contra! h
    rw [ht_out h] at k
    omega
  · by_contra! h
    rw [ht_out h] at w
    omega

theorem vol_card (x y : Line) : (build x y).card = vol x y := by
  have u : ∀ i, (terrace x y i).card = cap (ht x i) y := by
    intro i
    rw [terrace,card_biUnion]
    · unfold cap
      rw [← ht_sum]
      apply sum_congr rfl
      intro j _
      simp [pillar,card_image_of_injective _ (show Function.Injective
        (fun a : ℕ => ((a:ℤ),(i:ℤ),(j:ℤ))) from by intro a b h;simpa using h)]
    intro j _ k _ e
    apply disjoint_left.mpr
    rintro ⟨a,b,c⟩ s t
    have g := (mem_pillar.mp s).2.2.2
    have f := (mem_pillar.mp t).2.2.2
    omega
  rw [build,card_biUnion]
  · simp only [u,vol,← ht_sum]
  intro i _ j _ e
  apply disjoint_left.mpr
  rintro ⟨a,b,c⟩ s t
  obtain ⟨_,_,r⟩ := mem_biUnion.mp s
  obtain ⟨_,_,w⟩ := mem_biUnion.mp t
  have := (mem_pillar.mp r).2.2.1
  have := (mem_pillar.mp w).2.2.1
  omega

def full (P : Shape) : Prop :=
  ∃ m n : ℕ, 0 < m ∧ 0 < n ∧
  (∀ w ∈ P, 0 ≤ w.2.1 ∧ w.2.1 < m ∧ 0 ≤ w.2.2 ∧ w.2.2 < n) ∧
  (∀ i < m, ∀ j < n, (0,(i:ℤ),(j:ℤ)) ∈ P)

theorem bed {x y : Line} (px : pos x) (py : pos y) {i j : ℕ} :
    (0,(i:ℤ),(j:ℤ)) ∈ build x y ↔ i < x.length ∧ j < y.length := by
  simp [mem_build,ht_pos px,ht_pos py]

theorem build_full {x y : Line} (px : pos x) (py : pos y)
    (a : x ≠ []) (b : y ≠ []) : full (build x y) := by
  refine ⟨x.length,y.length,List.length_pos_iff.mpr a,List.length_pos_iff.mpr b,?_,?_⟩
  · rintro ⟨i,j,k⟩ h
    obtain ⟨p,r,g,t,w⟩ := mem_build.mp h
    have := (ht_pos px j.toNat).mp (by omega)
    have := (ht_pos py k.toNat).mp (by omega)
    dsimp
    omega
  exact fun _ r _ g => (bed px py).mpr ⟨r,g⟩

theorem build_rule (x y : Line) : Rule 0 (build x y) := by
  constructor
  · intro a b c h g
    rw [mem_build] at h ⊢
    omega
  intro a b c h k
  obtain ⟨p,w,g,r,s⟩ := mem_build.mp h
  have u : ¬ (a+1 < ht x b.toNat ∧ a+1 < ht y c.toNat) := by
    rintro ⟨i,j⟩
    have := k _ (mem_build.mpr ⟨by omega,w,g,i,j⟩)
    omega
  by_cases z : a+1 < ht x b.toNat
  · left
    intro i j h
    rw [mem_build] at h
    omega
  right
  intro i j h
  rw [mem_build] at h
  omega

theorem build_poly {x y : Line} (p : pos x) (q : pos y)
    (g : x ≠ []) (t : y ≠ []) : Poly (build x y) := by
  have e := List.length_pos_iff.mpr g
  have f := List.length_pos_iff.mpr t
  have u : (0,0,0) ∈ build x y := by simpa using (bed p q).mpr ⟨e,f⟩
  refine ⟨u,?_,?_⟩
  · rintro ⟨a,b,c⟩ h
    have := mem_build.mp h
    dsimp
    omega
  have onbase : ∀ i < x.length, ∀ j < y.length, Reach (build x y) (0,i,j) := by
    intro i hi j hj
    induction j with
    | zero =>
      induction i with
      | zero => simpa using Reach.root u
      | succ i ih =>
        apply Reach.add (ih (by omega)) ((bed p q).mpr ⟨hi,hj⟩)
        simp [touch]
    | succ j ih =>
      apply Reach.add (ih (by omega)) ((bed p q).mpr ⟨hi,hj⟩)
      simp [touch]
  have r : ∀ i j k : ℕ, ((i:ℤ),(j:ℤ),(k:ℤ)) ∈ build x y → Reach (build x y) (i,j,k) := by
    intro i j k h
    induction i with
    | zero =>
      obtain ⟨a,b,c,d,w⟩ := mem_build.mp h
      have := onbase j ((ht_pos p _).mp (by simpa using d)) k ((ht_pos q _).mp (by simpa using w))
      simpa using this
    | succ i ih =>
      apply Reach.add (ih (by rw [mem_build] at h ⊢;omega)) h
      simp [touch]
  rintro ⟨a,b,c⟩ h
  have j := mem_build.mp h
  have eq : ((a.toNat:ℤ),(b.toNat:ℤ),(c.toNat:ℤ)) = (a,b,c) :=
    by simp only [Prod.mk.injEq];omega
  exact eq ▸ r _ _ _ (eq.symm ▸ h)

end Canyon
