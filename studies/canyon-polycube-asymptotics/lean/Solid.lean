import Profiles

open Finset
namespace Canyon


theorem fill {P : Shape} (u : Rule 0 P) {a b c : ℤ} (p : (a,b,c) ∈ P)
    {k : ℕ} (e : (k:ℤ) ≤ a) : ((k:ℤ),b,c) ∈ P := by
  have h : ∀ m : ℕ, (a-m,b,c) ∈ P ∨ a < (m:ℤ) := by
    intro m
    induction m with
    | zero => exact Or.inl (by simpa)
    | succ m ih =>
      by_cases g : a < (m.succ:ℤ)
      · exact Or.inr g
      left
      rw [show a-(m.succ:ℤ) = a-m-1 by omega]
      exact u.1 _ _ _ (ih.resolve_right (by omega)) (by omega)
  have r := (h (a-k).toNat).resolve_right (by omega)
  rwa [show a-((a-k).toNat:ℤ) = k by omega] at r

theorem layer {P : Shape} (u : Rule 0 P) {i j : ℕ} (p : (0,(i:ℤ),(j:ℤ)) ∈ P) (k : ℕ)
    (e : AtLeast P across i k) (f : AtLeast P along j k) :
    ((k:ℤ),(i:ℤ),(j:ℤ)) ∈ P := by
  obtain ⟨⟨a,b,c⟩,g,r,t⟩ := e
  obtain ⟨⟨d,v,w⟩,s,l,m⟩ := f
  change b = (i:ℤ) at r
  change w = (j:ℤ) at l
  change (k:ℤ) ≤ a at t
  change (k:ℤ) ≤ d at m
  subst b w
  induction k with
  | zero => simpa using p
  | succ k ih =>
    by_contra bad
    have q : ∀ z : ℤ, (z,(i:ℤ),(j:ℤ)) ∈ P → z ≤ k := by
      intro z hz
      by_contra! hi
      exact bad (fill u hz (by omega))
    rcases u.2 _ _ _ (ih (by omega) (by omega)) q with h|h
    · have := h _ _ s;omega
    have := h _ _ g;omega

theorem project_peak {P : Shape} (h : Poly P) {x : Line} (e : x ≠ [])
    (f : Cell → ℤ) (g : ∀ w ∈ P, 0 ≤ f w)
    (r : ∀ i a, a < ht x i ↔ AtLeast P f i a) :
    peak x = P.sup (fun w => w.1.toNat+1) := by
  apply le_antisymm
  · by_contra! k
    obtain ⟨i,_,t⟩ := ht_peak e
    rw [← t,r] at k
    obtain ⟨w,p,_,s⟩ := k
    have := le_sup (f:=fun w : Cell => w.1.toNat+1) p
    omega
  apply Finset.sup_le
  intro w p
  have t : AtLeast P f (f w).toNat w.1.toNat :=
    ⟨w,p,by have := g w p;omega,by have := vertical h p;omega⟩
  rw [← r] at t
  exact Nat.le_trans t (ht_side x _)

theorem build_onto {P : Shape} (h : Poly P) (u : Rule 0 P) (z : full P) :
    ∃ x y, (x,y) ∈ rect P.card ∧ build x y = P := by
  obtain ⟨m,n,s,t,g,b⟩ := z
  let x := profile P across m
  let y := profile P along n
  have a : x ≠ [] := by intro k; have := congrArg List.length k;simp [x,profile] at this;omega
  have d : y ≠ [] := by intro k; have := congrArg List.length k;simp [y,profile] at this;omega
  have p : pos x := profile_pos across fun i hi => ⟨_,b i hi 0 t,rfl⟩
  have q : pos y := profile_pos along fun j hj => ⟨_,b 0 s j hj,rfl⟩
  have r : ∀ i a, a < ht x i ↔ AtLeast P across i a :=
    profile_iff h _ _ fun w hw => (g w hw).2.1
  have l : ∀ j a, a < ht y j ↔ AtLeast P along j a :=
    profile_iff h _ _ fun w hw => (g w hw).2.2.2
  have k : peak x = peak y :=
    (project_peak h a _ (fun w hw => (g w hw).1) r).trans
      (project_peak h d _ (fun w hw => (g w hw).2.2.1) l).symm
  have e : build x y = P := by
    ext ⟨c,i,j⟩
    rw [mem_build]
    constructor
    · rintro ⟨f,i0,j0,rx,ry⟩
      have ix := (ht_pos p i.toNat).mp (by omega)
      have jy := (ht_pos q j.toNat).mp (by omega)
      simp only [x,y,profile,List.length_ofFn] at ix jy
      have v := layer u (b _ ix _ jy) c.toNat ((r _ _).mp (by omega)) ((l _ _).mp (by omega))
      simpa only [Int.toNat_of_nonneg f,Int.toNat_of_nonneg i0,Int.toNat_of_nonneg j0] using v
    intro f
    obtain ⟨i0,_,j0,_⟩ := g _ f
    have c0 := vertical h f
    dsimp at i0 j0 c0
    have rx : AtLeast P across i.toNat c.toNat :=
      ⟨_,f,by simp [across,Int.toNat_of_nonneg i0],by dsimp;omega⟩
    have ry : AtLeast P along j.toNat c.toNat :=
      ⟨_,f,by simp [along,Int.toNat_of_nonneg j0],by dsimp;omega⟩
    rw [← r] at rx
    rw [← l] at ry
    exact ⟨c0,i0,j0,by omega,by omega⟩
  exact ⟨x,y,mem_rect.mpr ⟨p,q,a,d,k,by rw [← vol_card,e]⟩,e⟩

noncomputable def solidSet (n : ℕ) : Finset Shape := by
  classical
  exact (literalSet 0 n).filter full

theorem exact_count (n : ℕ) : (solidSet n).card = (rect n).card := by
  classical
  have e : solidSet n = (rect n).image (fun p => build p.1 p.2) := by
    ext P
    simp only [solidSet,mem_filter,literal_mem,mem_image]
    constructor
    · rintro ⟨⟨g,u,rfl⟩,z⟩
      obtain ⟨x,y,k,e⟩ := build_onto g u z
      exact ⟨(x,y),k,e⟩
    rintro ⟨⟨x,y⟩,w,rfl⟩
    obtain ⟨p,q,a,b,_,g⟩ := mem_rect.mp w
    exact ⟨⟨build_poly p q a b,build_rule x y,(vol_card _ _).trans g⟩,build_full p q a b⟩
  rw [e,card_image_iff.mpr (build_injective n)]

end Canyon
