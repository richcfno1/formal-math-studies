import Super.Profile

namespace Super

def known (i j : Nat) : Bool :=
  i<16 || j<16 || specified (i-16) (j-16)

def virtualCmp (i j : Nat) : Bool :=
  if i<16 then if j<16 then cmp edge i j else true
  else if j<16 then false else order (i-16) (j-16)

variable {w v : Seq} {m s p i j : Nat}

theorem Profile.comparison (h : Profile w m) (hi : i<16+m) (hj : j<16+m)
    (e : known i j = true) : cmp w i j = virtualCmp i j := by
  have large (x : Nat) (a : 16 ≤ x) (b : x<16+m) : 16 ≤ w x := by
    have g := h.above (x-16) (by omega)
    rwa [show 16+(x-16)=x by omega] at g
  unfold virtualCmp
  split <;> rename_i l
  · split <;> rename_i r
    · simp [cmp,h.initial i l,h.initial j r]
    · have a := edge_perm.2 _ l
      have b := large j (by omega) hj
      simp [cmp,h.initial i l]; omega
  · split <;> rename_i r
    · have a := edge_perm.2 _ r
      have b := large i (by omega) hi
      simp [cmp,h.initial j r]; omega
    · simp [known,l,r] at e
      have g := h.inner (i-16) (j-16) (by omega) (by omega) e
      rwa [show 16+(i-16)=i by omega,show 16+(j-16)=j by omega] at g

def obstruction (s p : Nat) : Bool :=
  (List.range p).any fun a => (List.range p).any fun b =>
    known (s+a) (s+b) && known (s+p+a) (s+p+b) &&
    virtualCmp (s+a) (s+b) != virtualCmp (s+p+a) (s+p+b)

set_option maxRecDepth 3000 in
theorem short_table :
    ∀ i : Fin 16, ∀ q : Fin 20, 2 ≤ q.val → i.val+q.val<20 →
      (q.val=2 ∨ q.val%4=0) → obstruction i.val q.val = true := by decide +kernel

theorem Profile.short (h : Profile w m) (hm : 45≤m) (hs : s<16)
    (hp : 2≤p) (hsp : s+p<20) (e : p=2 ∨ p%4=0) : ¬Sq w s p := by
  have f := short_table ⟨s,hs⟩ ⟨p,by omega⟩ hp hsp e
  simp only [obstruction,List.any_eq_true,List.mem_range,Bool.and_eq_true,bne_iff_ne] at f
  obtain ⟨a,ha,b,hb,⟨k,l⟩,ne⟩ := f
  intro sq
  have eq := sq _ _ ha hb
  rw [h.comparison (by omega) (by omega) k, h.comparison (by omega) (by omega) l] at eq
  exact ne eq

/-- The comparison of positions 15 and 19 is reversed by every feasible large shift. -/
theorem Profile.long (h : Profile w m) (hm : 45≤m) (hs : s<16)
    (len : s+2*p≤m+32) (hsp : 20≤s+p) (e : p%4=0) : ¬Sq w s p := by
  intro sq
  have a := sq (15-s) (19-s) (by omega) (by omega)
  rw [show s+(15-s) = 15 by omega, show s+(19-s) = 19 by omega,
      show s+p+(15-s) = 16+(p-1) by omega,
      show s+p+(19-s) = 16+(p+3) by omega] at a
  have eu : cmp w 15 19 = true := by
    have g : 16 ≤ w 19 := h.above 3 (by omega)
    have l := edge_perm.2 15 (by decide)
    rw [cmp,h.initial _ (by decide)]
    exact decide_eq_true (by omega)
  have b : lev (p-1)=0 := by
    simp [lev, show (p-1)%4=3 by omega]
  have c : lev (p+3)=0 := by
    simp [lev, show (p+3)%4=3 by omega]
  have k : specified (p-1) (p+3) = true := by simp [specified,b]
  rw [h.inner _ _ (by omega) (by omega) k,eu] at a
  simp [order,b,c] at a
  omega

theorem Profile.left (h : Profile w m) (hm : 45≤m) (hs : s<16)
    (hp : 2≤p) (len : s+2*p≤m+32) (e : p=2 ∨ p%4=0) : ¬Sq w s p := by
  by_cases small : s+p<20
  · exact h.short hm hs hp small e
  · exact h.long hm hs len (by omega) (by omega)

theorem join_free (h : Perm v ((m+1)/4)) (g : Free v ((m+1)/4))
    (hm : 45≤m) (mod : m%8=5) : Free (join m v) (m+32) := by
  have stop (s p : Nat) (hp : 2≤p) (hl : s+2*p≤m+32)
      (div : p=2 ∨ p%4=0) (sq : Sq (join m v) s p) : False := by
    by_cases lo : s<16
    · exact (join_profile h).left hm lo hp hl div sq
    by_cases hi : 16+m < s+2*p
    · exact (join_mirror h mod).left hm (show m+32-(s+2*p)<16 by omega)
        hp (by omega) div (sq.rev (join_bound h) hl)
    apply core_free h g (s-16) p hp (by omega)
    intro a b ha hb
    have cmp' (i j : Nat) (u : 16 ≤ i) (v' : 16 ≤ j) (x : i<16+m) (y : j<16+m) :
        cmp (join m v) i j = cmp (core m v) (i-16) (j-16) := by
      simp [cmp, join, show ¬i<16 by omega, show ¬j<16 by omega,x,y]
    have z := sq _ _ ha hb
    rw [cmp' _ _ (by omega) (by omega) (by omega) (by omega),
        cmp' _ _ (by omega) (by omega) (by omega) (by omega),
        show s+a-16=s-16+a by omega, show s+b-16=s-16+b by omega,
        show s+p+a-16=s-16+p+a by omega, show s+p+b-16=s-16+p+b by omega] at z
    exact z
  have zig := small_zig (fun s hs => stop s 2 (by decide) (by omega) (.inl rfl)) (join_inj h)
  intro s p hp hl sq
  exact stop s p hp hl (.inr (zig.width hp hl sq)) sq

end Super
