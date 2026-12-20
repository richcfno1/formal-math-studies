import Basis
namespace DigitsRH
noncomputable section
open Nat

variable {b j k x y z t : ℕ}

theorem Valid.app {L T : List ℕ} (h : Valid b L) (g : Valid b T) : Valid b (L++T) := by
  intro d hd
  exact (List.mem_append.mp hd).elim (h d) (g d)

theorem Valid.rev {L : List ℕ} (h : Valid b L) : Valid b L.reverse :=
  fun d hd => h d (List.mem_reverse.mp hd)

theorem padded (hb : 1<b) (k x : ℕ) : Valid b (digitsAppend b k x) :=
  fun i h => lt_of_mem_digitsAppend hb k i h

theorem pad_value (b k x : ℕ) : ofDigits b (digitsAppend b k x)=x := by
  rw [digitsAppend,ofDigits_append_replicate_zero,ofDigits_digits]

theorem pad_digits (hb : 1<b) (hx : x<b^k) (hy : 0<y) :
    digits b (x+b^k*y) = digitsAppend b k x ++ digits b y := by
  have h := (digits_length_le_iff hb x).mpr hx
  rw [digitsAppend,digits_append_zeroes_append_digits hb hy,Nat.add_sub_of_le h]

theorem S_split (hb : 1<b) (hx : x<b^k) (y : ℕ) :
    S b (x+b^k*y) = S b x + S b y := by
  rcases Nat.eq_zero_or_pos y with rfl|h
  · simp [S]
  rw [S,pad_digits hb hx h,List.sum_append,digitsAppend_sum_eq_digits_sum];rfl

theorem S_shift (hb : 1<b) (k x : ℕ) : S b (b^k*x) = S b x := by
  simpa [S] using S_split hb (show 0<b^k by positivity) x

theorem R_shift (hb : 1<b) (k x : ℕ) : R b (b^k*x) = R b x := by
  rcases Nat.eq_zero_or_pos x with rfl|h
  · simp
  rw [R,digits_base_pow_mul hb h,List.reverse_append,List.reverse_replicate,
    ofDigits_append_replicate_zero,R]

theorem S_mod (hb : 1<b) (x : ℕ) : x ≡ S b x [MOD b-1] := by
  have h : b ≡ 1 [MOD b-1] := (modEq_iff_dvd' hb.le).mpr (dvd_refl _ ) |>.symm
  have c := ofDigits_modEq' b 1 (b-1) h (digits b x)
  rw [ofDigits_digits,ofDigits_one] at c
  exact c

theorem Block.rev (h : Block b k x y) : Block b k y x := by
  obtain ⟨L,e,p,rfl,rfl⟩ := h
  exact ⟨L.reverse, by simp [e],p.rev,rfl,by simp⟩

theorem Block.lt (h : Block b k x y) (hb : 1<b) : x < b^k := by
  obtain ⟨L,rfl,p,rfl,_⟩ := h
  exact ofDigits_lt_base_pow_length hb p

theorem Block.sum (h : Block b k x y) (hb : 1<b) : S b x=S b y := by
  obtain ⟨L,rfl,p,rfl,rfl⟩ := h
  rw [S,S,sum_digits_ofDigits_eq_sum hb (l:=L.length) ⟨rfl,p⟩,
    sum_digits_ofDigits_eq_sum hb (l:=L.reverse.length) ⟨rfl,p.rev⟩,List.sum_reverse]

theorem Block.unique (h : Block b k x y) (hb : 1<b) (g : Block b k x z) : y=z := by
  obtain ⟨L,rfl,p,rfl,rfl⟩ := h
  obtain ⟨T,e,r,h,rfl⟩ := g
  rw [ofDigits_inj_of_len_eq hb e r p h]

theorem Block.app (h : Block b k x y) (g : Block b j z t) :
    Block b (k+j) (x+b^k*z) (t+b^j*y) := by
  obtain ⟨L,rfl,p,rfl,rfl⟩ := h
  obtain ⟨T,rfl,q,rfl,rfl⟩ := g
  exact ⟨L++T,List.length_append,p.app q,ofDigits_append,
    by rw [List.reverse_append,ofDigits_append,List.length_reverse]⟩

theorem Block.zeros (hb : 1<b) (j : ℕ) : Block b j 0 0 :=
  ⟨List.replicate j 0,by simp,fun i h => by
    have := (List.mem_replicate.mp h).2
    omega,by simp,by simp⟩

theorem Block.one (h : x<b) : Block b 1 x x :=
  ⟨[x],rfl,by simpa [Valid],by simp,by simp⟩

theorem Block.exists_rev (hb : 1<b) (hx : x<b^k) : ∃ y, Block b k x y :=
  ⟨_,digitsAppend b k x,length_digitsAppend hb _ hx,padded hb _ _,pad_value _ _ _,rfl⟩

theorem Block.exact (hb : 1<b) (x : ℕ) :
    Block b (digits b x).length x (R b x) :=
  ⟨digits b x,rfl,(fun _ h => digits_lt_base hb h),ofDigits_digits _ _,rfl⟩

theorem width (hb : 1<b) (lo : b^k ≤ x) (hi : x < b^(k+1)) :
    (digits b x).length=k+1 := by
  have p := digits_length_le_iff (k:=k) hb x
  have q := (digits_length_le_iff hb x).mpr hi
  omega

theorem Block.canonical (h : Block b (k+1) x y) (hb : 1<b) (lo : b^k ≤ x) :
    R b x=y := by
  have r := Block.exact hb x
  rw [width hb lo (h.lt hb)] at r
  exact r.unique hb h

end
end DigitsRH
