import Window

namespace GraphBell
noncomputable section

theorem val9 : a 9 = 1271 := by
  have h := recurrence 1
  norm_num only [Nat.reduceAdd,init1,init2,init4,init5,init6,init7,init8] at h
  linarith

theorem val10 : a 10 = 3112 := by
  have h := recurrence 2
  norm_num only [Nat.reduceAdd,init2,init3,init5,init6,init7,init8,val9] at h
  linarith

theorem val11 : a 11 = 7594 := by
  have h := recurrence 3
  norm_num only [Nat.reduceAdd,init3,init4,init6,init7,init8,val9,val10] at h
  linarith

theorem val12 : a 12 = 18578 := by
  have h := recurrence 4
  norm_num only [Nat.reduceAdd,init4,init5,init7,init8,val9,val10,val11] at h
  linarith

theorem val13 : a 13 = 45510 := by
  have h := recurrence 5
  norm_num only [Nat.reduceAdd,init5,init6,init8,val9,val10,val11,val12] at h
  linarith

theorem val14 : a 14 = 111464 := by
  have h := recurrence 6
  norm_num only [Nat.reduceAdd,init6,init7,val9,val10,val11,val12,val13] at h
  linarith

theorem val15 : a 15 = 272839 := by
  have h := recurrence 7
  norm_num only [Nat.reduceAdd,init7,init8,val10,val11,val12,val13,val14] at h
  linarith

theorem val16 : a 16 = 667809 := by
  have h := recurrence 8
  norm_num only [Nat.reduceAdd,init8,val9,val11,val12,val13,val14,val15] at h
  linarith

theorem val17 : a 17 = 1634784 := by
  have h := recurrence 9
  norm_num only [Nat.reduceAdd,val9,val10,val12,val13,val14,val15,val16] at h
  linarith

theorem val18 : a 18 = 4002217 := by
  have h := recurrence 10
  norm_num only [Nat.reduceAdd,val10,val11,val13,val14,val15,val16,val17] at h
  linarith

theorem val19 : a 19 = 9797781 := by
  have h := recurrence 11
  norm_num only [Nat.reduceAdd,val11,val12,val14,val15,val16,val17,val18] at h
  linarith

theorem val20 : a 20 = 23985131 := by
  have h := recurrence 12
  norm_num only [Nat.reduceAdd,val12,val13,val15,val16,val17,val18,val19] at h
  linarith

theorem val21 : a 21 = 58715973 := by
  have h := recurrence 13
  norm_num only [Nat.reduceAdd,val13,val14,val16,val17,val18,val19,val20] at h
  linarith

theorem val22 : a 22 = 143739040 := by
  have h := recurrence 14
  norm_num only [Nat.reduceAdd,val14,val15,val17,val18,val19,val20,val21] at h
  linarith

theorem val23 : a 23 = 351879841 := by
  have h := recurrence 15
  norm_num only [Nat.reduceAdd,val15,val16,val18,val19,val20,val21,val22] at h
  linarith

theorem val24 : a 24 = 861416293 := by
  have h := recurrence 16
  norm_num only [Nat.reduceAdd,val16,val17,val19,val20,val21,val22,val23] at h
  linarith

theorem val25 : a 25 = 2108779100 := by
  have h := recurrence 17
  norm_num only [Nat.reduceAdd,val17,val18,val20,val21,val22,val23,val24] at h
  linarith

theorem val26 : a 26 = 5162371032 := by
  have h := recurrence 18
  norm_num only [Nat.reduceAdd,val18,val19,val21,val22,val23,val24,val25] at h
  linarith

theorem val27 : a 27 = 12637686756 := by
  have h := recurrence 19
  norm_num only [Nat.reduceAdd,val19,val20,val22,val23,val24,val25,val26] at h
  linarith

theorem val28 : a 28 = 30937555540 := by
  have h := recurrence 20
  norm_num only [Nat.reduceAdd,val20,val21,val23,val24,val25,val26,val27] at h
  linarith

theorem val29 : a 29 = 75736343956 := by
  have h := recurrence 21
  norm_num only [Nat.reduceAdd,val21,val22,val24,val25,val26,val27,val28] at h
  linarith

theorem val30 : a 30 = 185405513889 := by
  have h := recurrence 22
  norm_num only [Nat.reduceAdd,val22,val23,val25,val26,val27,val28,val29] at h
  linarith

theorem val31 : a 31 = 453879917561 := by
  have h := recurrence 23
  norm_num only [Nat.reduceAdd,val23,val24,val26,val27,val28,val29,val30] at h
  linarith

theorem val32 : a 32 = 1111115747182 := by
  have h := recurrence 24
  norm_num only [Nat.reduceAdd,val24,val25,val27,val28,val29,val30,val31] at h
  linarith

theorem val33 : a 33 = 2720054701477 := by
  have h := recurrence 25
  norm_num only [Nat.reduceAdd,val25,val26,val28,val29,val30,val31,val32] at h
  linarith

theorem val34 : a 34 = 6658799971327 := by
  have h := recurrence 26
  norm_num only [Nat.reduceAdd,val26,val27,val29,val30,val31,val32,val33] at h
  linarith

theorem val35 : a 35 = 16301001925337 := by
  have h := recurrence 27
  norm_num only [Nat.reduceAdd,val27,val28,val30,val31,val32,val33,val34] at h
  linarith

theorem val36 : a 36 = 39905488305775 := by
  have h := recurrence 28
  norm_num only [Nat.reduceAdd,val28,val29,val31,val32,val33,val34,val35] at h
  linarith

theorem val37 : a 37 = 97690191485448 := by
  have h := recurrence 29
  norm_num only [Nat.reduceAdd,val29,val30,val32,val33,val34,val35,val36] at h
  linarith

theorem val38 : a 38 = 239149398119783 := by
  have h := recurrence 30
  norm_num only [Nat.reduceAdd,val30,val31,val33,val34,val35,val36,val37] at h
  linarith

theorem val39 : a 39 = 585447051720667 := by
  have h := recurrence 31
  norm_num only [Nat.reduceAdd,val31,val32,val34,val35,val36,val37,val38] at h
  linarith

theorem val40 : a 40 = 1433197210749628 := by
  have h := recurrence 32
  norm_num only [Nat.reduceAdd,val32,val33,val35,val36,val37,val38,val39] at h
  linarith

theorem val41 : a 41 = 3508522656651402 := by
  have h := recurrence 33
  norm_num only [Nat.reduceAdd,val33,val34,val36,val37,val38,val39,val40] at h
  linarith

theorem val42 : a 42 = 8589000272150142 := by
  have h := recurrence 34
  norm_num only [Nat.reduceAdd,val34,val35,val37,val38,val39,val40,val41] at h
  linarith

theorem val43 : a 43 = 21026207578562162 := by
  have h := recurrence 35
  norm_num only [Nat.reduceAdd,val35,val36,val38,val39,val40,val41,val42] at h
  linarith

theorem val44 : a 44 = 51472976029103204 := by
  have h := recurrence 36
  norm_num only [Nat.reduceAdd,val36,val37,val39,val40,val41,val42,val43] at h
  linarith

theorem val45 : a 45 = 126007852409538023 := by
  have h := recurrence 37
  norm_num only [Nat.reduceAdd,val37,val38,val40,val41,val42,val43,val44] at h
  linarith

theorem val46 : a 46 = 308472136137032529 := by
  have h := recurrence 38
  norm_num only [Nat.reduceAdd,val38,val39,val41,val42,val43,val44,val45] at h
  linarith

theorem val47 : a 47 = 755151817554803748 := by
  have h := recurrence 39
  norm_num only [Nat.reduceAdd,val39,val40,val42,val43,val44,val45,val46] at h
  linarith

theorem val48 : a 48 = 1848641095096029825 := by
  have h := recurrence 40
  norm_num only [Nat.reduceAdd,val40,val41,val43,val44,val45,val46,val47] at h
  linarith

theorem val49 : a 49 = 4525545485062774157 := by
  have h := recurrence 41
  norm_num only [Nat.reduceAdd,val41,val42,val44,val45,val46,val47,val48] at h
  linarith

theorem val50 : a 50 = 11078711812534653687 := by
  have h := recurrence 42
  norm_num only [Nat.reduceAdd,val42,val43,val45,val46,val47,val48,val49] at h
  linarith

end
end GraphBell
