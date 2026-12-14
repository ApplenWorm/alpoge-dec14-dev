import P.M50774

namespace w439130.v274497
open w439130.V.v817492

section w177257
variable {M x y i j : ℕ}

private theorem w720961 (hM : 2 ≤ M) (hx : x ≤ M ^ i) (hy : y ≤ M ^ j) :
    x + y ≤ M ^ (max i j + 1) := by
  have h1 : M ^ i ≤ M ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : M ^ j ≤ M ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have h3 : 2 * M ^ max i j ≤ M ^ max i j * M := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ hM
  rw [pow_succ]
  omega

private theorem w303803 (hx : x ≤ M ^ i) (hy : y ≤ M ^ j) : x * y ≤ M ^ (i + j) :=
  (pow_add M i j).symm ▸ Nat.mul_le_mul hx hy

private theorem w389053 (hx : x ≤ M ^ i) (j : ℕ) : x ^ j ≤ M ^ (i * j) :=
  (pow_mul M i j).symm ▸ Nat.pow_le_pow_left hx j

end w177257

section w057328
variable {a s : ℕ} {G : ℕ → ℕ}

private theorem v190449 (hG : w976274 a G) {b x E : ℕ} (hE : E ≤ 100) (hx : x ≤ (a + b + 2) ^ E) :
    x ≤ G b := by
  have w715732 : 100 ≤ (a + 10) ^ 2 := by
    have := Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2
    norm_num at this ⊢
    exact this
  calc x ≤ (a + b + 2) ^ E := hx
    _ ≤ (a + b + 2) ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right (by omega) (hE.trans w715732)
    _ ≤ G b := hG.2 b

private theorem w915896 (hG : w976274 a G) {x E : ℕ} (i : ℕ) (hE : E ≤ 100)
    (hx : x ≤ (a + G^[i] s + 2) ^ E) : x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact v190449 hG hE hx

private theorem w208898 (hG : w976274 a G) : Monotone fun i => G^[i] s := by
  refine monotone_nat_of_le_succ fun i => w915896 hG i (E := 1) (by norm_num) ?_
  rw [pow_one]
  omega

private theorem w245538 (hG : w976274 a G) {x i : ℕ} (hx : x ≤ G^[i] s) : G x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem w648878 {x i : ℕ} (hx : x ≤ G^[i] s) : x ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

private theorem w758435 {x i : ℕ} (hx : x ≤ G^[i] s) : x + 1 ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

private theorem w419118 {x i : ℕ} (hx : x ≤ a) : x ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

private theorem w888248 {x i : ℕ} (hx : x ≤ 4) : x ≤ (a + G^[i] s + 2) ^ 2 := by
  have := Nat.pow_le_pow_left (show 2 ≤ a + G^[i] s + 2 by omega) 2
  norm_num at this
  omega

private theorem w894814 {i : ℕ} : 8 ≤ (a + G^[i] s + 2) ^ 3 := by
  have := Nat.pow_le_pow_left (show 2 ≤ a + G^[i] s + 2 by omega) 3
  norm_num at this
  exact this

end w057328

theorem w313507 : w882362 := by
  intro a G G' hS s n k c N hn hk hc hN
  have hG : w976274 a G := hS.1
  have mono := w208898 (s := s) hG
  have hs0 : s ≤ G^[0] s := le_rfl
  have w532320 : k ≤ G^[0] s := hk
  have w583986 : s + a ≤ G^[1] s :=
    w915896 hG 0 (by norm_num) (w720961 (by omega) (w648878 hs0) (w419118 le_rfl))
  have w169979 : s + n * k ≤ G^[1] s :=
    w915896 hG 0 (by norm_num) (w720961 (by omega) (w648878 hs0)
      (w303803 (w419118 hn) (w648878 w532320)))
  have w322309 : G (s + a) ≤ G^[2] s := w245538 hG w583986
  have w215840 : G (s + n * k) ≤ G^[2] s := w245538 hG w169979
  have w719467 : s + a ≤ G^[2] s := w583986.trans (mono (by norm_num))
  have w053627 : k ≤ G^[2] s := w532320.trans (mono (by norm_num))
  have w643057 : 2 ≤ a + G^[2] s + 2 := by omega
  have p1 : 1 ≤ (a + G^[2] s + 2) ^ 0 := by simp
  have pS := w648878 (a := a) w719467
  have w477871 := w758435 (a := a) w719467
  have w076372 := w648878 (a := a) w322309
  have ta := w303803 w076372 (w389053 w477871 2)
  have w525304 := w720961 w643057 (w720961 w643057 p1 ta) (w303803 pS w477871)
  have w654577 := w720961 w643057 (w303803 w477871 w525304) ta
  have hq3 : V.w618655.v477383.w467986.w241222 G (s + a) + (s + a) + n * k ≤ G^[3] s :=
    w915896 hG 2 (by norm_num) (w720961 w643057 (w720961 w643057 w654577 pS)
      (w303803 (w419118 hn) (w648878 w053627)))
  have w592672 : G (s + n * k) + (s + a) ≤ G^[3] s :=
    w915896 hG 2 (by norm_num) (w720961 w643057 (w648878 w215840) pS)
  have w880662 : N ≤ G^[4] s := hN.trans (w245538 hG hq3)
  have w500167 : G (G (s + n * k) + (s + a)) ≤ G^[4] s := w245538 hG w592672
  have w018678 : s + a ≤ G^[4] s := w583986.trans (mono (by norm_num))
  have w448171 : G (s + n * k) ≤ G^[4] s := w215840.trans (mono (by norm_num))
  have w122819 : s ≤ G^[4] s := hs0.trans (mono (by norm_num))
  have w148024 : c ≤ G^[4] s := hc.trans (hs0.trans (mono (by norm_num)))
  have w529457 : 2 ≤ a + G^[4] s + 2 := by omega
  have r1 : 1 ≤ (a + G^[4] s + 2) ^ 0 := by simp
  have w930464 := w758435 (a := a) w018678
  have w807948 := w648878 (a := a) w880662
  have w487051 : G (G (s + n * k) + (s + a)) + N + (s + a + 1) ^ 4 + G (s + n * k) +
      8 * (s + a + 1) ^ 2 ≤ G^[5] s :=
    w915896 hG 4 (by norm_num) (w720961 w529457 (w720961 w529457 (w720961 w529457
      (w720961 w529457 (w648878 w500167) w807948) (w389053 w930464 4)) (w648878 w448171))
      (w303803 w894814 (w389053 w930464 2)))
  have w582705 : c + 3 + (4 * N + 1) * s + 1 ≤ G^[5] s :=
    w915896 hG 4 (by norm_num) (w720961 w529457 (w720961 w529457 (w720961 w529457 (w648878 w148024)
      (w888248 (by norm_num))) (w303803 (w720961 w529457
        (w303803 (w888248 (by norm_num)) w807948) r1) (w648878 w122819))) r1)
  have w812342 := w245538 hG w487051
  have w558136 : c + 3 + (4 * N + 1) * s + 1 ≤ G^[6] s := w582705.trans (mono (by norm_num))
  have h7 := w915896 hG 6 (by norm_num) (w720961 (by omega) (w648878 w812342) (w648878 w558136))
  exact (h7.trans (mono (by norm_num : 7 ≤ 9))).trans (hS.2 s)

end w439130.v274497
