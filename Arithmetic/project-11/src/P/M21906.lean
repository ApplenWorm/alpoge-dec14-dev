import P.M06896
import P.M06157
import P.M67618

namespace w403962.w820376.w057328
open w439130

section w177257
variable {X x z a b : ℕ}

private theorem w851172 (h : x ≤ X ^ a) (h' : z ≤ X ^ b) : x * z ≤ X ^ (a + b) :=
  (Nat.mul_le_mul h h').trans_eq (pow_add X a b).symm

private theorem w003604 (h : x ≤ X ^ a) (k : ℕ) : x ^ k ≤ X ^ (a * k) :=
  (Nat.pow_le_pow_left h k).trans_eq (pow_mul X a k).symm

private theorem w223104 (hX : 2 ≤ X) (h : x ≤ X ^ a) (hab : a ≤ b) : x ≤ X ^ b :=
  h.trans (Nat.pow_le_pow_right (by omega) hab)

private theorem w234294 (hX : 2 ≤ X) (h : x ≤ X ^ a) (h' : z ≤ X ^ b) (hab : b ≤ a) :
    x + z ≤ X ^ (a + 1) := by
  have h₁ := w223104 hX h' hab
  have h₂ : 2 * X ^ a ≤ X ^ (a + 1) := by
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ hX
  omega

private theorem w344285 (hX : 2 ≤ X) (h : x ≤ X ^ a) : x + 1 ≤ X ^ (a + 1) :=
  w234294 hX h (b := 0) (by simp) (Nat.zero_le a)

private theorem w296021 (hX : 2 ≤ X) (h : x ≤ 2 ^ a) : x ≤ X ^ a :=
  h.trans (Nat.pow_le_pow_left hX a)

end w177257

private theorem w937892 (k : ℕ) : w693281.w713114 k ≤ (k + 2) ^ 23 := by
  have hX : 2 ≤ k + 2 := by omega
  have h₁ : k + 1 ≤ (k + 2) ^ 1 := by simp
  have h₂ : k + 2 ≤ (k + 2) ^ 1 := by simp
  have hR : w693281.w269377 k k ≤ (k + 2) ^ 14 := by
    unfold w693281.w269377
    exact w223104 hX (w851172 (w851172
      (w296021 hX (show 128 ≤ 2 ^ 7 by norm_num)) (w003604 h₂ 2))
      (w003604 h₂ 5))
      (by norm_num)
  have hN : w693281.w926116 k ≤ (k + 2) ^ 9 := by
    unfold w693281.w926116
    exact w223104 hX (w851172 (w296021 hX (show 16 ≤ 2 ^ 4 by norm_num))
      (w003604 h₂ 5)) (by norm_num)
  have hT : w693281.w153122 k ≤ (k + 2) ^ 7 := by
    unfold w693281.w153122
    exact w223104 hX (w851172 (w296021 hX (show 16 ≤ 2 ^ 4 by norm_num))
      (w003604 h₁ 3)) (by norm_num)
  have hS : w693281.w269377 k k + w693281.w926116 k +
      w693281.w153122 k ≤ (k + 2) ^ 16 :=
    w234294 hX (w234294 hX hR hN (by norm_num)) hT (by norm_num)
  unfold w693281.w713114
  exact w223104 hX (w851172 (w851172
    (w296021 hX (show 32 ≤ 2 ^ 5 by norm_num)) (w003604 h₁ 2)) hS) (by norm_num)

private theorem w889284 {b v : ℕ} (w573381 : 2 ≤ v) (hb : b ≤ 30 * v ^ 5) :
    w873140.w879222 b ^ 2 ≤ 85 * v := by
  have h₁ : v ^ 5 ≤ 2 ^ (v * 5) :=
    (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 5).trans_eq (pow_mul 2 v 5).symm
  have h₂ : 6 * b ≤ 2 ^ (8 + v * 5) := by
    rw [pow_add]
    have : 6 * b ≤ 256 * v ^ 5 := by omega
    exact this.trans (Nat.mul_le_mul_left _ h₁)
  have := w873140.w042108 h₂
  omega

private theorem w966690 {X v c n E : ℕ} (w573381 : 2 ≤ v) (w992246 : v ≤ X)
    (hc : c ≤ 30 * v ^ 4) (hn : n ≤ v) (hE : E ≤ X ^ (3136 * v)) :
    w873140.w885786 c n E ≤ X ^ (400000 * v ^ 8) := by
  have hX : 2 ≤ X := w573381.trans w992246
  have w621878 : c * n ≤ 30 * v ^ 5 :=
    (Nat.mul_le_mul hc hn).trans_eq (by ring)
  have hd := w889284 w573381 w621878
  have hl : Nat.log 2 n + 2 ≤ 2 * v := by have := Nat.log_le_self 2 n; omega
  have e₁ : c * (Nat.log 2 n + 2) * n ^ 2 * w873140.w879222 (c * n) ^ 2 ≤ 5100 * v ^ 8 :=
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hc hl) (Nat.pow_le_pow_left hn 2)) hd).trans_eq
      (by ring)
  have w685584 : v ≤ X ^ 1 := by simpa using w992246
  have w755849 : n ≤ X ^ 1 := by simpa using hn.trans w992246
  have h₁ : 4 * 2 ^ (c * (Nat.log 2 n + 2) * n ^ 2 * w873140.w879222 (c * n) ^ 2) ≤
      X ^ (2 + 5100 * v ^ 8) :=
    w851172 (w296021 hX (show 4 ≤ 2 ^ 2 by norm_num))
      (w296021 hX (Nat.pow_le_pow_right two_pos e₁))
  have hd' : w873140.w879222 (c * n) ^ 2 ≤ X ^ (7 + 1) :=
    hd.trans (w851172 (w296021 hX (show 85 ≤ 2 ^ 7 by norm_num)) w685584)
  have w496698 : v ^ 5 ≤ X ^ (1 * 5) := w003604 w685584 5
  have w338332 : c * n ≤ X ^ (5 + 1 * 5) :=
    w621878.trans (w851172 (w296021 hX (show 30 ≤ 2 ^ 5 by norm_num)) w496698)
  have h₂ : 128 * n ^ 3 * w873140.w879222 (c * n) ^ 2 * (c * n) ^ 4 * E ^ 4 ≤
      X ^ (12600 * v) :=
    w223104 hX (w851172 (w851172 (w851172 (w851172
      (w296021 hX (show 128 ≤ 2 ^ 7 by norm_num)) (w003604 w755849 3)) hd')
      (w003604 w338332 4)) (w003604 hE 4)) (by omega)
  have e₂ : 12600 * v * (c * n) ≤ 378000 * v ^ 6 :=
    (Nat.mul_le_mul_left _ w621878).trans_eq (by ring)
  have h₃ := w223104 hX (w003604 h₂ (c * n)) e₂
  have w906876 : v ^ 6 ≤ v ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have w503594 : 1 ≤ v ^ 8 := Nat.one_le_pow _ _ (by omega)
  unfold w873140.w885786
  exact w223104 hX (w851172 h₁ h₃) (by omega)

private theorem w742490 {X v n m : ℕ} (w573381 : 2 ≤ v) (w992246 : v ≤ X) (hn : n ≤ v)
    (hm : m ≤ X ^ (1000000 * v ^ 8)) :
    w873140.w257939 n m ≤ X ^ (816200000000000 * v ^ 9) := by
  have hX : 2 ≤ X := w573381.trans w992246
  have w614429 : v ^ 2 ≤ v ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have w503594 : 1 ≤ v ^ 8 := Nat.one_le_pow _ _ (by omega)
  have hn2 : n ^ 2 ≤ v ^ 2 := Nat.pow_le_pow_left hn 2
  have h₁ : (100 * m ^ 3) ^ 200 * 3 ^ (100 * n ^ 2) ≤ X ^ (700000000 * v ^ 8) :=
    w223104 hX (w851172 (w003604 (w851172
      (w296021 hX (show 100 ≤ 2 ^ 7 by norm_num)) (w003604 hm 3)) 200)
      (w003604 (w296021 hX (show 3 ≤ 2 ^ 2 by norm_num)) _)) (by omega)
  have ho : E.w969710.v533259 n * 530 ≤ 1166000 * v := by
    unfold E.w969710.v533259 w847092
    omega
  have e : 700000000 * v ^ 8 * (E.w969710.v533259 n * 530) ≤ 816200000000000 * v ^ 9 :=
    (Nat.mul_le_mul_left _ ho).trans_eq (by ring)
  unfold w873140.w257939
  exact w223104 hX (w003604 h₁ _) e

private theorem w744667 {y s n k : ℕ} (hs : s ≤ y) (hn : n ≤ y) (hyk : y ≤ k) :
    (w873140.w761092 w873140.w257939 (y ^ 2 + 1) s n (w693281.w713114
        k) + 1) * w693281.w713114 k ≤
      (k + 2) ^ (y + 2) ^ 100 := by
  set X := k + 2 with w836095
  set v := y + 2 with w826706
  have hX : 2 ≤ X := by omega
  have w573381 : 2 ≤ v := by omega
  have w992246 : v ≤ X := by omega
  have hK := w937892 k
  rw [← w836095] at hK
  have w626395 : v ≤ v ^ 6 := Nat.le_self_pow (by norm_num) v
  have w314798 : v ^ 6 ≤ v ^ 9 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have w906876 : v ^ 6 ≤ v ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have w503594 : 1 ≤ v ^ 8 := Nat.one_le_pow _ _ (by omega)
  have w245331 : v ^ 8 ≤ v ^ 9 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have w160421 : 1 ≤ v ^ 9 := Nat.one_le_pow _ _ (by omega)
  have hA : (4 * s + 2) * (y ^ 2 + 1) ≤ 6 * v ^ 3 :=
    (Nat.mul_le_mul (show 4 * s + 2 ≤ 6 * v by omega)
      (show y ^ 2 + 1 ≤ v ^ 2 by nlinarith)).trans_eq
      (by ring)
  have hc : (2 * s + 3) * ((4 * s + 2) * (y ^ 2 + 1)) ≤ 30 * v ^ 4 :=
    (Nat.mul_le_mul (show 2 * s + 3 ≤ 5 * v by omega) hA).trans_eq (by ring)
  have hk₁ : 1000 * w693281.w713114 k ^ 8 ≤ X ^ (10 + 23 * 8) :=
    w851172 (w296021 hX (show 1000 ≤ 2 ^ 10 by norm_num)) (w003604 hK 8)
  have hY : 2 * (1000 * w693281.w713114 k ^ 8) + 2 ≤ X ^ 196 :=
    w223104 hX (w234294 hX (w851172 (show 2 ≤ X ^ 1 by simpa using hX) hk₁)
      (show 2 ≤ X ^ 1 by simpa using hX) (by norm_num)) (by norm_num)
  set k₁ := 1000 * w693281.w713114 k ^ 8 with w299171
  set a₁ := (4 * s + 2) * (y ^ 2 + 1) with w701350
  have eT : 196 * ((4 * s + 14) * ((2 * s + 3) * a₁ * n) + 10 * (s + 2)) ≤ 109760 * v ^ 6 := by
    have : (4 * s + 14) * ((2 * s + 3) * a₁ * n) ≤ 540 * v ^ 6 :=
      (Nat.mul_le_mul (show 4 * s + 14 ≤ 18 * v by omega) (Nat.mul_le_mul (Nat.mul_le_mul
        (show 2 * s + 3 ≤ 5 * v by omega) hA) (show n ≤ v by omega))).trans_eq (by ring)
    omega
  have hT : w564828.w783123 a₁ s n k₁ ≤ X ^ (109760 * v ^
      6) := by
    unfold w564828.w783123
    exact w223104 hX (w003604 hY _) eT
  have hE : w873140.w673512 s k₁ ≤ X ^ (3136 * v) := by
    unfold w873140.w673512
    exact w223104 hX (w003604 hY _) (by omega)
  have hD := w966690 (n := n) w573381 w992246 hc (by omega) hE
  have hm : (w564828.w783123 a₁ s n k₁ + 1) *
      w873140.w885786 ((2 * s + 3) * a₁) n (w873140.w673512 s k₁) ^ 2 ≤
      X ^ (1000000 * v ^ 8) :=
    w223104 hX (w851172 (w344285 hX hT) (w003604 hD 2)) (by omega)
  have hL := w742490 (n := n) w573381 w992246 (by omega) hm
  have hloc : w873140.w262951 (w873140.w693083 w873140.w257939) a₁ s n k₁ ≤
      X ^ (817000000000000 * v ^ 9) := by
    unfold w873140.w262951 w873140.w693083
    exact w223104 hX (w851172 (w344285 hX hL) hT) (by omega)
  have hB : w873140.w761092 w873140.w257939 (y ^ 2 + 1) s n
      (w693281.w713114 k) ≤
      X ^ (1636000000000000 * v ^ 9) := by
    change (10 ^ 4 * w693281.w713114 k ^ 8 *
      (w873140.w262951 (w873140.w693083 w873140.w257939) a₁ s n k₁ + 1)) ^ 2 ≤ _
    exact w223104 hX (w003604 (w851172 (w851172
      (w296021 hX (show 10 ^ 4 ≤ 2 ^ 14 by norm_num)) (w003604 hK 8))
      (w344285 hX hloc)) 2) (by omega)
  have hfin : 2 ^ 51 * v ^ 9 ≤ v ^ 100 :=
    calc 2 ^ 51 * v ^ 9 ≤ v ^ 91 * v ^ 9 := Nat.mul_le_mul_right _
          ((Nat.pow_le_pow_left w573381 51).trans (Nat.pow_le_pow_right (by omega) (by norm_num)))
      _ = v ^ 100 := by ring
  norm_num at hfin
  exact w223104 hX (w851172 (w344285 hX hB) hK) (by omega)

private theorem w211048 {a : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) (b : ℕ) : b ≤ G b := by
  have h : b ≤ w522146 a b := by
    unfold w522146
    exact (show b ≤ a + b + 2 by omega).trans (Nat.le_self_pow (by positivity) _)
  exact h.trans (hG.2 b)

private theorem w194468 {G : ℕ → ℕ} (h : ∀ b, b ≤ G b) : ∀ m b, b ≤ G^[m] b
  | 0, _ => le_rfl
  | m + 1, b => by
    rw [Function.iterate_succ_apply']
    exact (w194468 h m b).trans (h _)

private theorem w718078 {a : ℕ} {G G' : ℕ → ℕ} (h : v155653 a G G') (y : ℕ) :
    (y + 2) ^ 100 ≤ G' y := by
  have h₁ : (y + 2) ^ 100 ≤ w522146 a y := by
    unfold w522146
    exact (Nat.pow_le_pow_left (show y + 2 ≤ a + y + 2 by omega) 100).trans
      (Nat.pow_le_pow_right (by omega)
        (le_trans (by norm_num) (Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2)))
  have h₂ : G y ≤ G^[9] y := by
    rw [Function.iterate_succ_apply]
    exact w194468 (w211048 h.1) 8 _
  exact h₁.trans ((h.1.2 y).trans (h₂.trans (h.2 y)))

private theorem w364819 {y k : ℕ} (hyk : y ≤ k) : y ^ 2 + 1 ≤
    w693281.w713114 k := by
  have hS : 1 ≤ w693281.w269377 k k + w693281.w926116 k +
      w693281.w153122 k := by
    have : 0 < w693281.w153122 k :=
        by unfold w693281.w153122; positivity
    omega
  have h : (k + 1) ^ 2 ≤ w693281.w713114 k := by
    unfold w693281.w713114
    calc (k + 1) ^ 2 = 1 * (k + 1) ^ 2 * 1 := by ring
      _ ≤ 32 * (k + 1) ^ 2 * (w693281.w269377     k k +
          w693281.w926116 k + w693281.w153122     k) := by
            gcongr; omega
  exact le_trans (by nlinarith) h

theorem w359745 : w066587 := by
  unfold w066587 w426908 w475745
  intro w245801 pass a G G' step d ι κ _ _ n s y k hy hyk hn
  have hι : Fintype.card ι ≤ y := by omega
  have hκ : Fintype.card κ ≤ y := by omega
  have hd : d ≤ y := by omega
  have hny : n ≤ y := by omega
  have hs : s ≤ y := by omega
  have w966832 : k ≤ w693281.w713114 k := (Nat.le_self_pow
      (by norm_num) k).trans (w693281.w103461 k)
  have hA := w364819 hyk
  have w728137 : ∀ {α : Type} [Fintype α], Fintype.card α ≤ y →
      Fintype.card (α × Fin d) ≤ y ^ 2 + 1 := fun {α} _ h => by
    rw [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.mul_le_mul h hd]
  have hC := w245801 (ι × Fin d) (κ × Fin d) Unit n s (y ^ 2 + 1)
      (w693281.w713114 k) (w728137 hι) (w728137 hκ)
    (by rw [Fintype.card_unit]; omega) (by omega) hA hn (hny.trans (hyk.trans w966832))
    (hs.trans (hyk.trans w966832))
  have hO := pass.2 d ι κ n s k _ _ (hι.trans hyk) (hκ.trans hyk) (hd.trans hyk) hn (hny.trans hyk)
    (hs.trans hyk) hC
  have hB := (w744667 hs hny hyk).trans
    (Nat.pow_le_pow_right (by omega) (w718078 step y))
  have pos : 0 < w693281.w713114 k := by
    unfold w693281.w713114 w693281.w926116
    positivity
  exact w560503.w942365 hO
    ((Nat.le_succ _).trans ((Nat.le_mul_of_pos_right _ pos).trans hB)) hB

end w403962.w820376.w057328
