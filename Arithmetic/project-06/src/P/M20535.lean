import P.M05927
import P.M64282

noncomputable section
namespace w439130.w335420
open w351061 w439130.V w439130.V.w618655 w439130.V.w121505 w439130.w777336.w007911

namespace w670162

variable {P a b u v k g x : ℕ}

theorem w369171 (hP : 2 ≤ P) (ha : a ≤ P ^ u) (hb : b ≤ P ^ v) (hu : 1 ≤ u) (w573381 : 1 ≤ v) :
    a + b ≤ P ^ (u + v) := by
  have h1 : 2 ≤ P ^ u := hP.trans (Nat.le_self_pow (by omega) P)
  have h2 : 2 ≤ P ^ v := hP.trans (Nat.le_self_pow (by omega) P)
  rw [pow_add]
  nlinarith

theorem w851172 (ha : a ≤ P ^ u) (hb : b ≤ P ^ v) : a * b ≤ P ^ (u + v) := by
  rw [pow_add]
  exact Nat.mul_le_mul ha hb

theorem w003604 (ha : a ≤ P ^ u) (k : ℕ) : a ^ k ≤ P ^ (u * k) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left ha k

theorem w747136 (hP : 2 ≤ P) {h y : ℕ} (ha : a ≤ w719260 h y) : a ≤ P ^ w719260 h y :=
  ha.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hP _))

theorem w019320 (hP : 2 ≤ P) {h y : ℕ} (ha : a ≤ w719260 h y) : 2 ^ a ≤ P ^ w719260 h y :=
  (Nat.pow_le_pow_right (by norm_num) ha).trans (Nat.pow_le_pow_left hP _)

theorem w524158 (h y : ℕ) : 1 ≤ w719260 (h + 1) y := by
  change 1 ≤ 2 ^ w719260 h y
  exact Nat.one_le_two_pow

theorem w605068 (hP : 2 ≤ P) {h y y' z : ℕ} (ha : a ≤ P ^ w719260 (h + 1) y)
    (hb : b ≤ P ^ w719260 (h + 1) y') (hyz : y + 1 ≤ z) (w374205 : y' + 1 ≤ z) : a + b ≤ P ^ w719260 (h + 1) z :=
  (w369171 hP ha hb (w524158 h y) (w524158 h y')).trans
    (Nat.pow_le_pow_right (by omega) (w518564 le_rfl le_rfl hyz w374205))

theorem w620558 (hP : 2 ≤ P) {h y y' z : ℕ} (ha : a ≤ P ^ w719260 (h + 1) y)
    (hb : b ≤ P ^ w719260 (h + 1) y') (hyz : y + 1 ≤ z) (w374205 : y' + 1 ≤ z) : a * b ≤ P ^ w719260 (h + 1) z :=
  (w851172 ha hb).trans (Nat.pow_le_pow_right (by omega) (w518564 le_rfl le_rfl hyz w374205))

theorem w653024 (hP : 2 ≤ P) {h y y' z : ℕ} (ha : a ≤ P ^ w719260 (h + 2) y) (hk : k ≤ w719260 (h + 2) y')
    (hyz : y + 1 ≤ z) (w374205 : y' + 1 ≤ z) : a ^ k ≤ P ^ w719260 (h + 2) z :=
  (w003604 ha k).trans (Nat.pow_le_pow_right (by omega)
    ((Nat.mul_le_mul_left _ hk).trans (w383766 le_rfl le_rfl hyz w374205)))

theorem w064178 (h a b : ℕ) : w719260 (h + 1) a + w719260 (h + 1) b ≤ w719260 (h + 1) (a + b + 1) :=
  w518564 le_rfl le_rfl (by omega) (by omega)

theorem w885851 {p e : ℕ} (h : p ≤ 2 ^ e) : Nat.log 2 p ≤ e :=
  (Nat.log_mono_right h).trans_eq (Nat.log_pow (by norm_num) e)

theorem w460190 (N : ℕ+) (S : ℕ) : ((w630835 N S : ℕ+) : ℕ) = ((N : ℕ) * (2 ^ S).factorial) ^ S := by
  simp only [w630835, PNat.pow_coe, PNat.mul_coe]
  try rfl

theorem w688582 {N : ℕ+} {e : ℕ} (hN : (N : ℕ) ≤ 2 ^ e) (S : ℕ) :
    ((w630835 N S : ℕ+) : ℕ) ≤ 2 ^ ((e + S * 2 ^ S) * S) := by
  rw [w460190, pow_mul, pow_add, pow_mul]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul hN (Nat.factorial_le_pow _)) S

theorem w637110 {A B C D : ℕ+} {a b c d : ℕ} (n : ℕ) (hA : (A : ℕ) ≤ 2 ^ a) (hB : (B : ℕ) ≤ 2 ^ b)
    (hC : (C : ℕ) ≤ 2 ^ c) (hD : (D : ℕ) ≤ 2 ^ d) : ((A * (B ^ n * C) * D : ℕ+) : ℕ) ≤ 2 ^ (a + (b * n + c) + d) := by
  simp only [PNat.mul_coe, PNat.pow_coe]
  rw [pow_add, pow_add, pow_add, pow_mul]
  exact Nat.mul_le_mul (Nat.mul_le_mul hA (Nat.mul_le_mul (Nat.pow_le_pow_left hB n) hC)) hD

theorem w150150 (hX : v538031 g + w353121 (g + 1) 2 = x) : x = (10 ^ 10 + 10 ^ 6) * (g + 2) ^ 2 := by
  rw [← hX, v538031, w353121]
  ring

theorem w608361 (hX : v538031 g + w353121 (g + 1) 2 = x) :
    10 ^ 6 ≤ x ∧ g + 1 ≤ x ∧ ∀ a, g ≤ a → x + 3 * a + 100 ≤ 10 ^ 11 * (a + 1) ^ 2 := by
  have e := w150150 hX
  have hp : g + 2 ≤ (g + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
  refine ⟨by rw [e]; nlinarith, by rw [e]; nlinarith, fun a ha => ?_⟩
  have h1 : (g + 2) ^ 2 ≤ 4 * (a + 1) ^ 2 := by nlinarith
  have h2 : 3 * a + 100 ≤ 100 * (a + 1) ^ 2 := by nlinarith
  rw [e]
  generalize (g + 2) ^ 2 = p at h1 ⊢
  generalize (a + 1) ^ 2 = s at h1 h2 ⊢
  linarith

theorem w140324 (hX : v538031 g + w353121 (g + 1) 2 = x) :
    10 ^ 15 ≤ w719260 2 x ∧ (0 + 11) ^ (2 * 9) ≤ w719260 2 x := by
  have h := (w608361 hX).1
  have w008945 : 2 ^ 64 ≤ w719260 1 x := Nat.pow_le_pow_right (n := 2) (by norm_num) (show 64 ≤ x by omega)
  exact ⟨w665203 (h := 1) ((by norm_num : 10 ^ 15 ≤ 2 ^ 64).trans w008945) (by norm_num) le_rfl,
    w665203 (h := 1) ((by norm_num : (0 + 11) ^ (2 * 9) ≤ 2 ^ 64).trans w008945) (by norm_num) le_rfl⟩

theorem w078949 (hX : v538031 g + w353121 (g + 1) 2 = x) : g + 1 + w353121 (g + 1) 5 ≤ w719260 1 x := by
  have e := w150150 hX
  have hm : g + 2 < 2 ^ (g + 2) := Nat.lt_two_pow_self
  have h1 : 1000 * (g + 2) ≤ 2 ^ (10 + (g + 2)) := by
    rw [pow_add]
    exact Nat.mul_le_mul (by norm_num) hm.le
  have h5 : (1000 * (g + 2)) ^ 5 ≤ 2 ^ ((10 + (g + 2)) * 5) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left h1 5
  have hg : g + 1 ≤ (1000 * (g + 2)) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
  have hsum : g + 1 + (1000 * (g + 2)) ^ 5 ≤ 2 ^ ((10 + (g + 2)) * 5 + 1) := by
    have e2 : 2 ^ ((10 + (g + 2)) * 5 + 1) = 2 ^ ((10 + (g + 2)) * 5) * 2 := pow_succ _ _
    omega
  have hx : (10 + (g + 2)) * 5 + 1 ≤ x := by rw [e]; nlinarith
  change g + 1 + (1000 * (g + 1 + 1)) ^ 5 ≤ 2 ^ x
  exact hsum.trans (Nat.pow_le_pow_right (by norm_num) hx)

theorem w448514 (hX : v538031 g + w353121 (g + 1) 2 = x) : size (g + 1 + w353121 (g + 1) 5) ≤ w719260 3 x :=
  (w124848 2 (w078949 hX)).trans_eq (w403969 1 x 2)

theorem w211531 (hX : v538031 g + w353121 (g + 1) 2 = x) : w953988 g = w719260 2 x := by
  rw [w953988, hX]
  rfl

theorem v894845 (hX : v538031 g + w353121 (g + 1) 2 = x) : v301926 g ≤ w719260 3 (x + 1) := by
  rw [v301926, w211531 hX]
  exact w738383 (w676935 le_rfl le_rfl)

theorem w545810 (hX : v538031 g + w353121 (g + 1) 2 = x) (hk : k ≤ 5) :
    size (v301926 g + w353121 (v301926 g) k) ≤ w719260 5 (x + 7) := by
  have hR := v894845 hX
  have w911673 := (w608361 hX).1
  generalize v301926 g = R at hR ⊢
  rw [w353121]
  have hR1 : R + 1 ≤ w719260 3 (x + 2) := w676935 hR le_rfl
  have w850987 : 1000 ≤ w719260 3 x := w768498 (by omega)
  have hm : 1000 * (R + 1) ≤ w719260 3 (x + 3) := w383766 w850987 hR1 (by omega) (by omega)
  have w304552 := w383766 hm hm (by omega : x + 3 + 1 ≤ x + 4) (by omega)
  have w220255 := w383766 w304552 w304552 (by omega : x + 4 + 1 ≤ x + 5) (by omega)
  have w390114 : (1000 * (R + 1)) ^ 5 ≤ w719260 3 (x + 6) := by
    calc (1000 * (R + 1)) ^ 5 = 1000 * (R + 1) * (1000 * (R + 1)) * (1000 * (R + 1) * (1000 * (R + 1))) *
          (1000 * (R + 1)) := by ring
      _ ≤ w719260 3 (x + 6) := w383766 w220255 hm (by omega) (by omega)
  have w062960 : (1000 * (R + 1)) ^ k ≤ w719260 3 (x + 6) := (Nat.pow_le_pow_right (by omega) hk).trans w390114
  have hs : R + (1000 * (R + 1)) ^ k ≤ w719260 3 (x + 7) := w518564 hR w062960 (by omega) (by omega)
  exact (w124848 2 hs).trans_eq (w403969 3 (x + 7) 2)

theorem w612357 (hX : v538031 g + w353121 (g + 1) 2 = x) : ((w991152 g : ℕ+) : ℕ) ≤ 2 ^ w719260 4 (x + 2) := by
  rw [w991152]
  refine (w688582 (e := 0) (by simp) _).trans (Nat.pow_le_pow_right (by norm_num) ?_)
  have hS := w448514 hX
  generalize size (g + 1 + w353121 (g + 1) 5) = S at hS ⊢
  have w224482 : S ≤ w719260 4 x := w665203 hS (by norm_num) le_rfl
  have h2 : 2 ^ S ≤ w719260 4 x := w738383 hS
  rw [Nat.zero_add]
  exact w383766 (w383766 (z := x + 1) w224482 h2 (by omega) (by omega)) w224482 (by omega) (by omega)

theorem w663952 {e S y : ℕ} (he : e ≤ w719260 6 y) (hS : S ≤ w719260 5 y) : (e + S * 2 ^ S) * S ≤ w719260 6 (y + 3) := by
  have w214926 : S ≤ w719260 6 y := w665203 hS (by norm_num) le_rfl
  have h2 : 2 ^ S ≤ w719260 6 y := w738383 hS
  have h3 : S * 2 ^ S ≤ w719260 6 (y + 1) := w383766 w214926 h2 (by omega) (by omega)
  have h4 : e + S * 2 ^ S ≤ w719260 6 (y + 2) := w518564 he h3 (by omega) (by omega)
  exact w383766 h4 w214926 (by omega) (by omega)

theorem w622475 (hX : v538031 g + w353121 (g + 1) 2 = x) : Nat.log 2 (w815504 g : ℕ) ≤ w719260 6 (x + 13) := by
  have hC := w612357 hX
  have hg := (w608361 hX).2.1
  have w224482 := w545810 hX (k := 4) (by norm_num)
  have w383785 := w545810 hX (k := 5) (by norm_num)
  have hS0 : size (g + 1 + w353121 (g + 1) 5) ≤ w719260 5 (x + 7) :=
    w665203 (w448514 hX) (by norm_num) (by omega)
  have w312752 : w719260 4 (x + 2) ≤ w719260 6 (x + 7) := w665203 le_rfl (by norm_num) (by omega)
  apply w885851
  rw [w815504]
  refine (w637110 (g + 1) (w688582 hC _) hC (w688582 hC _) (w688582 hC _)).trans
    (Nat.pow_le_pow_right (by norm_num) ?_)
  have w033666 := w663952 w312752 w224482
  have w574061 := w663952 w312752 w383785
  have e0 := w663952 w312752 hS0
  have w376090 : w719260 4 (x + 2) * (g + 1) ≤ w719260 6 (x + 8) :=
    w383766 w312752 (w768498 (y := x) (by omega)) (by omega) (by omega)
  exact w518564 (w518564 (z := x + 12) w033666 (w518564 (z := x + 11) w376090 w574061 (by omega) (by omega))
    (by omega) (by omega)) e0 (by omega) (by omega)

theorem v159485 (hX : v538031 g + w353121 (g + 1) 2 = x) :
    size (v301926 g + w353121 (v301926 g) 3) + 2 * Nat.log 2 (w815504 g : ℕ) + 4 ≤ w719260 6 (x + 16) := by
  have w911673 := (w608361 hX).1
  have h1 : size (v301926 g + w353121 (v301926 g) 3) ≤ w719260 6 (x + 7) :=
    w665203 (w545810 hX (k := 3) (by norm_num)) (by norm_num) le_rfl
  have h2 : 2 * Nat.log 2 (w815504 g : ℕ) ≤ w719260 6 (x + 14) :=
    w383766 (w768498 (y := x) (by omega)) (w622475 hX) (by omega) (by omega)
  have h3 := w518564 h1 h2 (by omega : x + 7 + 1 ≤ x + 15) (by omega)
  exact w518564 h3 (w768498 (by omega) : 4 ≤ w719260 6 x) (by omega) (by omega)

theorem w857955 (hX : v538031 g + w353121 (g + 1) 2 = x) (n : ℕ) :
    2 ^ (w362116 g n + 1) ≤ (n + 2) ^ w719260 2 (x + 1) := by
  have h2 : 2 ≤ n + 2 := by omega
  have hl : 2 ^ Nat.log 2 (n + 1) ≤ n + 1 := Nat.pow_log_le_self 2 (by omega)
  have w667311 : 2 ^ (Nat.log 2 (n + 1) + 1 + 1) ≤ (n + 2) ^ 2 := by
    rw [pow_succ, pow_succ]
    nlinarith
  have hx : 2 ≤ x := by have := (w608361 hX).1; omega
  rw [w362116, w211531 hX, Nat.add_assoc, pow_add]
  refine (Nat.mul_le_mul (w019320 h2 le_rfl) w667311).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by omega) (w518564 (h := 1) le_rfl (w768498 hx) le_rfl le_rfl)

theorem w388369 (hF : v817492.w575420) (hX : v538031 g + w353121 (g + 1) 2 = x) (n : ℕ) :
    10 ^ 15 * (w333433 (v817492.w522146 0)^[9] g (w362116 g n) + 1) ^ 5 ≤ (n + 2) ^ w719260 2 (x + 10) := by
  obtain ⟨w911673, hg, -⟩ := w608361 hX
  obtain ⟨w147580, hE⟩ := w140324 hX
  have hP : 2 ≤ n + 2 := by omega
  have hβ : 2 ^ w362116 g n ≤ (n + 2) ^ w719260 2 (x + 1) :=
    (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)).trans (w857955 hX n)
  have hG := (hF 0).2.1 9 (2 ^ w362116 g n)
  rw [w333433]
  generalize 2 ^ w362116 g n = B at hβ hG ⊢
  generalize (0 + 11) ^ (2 * 9) = E at hE hG
  generalize (v817492.w522146 0)^[9] B = F at hG ⊢
  have hT : ∀ {c : ℕ}, c ≤ x → c ≤ (n + 2) ^ w719260 2 x := fun h => w747136 hP (w768498 h)
  have h1 : 0 + B + 2 ≤ (n + 2) ^ w719260 2 (x + 2) := by
    rw [Nat.zero_add]
    exact w605068 (h := 1) hP hβ (hT (by omega)) (by omega) (by omega)
  have h2 : F ≤ (n + 2) ^ w719260 2 (x + 3) := hG.trans (w653024 (h := 0) hP h1 hE (by omega) (by omega))
  have h3 : B * F ≤ (n + 2) ^ w719260 2 (x + 4) := w620558 (h := 1) hP hβ h2 (by omega) (by omega)
  have h4 : 1 + B * F ≤ (n + 2) ^ w719260 2 (x + 5) :=
    w605068 (h := 1) hP (hT (by omega)) h3 (by omega) (by omega)
  have h5 : B * (1 + B * F) ≤ (n + 2) ^ w719260 2 (x + 6) := w620558 (h := 1) hP hβ h4 (by omega) (by omega)
  have w458281 : g + B * (1 + B * F) ≤ (n + 2) ^ w719260 2 (x + 7) :=
    w605068 (h := 1) hP (hT (by omega)) h5 (by omega) (by omega)
  have h7 : g + B * (1 + B * F) + 1 ≤ (n + 2) ^ w719260 2 (x + 8) :=
    w605068 (h := 1) hP w458281 (hT (by omega)) (by omega) (by omega)
  have w376869 : (g + B * (1 + B * F) + 1) ^ 5 ≤ (n + 2) ^ w719260 2 (x + 9) :=
    w653024 (h := 0) hP h7 (w768498 (by omega) : 5 ≤ w719260 2 x) (by omega) (by omega)
  exact w620558 (h := 1) hP (w747136 hP w147580) w376869 (by omega) (by omega)

theorem w778085 {a y : ℕ} (h : 3 * a + 20 ≤ y) : 10 ^ 4 * (a + 1) ^ 3 ≤ w719260 1 y := by
  have h1 : a + 1 ≤ 2 ^ (a + 1) := Nat.lt_two_pow_self.le
  change 10 ^ 4 * (a + 1) ^ 3 ≤ 2 ^ y
  calc 10 ^ 4 * (a + 1) ^ 3 ≤ 2 ^ 14 * (2 ^ (a + 1)) ^ 3 :=
        Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left h1 3)
    _ = 2 ^ (14 + (a + 1) * 3) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ y := Nat.pow_le_pow_right (by norm_num) (by omega)

end w670162

open w670162 in
theorem w480770 : w335420.w670162 := by
  intro hF g n d c
  obtain ⟨x, hX⟩ : ∃ x, v538031 g + w353121 (g + 1) 2 = x := ⟨_, rfl⟩
  have hc : c ≤ w719260 6 (x + 16) := v159485 hX
  have hP : 2 ≤ n + 2 := by omega
  obtain ⟨w911673, -, w080981⟩ := w608361 hX
  have w313712 : 1 ≤ (n + 2) ^ w719260 2 x := w747136 hP (w524158 1 x)
  refine ⟨?_, ?_, ?_⟩
  · have hA := w388369 hF hX n
    have hr := w080981 g le_rfl
    rw [w548268, w323711]
    generalize 10 ^ 15 * (w333433 (v817492.w522146 0)^[9] g (w362116 g n) + 1) ^ 5 = A at hA ⊢
    have hB : w719260 3 (x + 16) ≤ (n + 2) ^ w719260 2 (x + 16) := w019320 hP le_rfl
    have hc3 : c ≤ w719260 3 (w719260 3 (x + 16)) := hc.trans_eq (w403969 3 (x + 16) 3).symm
    have hs : A + w719260 3 (x + 16) + 1 ≤ (n + 2) ^ w719260 2 (x + 18) :=
      w605068 (h := 1) hP (w605068 (h := 1) (z := x + 17) hP hA hB (by omega) (by omega)) w313712
        (by omega) (by omega)
    have hx : x + 18 ≤ 10 ^ 11 * (g + 1) ^ 2 := by linarith
    calc w719260 3 A + c ≤ w719260 3 A + w719260 3 (w719260 3 (x + 16)) := Nat.add_le_add_left hc3 _
      _ ≤ w719260 3 (A + w719260 3 (x + 16) + 1) := w064178 2 _ _
      _ ≤ _ := w124848 3 (hs.trans (Nat.pow_le_pow_right (by omega) (w124848 2 hx)))
  · have hr := w080981 (g + d) (by omega)
    obtain ⟨y, hY⟩ : ∃ y, x + 3 * (g + d) + 20 = y := ⟨_, rfl⟩
    have hu : 2 ^ (10 ^ 4 * (g + d + 1) ^ 3) ≤ w719260 2 y := w738383 (w778085 (by omega))
    have hβ : 2 ^ (w362116 g n + 1) ≤ (n + 2) ^ w719260 2 (y + 1) :=
      (w857955 hX n).trans (Nat.pow_le_pow_right (by omega) (w124848 2 (by omega)))
    have hdc : (d + 1) * c ≤ w719260 6 (y + 17) :=
      w383766 (w768498 (y := y) (by omega)) (hc.trans (w124848 6 (show x + 16 ≤ y + 16 by omega)))
        (by omega) (by omega)
    have hB : w719260 3 (y + 17) ≤ (n + 2) ^ w719260 2 (y + 17) := w019320 hP le_rfl
    have w220635 : 1 ≤ (n + 2) ^ w719260 2 y := w747136 hP (w524158 1 y)
    have hy : y + 19 ≤ 10 ^ 11 * (g + d + 1) ^ 2 := by linarith
    rw [w160121, w323711]
    generalize 10 ^ 4 * (g + d + 1) ^ 3 = u at hu ⊢
    generalize w362116 g n = β at hβ ⊢
    have hq : 2 ^ (2 ^ u * (β + 1)) ≤ (n + 2) ^ w719260 2 (y + 2) := by
      rw [Nat.mul_comm (2 ^ u), pow_mul]
      exact w653024 (h := 0) hP hβ hu (by omega) (by omega)
    have hs : 2 ^ (2 ^ u * (β + 1)) + w719260 3 (y + 17) + 1 ≤ (n + 2) ^ w719260 2 (y + 19) :=
      w605068 (h := 1) hP (w605068 (h := 1) (z := y + 18) hP hq hB (by omega) (by omega)) w220635
        (by omega) (by omega)
    have e : w719260 4 (2 ^ u * (β + 1)) = w719260 3 (2 ^ (2 ^ u * (β + 1))) := (w403969 1 _ 3).symm
    calc w719260 4 (2 ^ u * (β + 1)) + (d + 1) * c
        ≤ w719260 3 (2 ^ (2 ^ u * (β + 1))) + w719260 3 (w719260 3 (y + 17)) :=
          Nat.add_le_add e.le (hdc.trans_eq (w403969 3 (y + 17) 3).symm)
      _ ≤ w719260 3 (2 ^ (2 ^ u * (β + 1)) + w719260 3 (y + 17) + 1) := w064178 2 _ _
      _ ≤ _ := w124848 3 (hs.trans (Nat.pow_le_pow_right (by omega) (w124848 2 hy)))
  · rw [w323711, w995611]
    obtain ⟨s, hs⟩ : ∃ s, (g + d + 1) ^ 2 = s := ⟨_, rfl⟩
    have hs1 : g + 1 ≤ s := by
      rw [← hs]
      exact le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
    rw [hs]
    have hY : g + 1 ≤ w719260 2 (10 ^ 11 * s) := w768498 (by linarith)
    have hm : (g + 1) * w719260 2 (10 ^ 11 * s) ≤ w719260 2 (10 ^ 11 * s + 1) :=
      w383766 (h := 0) hY le_rfl le_rfl le_rfl
    have w512847 : 10 ^ 11 * s + 1 ≤ 10 ^ 12 * s := by linarith
    have hg2 : g + 2 ≤ 2 ^ (g + 1) := Nat.lt_two_pow_self
    have h3 : (g + 2) ^ w719260 2 (10 ^ 11 * s) ≤ w719260 3 (10 ^ 12 * s) := by
      change _ ≤ 2 ^ w719260 2 (10 ^ 12 * s)
      calc (g + 2) ^ w719260 2 (10 ^ 11 * s) ≤ (2 ^ (g + 1)) ^ w719260 2 (10 ^ 11 * s) := Nat.pow_le_pow_left hg2 _
        _ = 2 ^ ((g + 1) * w719260 2 (10 ^ 11 * s)) := (pow_mul 2 (g + 1) _).symm
        _ ≤ 2 ^ w719260 2 (10 ^ 12 * s) := Nat.pow_le_pow_right (by norm_num) (hm.trans (w124848 2 w512847))
    exact (w124848 3 h3).trans_eq (w403969 3 _ 3)

end w439130.w335420
