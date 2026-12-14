import P.M81933
import P.M62833
import P.M23272

namespace w439130.w078010.w889061.w626514

def v298554 (z x : ℕ) : Prop := x + 2 ≤ 2 ^ 2 ^ z

theorem w517290 (z : ℕ) : 2 ^ 2 ^ z * 2 ^ 2 ^ z = 2 ^ 2 ^ (z + 1) := by
  rw [pow_succ 2 z, mul_two, pow_add]

theorem v298554.mono {z z' x : ℕ} (h : v298554 z x) (hz : z ≤ z') : v298554 z' x :=
  h.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos hz))

theorem v298554.v558824 {z x y : ℕ} (h : v298554 z x) (hy : y ≤ x) : v298554 z y :=
  (Nat.add_le_add_right hy 2).trans h

theorem v298554.add {z a b : ℕ} (ha : v298554 z a) (hb : v298554 z b) : v298554 (z + 1) (a + b) := by
  unfold v298554 at *
  calc a + b + 2 ≤ (a + 2) * (b + 2) := by nlinarith
    _ ≤ 2 ^ 2 ^ z * 2 ^ 2 ^ z := Nat.mul_le_mul ha hb
    _ = 2 ^ 2 ^ (z + 1) := w517290          z

theorem v298554.mul {z a b : ℕ} (ha : v298554 z a) (hb : v298554 z b) : v298554 (z + 1) (a * b) := by
  unfold v298554 at *
  calc a * b + 2 ≤ (a + 2) * (b + 2) := by nlinarith
    _ ≤ 2 ^ 2 ^ z * 2 ^ 2 ^ z := Nat.mul_le_mul ha hb
    _ = 2 ^ 2 ^ (z + 1) := w517290          z

theorem v298554.pow {z a e w : ℕ} (ha : v298554 z a) (he : e + 2 ≤ 2 ^ w) : v298554 (z + w) (a ^ e) := by
  unfold v298554 at *
  have h1 : a ^ e ≤ (a + 2) ^ e := Nat.pow_le_pow_left (by omega) e
  have h2 : 1 ≤ (a + 2) ^ e := Nat.one_le_pow _ _ (by omega)
  have h3 : 4 ≤ (a + 2) ^ 2 := by nlinarith
  calc a ^ e + 2 ≤ (a + 2) ^ e * 4 := by omega
    _ ≤ (a + 2) ^ e * (a + 2) ^ 2 := Nat.mul_le_mul_left _ h3
    _ = (a + 2) ^ (e + 2) := (pow_add _ _ _).symm
    _ ≤ (2 ^ 2 ^ z) ^ (e + 2) := Nat.pow_le_pow_left ha _
    _ ≤ (2 ^ 2 ^ z) ^ 2 ^ w := Nat.pow_le_pow_right (by positivity) he
    _ = 2 ^ 2 ^ (z + w) := by rw [← pow_mul, ← pow_add]

theorem v298554.w849062 {z a X : ℕ} (ha : a ≤ 2 ^ X) (hX : 1 ≤ X) (hz : X + 1 ≤ 2 ^ z) :
    v298554 z a := by
  unfold v298554
  have h2 : 2 ≤ 2 ^ X := by simpa using Nat.pow_le_pow_right two_pos hX
  calc a + 2 ≤ 2 ^ X + 2 ^ X := by omega
    _ = 2 ^ (X + 1) := by rw [pow_succ, mul_two]
    _ ≤ 2 ^ 2 ^ z := Nat.pow_le_pow_right two_pos hz

theorem w013486 (n : ℕ) : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self

theorem w364093 {n : ℕ} (hn : 20 ≤ n) : 4 * n ^ 3 < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : 20 * n ^ 2 ≤ n ^ 3 := by rw [pow_succ n 2]; nlinarith
    have h2 : 20 * n ≤ n ^ 2 := by nlinarith
    calc 4 * (n + 1) ^ 3 ≤ 2 * (4 * n ^ 3) := by nlinarith
      _ < 2 * 2 ^ n := by omega
      _ = 2 ^ (n + 1) := by ring

theorem w330262 {s K : ℕ} (hs : s ≤ K) :
    2 ^ s * (s + 2).factorial ≤ 2 ^ (K + (K + 1) * (K + 2)) := by
  rw [pow_add]
  refine Nat.mul_le_mul (Nat.pow_le_pow_right two_pos hs) ?_
  calc (s + 2).factorial ≤ (K + 2).factorial := Nat.factorial_le (by omega)
    _ ≤ (K + 2) ^ (K + 2) := Nat.factorial_le_pow _
    _ ≤ (2 ^ (K + 1)) ^ (K + 2) := Nat.pow_le_pow_left (w013486 _) _
    _ = 2 ^ ((K + 1) * (K + 2)) := (pow_mul _ _ _).symm

theorem w107654 {s : ℕ} (hs : 0 < s) : 12 ≤ 2 ^ s * (s + 2).factorial := by
  have h1 : 2 ≤ 2 ^ s := by simpa using Nat.pow_le_pow_right two_pos hs
  have h2 : Nat.factorial 3 ≤ (s + 2).factorial := Nat.factorial_le (by omega)
  have h3 : Nat.factorial 3 = 6 := rfl
  nlinarith

theorem w796313 {K k L s r w989778 l : ℕ} (hk : 0 < k) (hs : 0 < s) (hr : 0 < r) (hK : s + r ≤ K)
    (hyA : w989778 = 2 * L + 40 * (K + 1) ^ 2)
    (hl : l = 80 * k * (K + 1) ^ 4 * (2 ^ s * (s + 2).factorial) * w989778) :
    12 ≤ 2 ^ s * (s + 2).factorial ∧ 2 ≤ K ∧ 40 * (K + 1) ^ 2 ≤ w989778 ∧ 80 * (K + 1) ^ 4 * w989778 ≤ l ∧
      K * (10 * K + 15 + w989778) + 1 ≤ l ∧ w989778 + 4 ≤ l ∧ K * K ≤ l ∧ 20 ≤ l := by
  have w894355 := w107654 hs
  have w919937 : 40 * (K + 1) ^ 2 ≤ w989778 := by omega
  have w156710 : K + 1 ≤ (K + 1) ^ 4 := by
    calc K + 1 = (K + 1) ^ 1 := (pow_one _).symm
      _ ≤ (K + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hsq : K + 1 ≤ (K + 1) ^ 2 := by nlinarith
  have w274124 : 80 * (K + 1) ^ 4 * w989778 ≤ l := by
    rw [hl]
    calc 80 * (K + 1) ^ 4 * w989778 = 80 * 1 * (K + 1) ^ 4 * 1 * w989778 := by ring
      _ ≤ 80 * k * (K + 1) ^ 4 * (2 ^ s * (s + 2).factorial) * w989778 := by    gcongr; all_goals omega
  clear hl
  have w275887 : 10 * K + 15 ≤ w989778 := by nlinarith
  have h1 : K * (10 * K + 15 + w989778) ≤ K * (2 * w989778) := Nat.mul_le_mul_left _ (by omega)
  have h2 : K * (2 * w989778) + 1 ≤ 80 * (K + 1) ^ 4 * w989778 := by nlinarith
  have h3 : w989778 ≤ (K + 1) ^ 4 * w989778 := Nat.le_mul_of_pos_left _ (by positivity)
  have h4 : K * K ≤ w989778 := by nlinarith
  refine ⟨w894355, by omega, w919937, w274124, by omega, by linarith, by linarith, by linarith⟩

theorem w563489 (l : ℕ) : (l + 1) ^ 2 ≤ 2 ^ (2 * l) :=
  calc (l + 1) ^ 2 ≤ (2 ^ l) ^ 2 := Nat.pow_le_pow_left (w013486 l) 2
    _ = 2 ^ (2 * l) := by rw [← pow_mul, mul_comm]

theorem w164491 {K l W : ℕ} (w053812 : K ≤ l) (w754179 : 10 * K + 10 ≤ l)
    (hW : W = K * 2 ^ l * (l + 10 * K + 10)) :
    W + 2 ≤ 2 ^ (3 * l + 1) := by
  have h1 : K * (l + 10 * K + 10) + 2 ≤ 2 * (l + 1) ^ 2 := by nlinarith
  have hp : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  have h2 : W + 2 ≤ 2 ^ l * (K * (l + 10 * K + 10) + 2) := by
    have e : W = 2 ^ l * (K * (l + 10 * K + 10)) := by rw [hW]; ring
    generalize K * (l + 10 * K + 10) = X at e ⊢
    generalize 2 ^ l = P at e hp ⊢
    subst e
    nlinarith only [hp]
  calc W + 2 ≤ 2 ^ l * (K * (l + 10 * K + 10) + 2) := h2
    _ ≤ 2 ^ l * (2 * 2 ^ (2 * l)) := Nat.mul_le_mul_left _
        (h1.trans (by have := w563489 l; omega))
    _ = 2 ^ (3 * l + 1) := by ring

theorem w517579 {K l W : ℕ} (hK : 1 ≤ K) (hW : W = K * 2 ^ l * (l + 10 * K + 10)) :
    2 ^ l * l ≤ W := by
  rw [hW]
  calc 2 ^ l * l = 1 * 2 ^ l * l := by ring
    _ ≤ K * 2 ^ l * (l + 10 * K + 10) := by gcongr; all_goals omega

theorem w318815 {K k L s w989778 l : ℕ} (w394241 : k ≤ 2 ^ L) (hsK : s ≤ K) (hK : 2 ≤ K)
    (hF : 12 ≤ 2 ^ s * (s + 2).factorial)
    (hyA : w989778 = 2 * L + 40 * (K + 1) ^ 2)
    (hl : l = 80 * k * (K + 1) ^ 4 * (2 ^ s * (s + 2).factorial) * w989778) :
    (K + 1) * (3 * l + 2 ^ L + 10 * K + 30) ≤ 2 ^ w989778 := by
  generalize hF' : 2 ^ s * (s + 2).factorial = F at hF hl
  have w444788 : F ≤ 2 ^ (K + (K + 1) * (K + 2)) := hF' ▸ w330262 hsK
  generalize hP : 2 ^ L = P at w394241
  have w831488 : L + 1 ≤ P := hP ▸ w013486 L
  have hsq : 1 ≤ (K + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have w533662 : w989778 ≤ 42 * (K + 1) ^ 2 * P := by rw [hyA]; nlinarith
  have hlb : l ≤ 3360 * ((K + 1) ^ 6 * F) * (P * P) := by
    rw [hl]
    calc 80 * k * (K + 1) ^ 4 * F * w989778 ≤
          80 * P * (K + 1) ^ 4 * F * (42 * (K + 1) ^ 2 * P) := by gcongr
      _ = 3360 * ((K + 1) ^ 6 * F) * (P * P) := by ring
  have w911673 : K + 1 ≤ (K + 1) ^ 6 := by
    calc K + 1 = (K + 1) ^ 1 := (pow_one _).symm
      _ ≤ (K + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  generalize hG : (K + 1) ^ 6 * F = G at hlb
  have w417284 : 41 * (K + 1) + 1 ≤ 41 * G := by rw [← hG]; nlinarith
  have hP1 : 1 ≤ P := by omega
  have hA : P ≤ P * P := Nat.le_mul_of_pos_right _ hP1
  have hA1 : 1 ≤ P * P := by nlinarith
  have hsum : 3 * l + P + 10 * K + 30 ≤ 10121 * G * (P * P) := by nlinarith
  have w462571 : 10121 * (K + 1) ^ 7 * F ≤ 2 ^ (40 * (K + 1) ^ 2) := by
    have h1 : (K + 1) ^ 7 ≤ 2 ^ (7 * K) := by
      rw [pow_mul']; exact Nat.pow_le_pow_left (w013486 K) 7
    calc 10121 * (K + 1) ^ 7 * F ≤ 2 ^ 14 * 2 ^ (7 * K) * 2 ^ (K + (K + 1) * (K + 2)) := by
          gcongr; norm_num
      _ = 2 ^ (14 + 7 * K + (K + (K + 1) * (K + 2))) := by rw [← pow_add, ← pow_add]
      _ ≤ 2 ^ (40 * (K + 1) ^ 2) := Nat.pow_le_pow_right two_pos (by nlinarith)
  calc (K + 1) * (3 * l + P + 10 * K + 30) ≤ (K + 1) * (10121 * G * (P * P)) :=
        Nat.mul_le_mul_left _ hsum
    _ = 10121 * (K + 1) ^ 7 * F * (P * P) := by rw [← hG]; ring
    _ ≤ 2 ^ (40 * (K + 1) ^ 2) * (P * P) := Nat.mul_le_mul_right _ w462571
    _ = 2 ^ w989778 := by rw [hyA, ← hP, ← pow_add, ← pow_add]; ring_nf

theorem w849280 {K k L s r w989778 l D W T w917920 : ℕ} (hk : 0 < k) (w394241 : k ≤ 2 ^ L) (hs : 0 < s)
    (hr : 0 < r)
    (hK : s + r ≤ K) (hyA : w989778 = 2 * L + 40 * (K + 1) ^ 2)
    (hl : l = 80 * k * (K + 1) ^ 4 * (2 ^ s * (s + 2).factorial) * w989778) (hD : D = l + 10 * K + 10)
    (hW : W = K * 2 ^ l * (l + 10 * K + 10)) (hT : T = l + K * (10 * K + 15 + w989778) + 1)
    (w883883 : w917920 = K * (K * (10 * K + 15 + w989778) + w989778 + 5) + 3) :
    1 ≤ K ∧ w989778 + 4 ≤ l ∧ D + 1 ≤ T ∧ T ≤ W ∧ (K + 1) ^ K ≤ W ∧ r * T + 3 ≤ r * (l - w989778 - 4) + w917920 ∧
      20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (w917920 + 12 * (K + 1))) ≤ T ∧
      2 * (s + r) ^ 2 * (D + 1) < 2 ^ l ∧ (K + 1) * (3 * l + 2 ^ L + 10 * K + 30) ≤ 2 ^ w989778 := by
  obtain ⟨w894355, hK2, w919937, w274124, w169777, w159705, w854993, w746835⟩ := w796313 (L := L) hk hs hr hK hyA hl
  have w053812 : K ≤ l := by nlinarith only [w854993, hK2]
  have hp2 : 2 ≤ 2 ^ l := by simpa using Nat.pow_le_pow_right two_pos (show 1 ≤ l by omega)
  have hWl := w517579 (by omega) hW
  refine ⟨by omega, w159705, ?_, ?_, ?_, ?_, ?_, ?_,
    w318815 w394241 (by omega) hK2 w894355 hyA hl⟩
  · rw [hD, hT]; nlinarith only [hK2, Nat.zero_le (K * w989778), Nat.zero_le (K * K)]
  · calc T ≤ 2 * l := by rw [hT]; linarith only [w169777]
      _ ≤ 2 ^ l * l := Nat.mul_le_mul_right _ hp2
      _ ≤ W := hWl
  · calc (K + 1) ^ K ≤ (2 ^ K) ^ K := Nat.pow_le_pow_left (w013486 K) K
      _ = 2 ^ (K * K) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ l := Nat.pow_le_pow_right two_pos w854993
      _ ≤ 2 ^ l * l := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ W := hWl
  · obtain ⟨l', hl'⟩ : ∃ l', l = l' + (w989778 + 4) := ⟨l - (w989778 + 4), by omega⟩
    have hθ : l - w989778 - 4 = l' := by omega
    have w922055 : r ≤ K := by omega
    have := Nat.mul_le_mul_right (K * (10 * K + 15 + w989778) + w989778 + 5) w922055
    rw [hT, hθ, w883883, hl']
    nlinarith only [this]
  · have h1 : w917920 + 12 * (K + 1) ≤ 4 * (K + 1) ^ 2 * w989778 := by rw [w883883]; nlinarith
    calc 20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (w917920   + 12 * (K + 1)))
        ≤ 20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial *           (4 * (K + 1) ^ 2 * w989778)) := by gcongr
      _ = l := by rw [hl]; ring
      _ ≤ T := by omega
  · calc 2 * (s + r) ^ 2 * (D + 1) ≤ 2 * l ^ 2 * (2 * l) := by
          have w754179 : 10 * K + 15 ≤ l := by
            nlinarith only [w169777, hK2, Nat.zero_le (K * K), Nat.zero_le (K * w989778)]
          gcongr
          · omega
          · omega
      _ = 4 * l ^ 3 := by ring
      _ < 2 ^ l := w364093 w746835

theorem v298554.v707039 {z z' a b : ℕ} (ha : v298554 z a) (hb : v298554 z' b) (hz : z' ≤ z) :
    v298554 (z + 1) (a + b) :=
  ha.add (hb.mono hz)

theorem w276611 {X a z : ℕ} (h : X + 1 ≤ 2 ^ a) (ha : a ≤ z) : X + 1 ≤ 2 ^ z :=
  h.trans (Nat.pow_le_pow_right two_pos ha)

theorem w898758 {a b x y : ℕ} (ha : a ≤ 2 ^ x) (hb : b ≤ 2 ^ y) (w158765 : 2 ≤ a)
    (hb2 : 2 ≤ b) :
    a + b ≤ 2 ^ (x + y) := by
  rw [pow_add]
  nlinarith

theorem w113808 {K l D W Y : ℕ} (hK : 1 ≤ K) (w118499 : D + 5 ≤ 2 ^ l)
    (w390048 : W + 2 ≤ 2 ^ (3 * l + 1))
    (hY : Y = (2 ^ l + 1) * (11 * ((K + 1) * (D + 2)) ^ 3) +
      ((W + 2) ^ (4 * K) + 1) * ((K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2)) + K * (K + 1)) :
    Y + 2 ≤ 2 ^ (12 * K * l + 7 * K + 9) := by
  have hK1 : K + 1 ≤ 2 ^ K := w013486 K
  have hK2 : K + 2 ≤ 2 ^ (K + 1) := by rw [pow_succ]; omega
  have w400209 : (2 ^ l + 1) * (11 * ((K + 1) * (D + 2)) ^ 3) ≤ 2 ^ (12 * K * l + 7 * K + 7) := by
    have h1 : 2 ^ l + 1 ≤ 2 ^ (l + 1) := by
      rw [pow_succ]; have := Nat.one_le_two_pow (n := l); omega
    have h2 : (K + 1) * (D + 2) ≤ 2 ^ (K + l) := by
      rw [pow_add]; exact Nat.mul_le_mul hK1 (by omega)
    calc (2 ^ l + 1) * (11 * ((K + 1) * (D + 2)) ^ 3) ≤
          2 ^ (l + 1) * (2 ^ 4 * (2 ^ (K + l)) ^ 3) := by
          gcongr; norm_num
      _ = 2 ^ (4 * l + 3 * K + 5) := by rw [← pow_mul, ← pow_add, ← pow_add]; ring_nf
      _ ≤ 2 ^ (12 * K * l + 7 * K + 7) := Nat.pow_le_pow_right two_pos (by nlinarith)
  have w238992 : ((W + 2) ^ (4 * K) + 1) * ((K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2)) ≤
      2 ^ (12 * K * l + 7 * K + 7) := by
    have h1 : (W + 2) ^ (4 * K) + 1 ≤ 2 ^ ((3 * l + 1) * (4 * K) + 1) := by
      have : (W + 2) ^ (4 * K) ≤ 2 ^ ((3 * l + 1) * (4 * K)) :=
        calc (W + 2) ^ (4 * K) ≤ (2 ^ (3 * l + 1)) ^ (4 * K) := Nat.pow_le_pow_left w390048 _
          _ = 2 ^ ((3 * l + 1) * (4 * K)) := (pow_mul _ _ _).symm
      have h' := Nat.one_le_two_pow (n := (3 * l + 1) * (4 * K))
      rw [pow_succ]; omega
    have h2 : (K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2) ≤ 2 ^ (3 * K + 6) := by
      have h3 : (K + 2) ^ 3 ≤ 2 ^ (3 * K + 3) := by
        rw [show 3 * K + 3 = (K + 1) * 3 by ring, pow_mul]; exact Nat.pow_le_pow_left hK2 3
      have h4 : (K + 2) * (5 * (K + 1) ^ 2) ≤ 5 * (K + 2) ^ 3 := by nlinarith
      calc (K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2) ≤ 2 ^ 3 * 2 ^ (3 * K + 3) := by omega
        _ = 2 ^ (3 * K + 6) := by rw [← pow_add]; ring_nf
    calc ((W + 2) ^ (4 * K) + 1) * ((K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2))
        ≤ 2 ^ ((3 * l + 1) * (4 * K) + 1) * 2 ^ (3 * K + 6) := Nat.mul_le_mul h1 h2
      _ = 2 ^ (12 * K * l + 7 * K + 7) := by rw [← pow_add]; ring_nf
  have w303042 : K * (K + 1) ≤ 2 ^ (12 * K * l + 7 * K + 7) := by
    calc K * (K + 1) ≤ 2 ^ K * 2 ^ K := Nat.mul_le_mul (by omega) hK1
      _ = 2 ^ (2 * K) := by rw [← pow_add]; ring_nf
      _ ≤ 2 ^ (12 * K * l + 7 * K + 7) := Nat.pow_le_pow_right two_pos (by omega)
  have hE : 2 ≤ 2 ^ (12 * K * l + 7 * K + 7) := by
    simpa using Nat.pow_le_pow_right two_pos (show 1 ≤ 12 * K * l + 7 * K + 7 by omega)
  calc Y + 2 ≤ 4 * 2 ^ (12 * K * l + 7 * K + 7) := by omega
    _ = 2 ^ (12 * K * l + 7 * K + 9) := by
      rw [show 12 * K * l + 7 * K + 9 = (12 * K * l + 7 * K + 7) + 2 from (by ring),
        pow_add 2 (12 * K * l + 7 * K + 7) 2]
      ring

theorem w069799 {K k L s w989778 l : ℕ} (hk : 0 < k) (hyA : w989778 = 2 * L + 40 * (K + 1) ^ 2)
    (hl : l = 80 * k * (K + 1) ^ 4 * (2 ^ s * (s + 2).factorial) * w989778) :
    163 * l + L + 826 + (12 * K * l + 7 * K + 9) * 10 ^ 20 ≤ w281435 K k L s := by
  unfold w281435
  have hF : 1 ≤ 2 ^ s * (s + 2).factorial := Nat.one_le_iff_ne_zero.mpr (by positivity)
  generalize 2 ^ s * (s + 2).factorial = F at hl hF ⊢
  have w911673 : 1 ≤ (K + 1) ^ 6 := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ (K + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hQ : L + 1 ≤ k * (K + 1) ^ 6 * F * (L + 1) :=
    calc L + 1 = 1 * 1 * 1 * (L + 1) := by ring
      _ ≤ k * (K + 1) ^ 6 * F * (L + 1) := by gcongr; omega
  have w533662 : w989778 ≤ 42 * (K + 1) ^ 2 * (L + 1) := by
    rw [hyA]; nlinarith only [h2, Nat.mul_le_mul_right L h2]
  have w497336 : l ≤ 3360 * (k * (K + 1) ^ 6 * F * (L + 1)) := by
    rw [hl]
    calc 80 * k * (K + 1) ^ 4 * F * w989778 ≤
          80 * k * (K + 1) ^ 4 * F * (42 * (K + 1) ^ 2 * (L + 1)) := by gcongr
      _ = 3360 * (k * (K + 1) ^ 6 * F * (L + 1)) := by ring
  have hR : 10 ^ 25 * k * (K + 1) ^ 7 * F * (L + 1) =
      10 ^ 25 * ((K + 1) * (k * (K + 1) ^ 6 * F * (L + 1))) := by
    ring
  rw [hR]
  generalize k * (K + 1) ^ 6 * F * (L + 1) = Q at hQ w497336 ⊢
  have w053812 : K * l ≤ 3360 * ((K + 1) * Q) :=
    calc K * l ≤ (K + 1) * (3360 * Q) := Nat.mul_le_mul (by omega) w497336
      _ = 3360 * ((K + 1) * Q) := by ring
  have hQR : Q ≤ (K + 1) * Q := Nat.le_mul_of_pos_left _ (by omega)
  have w205450 : K + 1 ≤ (K + 1) * Q := Nat.le_mul_of_pos_right _ (by omega)
  generalize (K + 1) * Q = R at w053812 hQR w205450 ⊢
  nlinarith only [w053812, hQR, w205450, hQ, w497336]

theorem v298554.v904578 {z z' a b : ℕ} (ha : v298554 z a) (hb : v298554 z' b) (hz : z' ≤ z) :
    v298554 (z + 1) (a * b) :=
  ha.mul (hb.mono hz)

theorem w889805 (l : ℕ) : 32 * (l + 1) ^ 2 ≤ 2 ^ (2 * l + 5) := by
  rw [pow_add]; have := w563489 l; norm_num; omega

theorem w719260 {K k L s r w989778 l D W w141995 G2 w315688 w153652 Y w983202 : ℕ} (hk : 0 < k) (w394241 : k ≤ 2 ^ L) (hs : 0 < s)
    (hr : 0 < r)
    (hK : s + r ≤ K) (hyA : w989778 = 2 * L + 40 * (K + 1) ^ 2)
    (hl : l = 80 * k * (K + 1) ^ 4 * (2 ^ s * (s + 2).factorial) * w989778) (hD : D = l + 10 * K + 10)
    (hW : W = K * 2 ^ l * (l + 10 * K + 10))
    (w723505 : w141995 ≤ (2 ^ l + 2 + (D + 1) + 2) ^ (2 ^ l + 2 + 11) ^ (2 * 9 ^ 2))
    (w688451 : G2 ≤ (0 + (W + 2 ^ 2 ^ L) + 2) ^ (0 + 11) ^ (2 * 9 ^ 2))
    (w711106 : w315688 = s + r + D + W + (l + K * (10 * K + 15 + w989778) + 1) + w141995 + G2 +
        (W + 2) ^ (4 * K) + 2 ^ 2 ^ L)
    (w822889 : w153652 = (w315688 + 2) ^ 20 + 10 * (K + 1) * (2 ^ 2 ^ L + 1) * W + 2 ^ l + 2 ^ l)
    (hY : Y = (2 ^ l + 1) * (11 * ((K + 1) * (D + 2)) ^ 3) +
      ((W + 2) ^ (4 * K) + 1) * ((K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2)) + K * (K + 1))
    (w295084 : w983202 = (w153652 + 2) ^ 100 + Y) :
    (w983202 + 2) ^ (Y + 2) ^ 10 ^ 20 ≤ 2 ^ 2 ^ w281435 K k L s ∧ (Y + 2) ^ 10 ^ 20 ≤
             2 ^ w281435 K k L s := by
  obtain ⟨-, hK2, -, -, w169777, -, w854993, w746835⟩ := w796313 (L := L) hk hs hr hK hyA hl
  have w053812 : K ≤ l := by nlinarith only [w854993, hK2]
  have w754179 : 10 * K + 15 ≤ l := by nlinarith
                                         only [w169777, hK2, Nat.zero_le (K * K), Nat.zero_le (K * w989778)]
  have w390048 := w164491 w053812 (by omega) hW
  have hWl := w517579 (by omega) hW
  have w126279 : 2 * l ≤ 2 ^ l := by
    have := w364093 w746835
    have : l ≤ l ^ 3 := by
      calc l = l ^ 1 := (pow_one l).symm
        _ ≤ l ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have hp2 : 2 ≤ 2 ^ l := by omega
  have w118499 : D + 5 ≤ 2 ^ l := by omega
  have w993194 : 2 * l ≤ W := by
    have : 2 * l ≤ 2 ^ l * l := Nat.mul_le_mul_right l hp2
    omega
  obtain ⟨z, hz⟩ : ∃ z, z = 163 * l + L + 800 := ⟨_, rfl⟩
  have w922698 : ∀ a, a ≤ z → a + 1 ≤ 2 ^ z :=
      fun a ha => (Nat.succ_le_succ ha).trans (w013486 z)
  have w714283 : v298554 z W := v298554.w849062 (X := 3 * l + 1) (by omega) (by omega) (w922698 _ (by omega))
  have w740118 : ∀ a, a ≤ W → v298554 z a := fun a ha => w714283.v558824 ha
  have t2 : v298554 z 2 := v298554.w849062 (X := 1) (by norm_num) le_rfl (w922698 1 (by omega))
  have w825300 : v298554 z w141995 := by
    have hb : 2 ^ l + 2 + (D + 1) + 2 ≤ 2 ^ (l + 1) := by rw [pow_succ]; omega
    have he : (2 ^ l + 2 + 11) ^ (2 * 9 ^ 2) ≤ 2 ^ (162 * (l + 1)) := by
      have : 2 ^ l + 2 + 11 ≤ 2 ^ (l + 1) := by rw [pow_succ]; omega
      calc (2 ^ l + 2 + 11) ^ (2 * 9 ^ 2) ≤ (2 ^ (l + 1)) ^ (2 * 9 ^ 2) :=
            Nat.pow_le_pow_left this _
        _ = 2 ^ (162 * (l + 1)) := by rw [← pow_mul]; ring_nf
    have w307648 : w141995 ≤ 2 ^ ((l + 1) * 2 ^ (162 * (l + 1))) :=
      calc w141995 ≤ (2 ^ (l + 1)) ^ (2 ^ l + 2 + 11) ^ (2 * 9 ^ 2) :=
            w723505.trans (Nat.pow_le_pow_left hb _)
        _ ≤ (2 ^ (l + 1)) ^ 2 ^ (162 * (l + 1)) := Nat.pow_le_pow_right (by positivity) he
        _ = 2 ^ ((l + 1) * 2 ^ (162 * (l + 1))) := (pow_mul _ _ _).symm
    have w722820 : 1 ≤ 2 ^ (162 * (l + 1)) := Nat.one_le_two_pow
    have w667311 : l + 2 ≤ 2 ^ (l + 1) := w013486 (l + 1)
    refine v298554.w849062 w307648 (Nat.mul_pos (by omega) w722820)
        (w276611 (a := 163 * (l + 1)) ?_ (by omega))
    have e : 2 ^ (163 * (l + 1)) = 2 ^ (l + 1) * 2 ^ (162 * (l + 1)) := by rw [← pow_add]; ring_nf
    rw [e]
    generalize 2 ^ (162 * (l + 1)) = V at w722820 ⊢
    calc (l + 1) * V + 1 ≤ (l + 2) * V := by nlinarith only [w722820]
      _ ≤ 2 ^ (l + 1) * V := Nat.mul_le_mul_right _ w667311
  have w177529 : v298554 z G2 := by
    have w640264 : 2 ≤ 2 ^ 2 ^ L := by simpa using Nat.pow_le_pow_right two_pos
                                         (Nat.one_le_two_pow (n := L))
    have hb : 0 + (W + 2 ^ 2 ^ L) + 2 ≤ 2 ^ (3 * l + 1 + 2 ^ L) := by
      have := w898758 (a := W + 2) (b := 2 ^ 2 ^ L) w390048 le_rfl (by omega) w640264
      omega
    obtain ⟨c, hc⟩ : ∃ c, c = 648 := ⟨_, rfl⟩
    have he : (0 + 11) ^ (2 * 9 ^ 2) ≤ 2 ^ c :=
      calc (0 + 11) ^ (2 * 9 ^ 2) ≤ 16 ^ (2 * 9 ^ 2) := Nat.pow_le_pow_left (by norm_num) _
        _ = 2 ^ c := by
          rw [hc, show (16 : ℕ) = 2 ^ 4 from rfl, ← pow_mul]; exact congrArg (fun e => 2 ^ e)
              (by norm_num)
    have w129781 : G2 ≤ 2 ^ ((3 * l + 1 + 2 ^ L) * 2 ^ c) :=
      calc G2 ≤ (2 ^ (3 * l + 1 + 2 ^ L)) ^ (0 + 11) ^ (2 * 9 ^ 2) :=
            w688451.trans (Nat.pow_le_pow_left hb _)
        _ ≤ (2 ^ (3 * l + 1 + 2 ^ L)) ^ 2 ^ c := Nat.pow_le_pow_right (by positivity) he
        _ = 2 ^ ((3 * l + 1 + 2 ^ L) * 2 ^ c) := (pow_mul _ _ _).symm
    refine v298554.w849062 w129781 (Nat.mul_pos (by omega) (Nat.two_pow_pos _))
      (w276611 (a := 3 * l + L + 3 + c) ?_ (by omega))
    have h1 : 3 * l + 2 ≤ 2 ^ (3 * l + L + 2) :=
      (w013486 (3 * l + 1)).trans (Nat.pow_le_pow_right two_pos (by omega))
    have h2 : 2 ^ L ≤ 2 ^ (3 * l + L + 2) := Nat.pow_le_pow_right two_pos (by omega)
    have h3 : 3 * l + 2 + 2 ^ L ≤ 2 ^ (3 * l + L + 3) := by rw [pow_succ]; omega
    have h4 : 1 ≤ 2 ^ c := Nat.one_le_two_pow
    rw [pow_add]
    generalize (2 : ℕ) ^ c = V at h4 ⊢
    calc (3 * l + 1 + 2 ^ L) * V + 1 ≤ (3 * l + 2 + 2 ^ L) * V := by nlinarith only [h4]
      _ ≤ 2 ^ (3 * l + L + 3) * V := Nat.mul_le_mul_right _ h3
  have w307651 : v298554 z ((W + 2) ^ (4 * K)) := by
    have hb : (W + 2) ^ (4 * K) ≤ 2 ^ ((3 * l + 1) * (4 * K)) :=
      calc (W + 2) ^ (4 * K) ≤ (2 ^ (3 * l + 1)) ^ (4 * K) := Nat.pow_le_pow_left w390048 _
        _ = 2 ^ ((3 * l + 1) * (4 * K)) := (pow_mul _ _ _).symm
    refine v298554.w849062 hb (Nat.mul_pos (by omega) (by omega))
        (w276611 (a := 2 * l + 5) ?_ (by omega))
    have h1 : (3 * l + 1) * (4 * K) ≤ (3 * l + 1) * (4 * l) := Nat.mul_le_mul_left _ (by omega)
    have h2 := w889805 l
    nlinarith only [h1, h2]
  have w357755 : v298554 z (2 ^ 2 ^ L) :=
    v298554.w849062 le_rfl Nat.one_le_two_pow (w276611 (a := L + 1)
      (by rw [pow_succ]; have := Nat.one_le_two_pow (n := L); omega) (by omega))
  have tX : v298554 (z + 8) w315688 := by
    rw [w711106]
    have := (((((((w740118 s (by omega)).v707039 (w740118 r (by omega)) le_rfl).v707039 (w740118 D (by omega))
        (by omega)).v707039
      w714283 (by omega)).v707039 (w740118 (l + K * (10 * K + 15 + w989778) + 1) (by omega)) (by omega)).v707039 w825300
               (by omega)).v707039 w177529 (by omega)).v707039 w307651
      (by omega)
    exact (this.v707039 w357755 (by omega)).mono (by omega)
  have w735707 : v298554 (z + 9) (w315688 + 2) := tX.v707039 t2 (by omega)
  have w702086 : v298554 (z + 9 + 5) ((w315688 + 2) ^ 20) := w735707.pow (by norm_num)
  have t10 : v298554 z 10 := v298554.w849062 (X := 4) (by norm_num) (by norm_num) (w922698 4 (by omega))
  have w421351 : v298554 z (2 ^ 2 ^ L + 1) := by
    refine v298554.w849062 (X := 2 ^ L + 1) ?_ (by omega)
        (w276611 (a := L + 2) ?_ (by omega))
    · rw [pow_succ]; have := Nat.one_le_two_pow (n := 2 ^ L); omega
    · rw [pow_add]; have := Nat.one_le_two_pow (n := L); omega
  have w344057 : v298554 z (2 ^ l) := v298554.w849062 le_rfl (by omega) (w922698 l (by omega))
  have w144969 : v298554 (z + 3) (10 * (K + 1) * (2 ^ 2 ^ L + 1) * W) :=
    ((t10.mul (w740118 _ (by omega))).v904578 w421351 (by omega)).v904578 w714283 (by omega)
  have w225942 : v298554 (z + 17) w153652 := by
    rw [w822889]
    exact (((w702086.v707039 w144969 (by omega)).v707039 w344057 (by omega)).v707039 w344057 (by omega)).mono (by omega)
  have w776387 : v298554 (z + 18 + 7) ((w153652 + 2) ^ 100) := (w225942.v707039 t2 (by omega)).pow (by norm_num)
  have w099323 : Y + 2 ≤ 2 ^ (12 * K * l + 7 * K + 9) := w113808 (by omega) w118499 w390048 hY
  have w393421 : v298554 z Y := by
    refine v298554.w849062 (X := 12 * K * l + 7 * K + 9) (by omega) (by omega)
      (w276611 (a := 2 * l + 5) ?_ (by omega))
    have h1 : 12 * K * l ≤ 12 * l * l := by nlinarith only [w053812]
    have h2 := w889805 l
    nlinarith only [h1, h2, w053812]
  have w001921 : v298554 (z + 26) w983202 := by
    rw [w295084]; exact (w776387.v707039 w393421 (by omega)).mono (by omega)
  have hA : (Y + 2) ^ 10 ^ 20 ≤ 2 ^ ((12 * K * l + 7 * K + 9) * 10 ^ 20) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left w099323 _
  have hM := w069799 hk hyA hl
  have w926280 : z + 26 + (12 * K * l + 7 * K + 9) * 10 ^ 20 ≤ w281435 K k L s := by rw [hz]; linarith
  refine ⟨?_, hA.trans (Nat.pow_le_pow_right two_pos (by linarith))⟩
  calc (w983202 + 2) ^ (Y + 2) ^ 10 ^ 20 ≤ (2 ^ 2 ^ (z + 26)) ^ (Y + 2) ^ 10 ^ 20 :=
        Nat.pow_le_pow_left w001921 _
    _ ≤ (2 ^ 2 ^ (z + 26)) ^ 2 ^ ((12 * K * l + 7 * K + 9) * 10 ^ 20) :=
      Nat.pow_le_pow_right (by positivity) hA
    _ = 2 ^ 2 ^ (z + 26 + (12 * K * l + 7 * K + 9) * 10 ^ 20) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ 2 ^ w281435 K k L s := Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos w926280)

end w439130.w078010.w889061.w626514
