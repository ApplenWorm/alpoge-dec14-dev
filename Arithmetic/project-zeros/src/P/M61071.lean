module

public import P.M90471
import P.M07977

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace w147677

variable {V : Val} {w196953 : Frame} {x c c₂ C C' T h i₀ i₁ v₀ K n : ℕ}

lemma v480059 (H : w234013 x c c₂ C) (E : w038836 V w196953 x C T h i₀ i₁ v₀ K n) (c1 : 1 ≤ c) (w040329 : c ≤ x)
    (w234067 : 1 ≤ c₂) {k w Λ R : ℕ} {p : w926654} (hn : n ∣ w) (hn' : 48 * n ≤ w) (r : ℕ) :
    ∀ i U N τ, i₀ ≤ i → i + (3 * r + p.f670928) ≤ i₁ →
    c₂ ^ r * N ≤ 2 ^ k → 2 * k ≤ τ → C * (τ + r * C + 1) ≤ w → 2 ^ (T / 2 + C) ≤ U →
    C * (c ^ r * (c₂ ^ r * U * N)) ≤ 2 ^ T → T ≤ N → v₀ ≤ c₂ ^ r * U * N * w →
    c₂ ^ r * U * N * (x ^ r * w) ≤ R →
    w553964 (x ^ r * w) ≤ Λ → v505362 w196953 T h (i + 3 * r) p (c ^ r * U) (c₂ ^ r * N) (τ + r * C) w →
    v505362 w196953 T h i (⟨3 * r, r * (C * K * R * Λ), r * (C * K * R * Λ), 0, r * (x * R)⟩ + p)
      (c₂ ^ r * U) N τ (x ^ r * w) := by
  have n0 : 0 < n := E.2.2.2.1
  have x1 : 1 ≤ x := c1.trans w040329
  induction r with
  | zero =>
    intro i U N τ hi hi' _ _ _ _ _ _ _ _ _ B
    have w858269 : v505362 w196953 T h i p U N τ w := by simpa using B
    refine v505362.mono w858269 ?_ (w831214 E.1 hi (by simp only [w223006]; omega)) (by simp) le_rfl le_rfl
      (by simp)
    simp only [w926654.Le, w223006, w439400, w583800, w755129, w870888]; omega
  | succ r ih =>
    intro i U N τ hi hi' hN hk hw hU hV hT w573381 hR hΛ B
    have w167091 := Nat.le_mul_of_pos_left w (Nat.one_le_pow r x x1)
    have w168011 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right x1 (Nat.le_succ r))
    have hlg := (w168669 w168011).trans hΛ
    have w009678 : 0 < c₂ ^ (r + 1) := Nat.one_le_pow _ _ w234067
    have w043364 : x * (c₂ ^ (r + 1) * U * N * (x ^ r * w)) ≤ R := Eq.trans_le (by ring) hR
    have w910205 := (Nat.le_mul_of_pos_left _ x1).trans w043364
    have I := ih (i + 3) (c * U) (c₂ * N) (τ + C) (by omega) (by omega) (Eq.trans_le (by ring) hN)
      (by omega) (Eq.trans_le (by ring) hw) (hU.trans (Nat.le_mul_of_pos_left U c1))
      (Eq.trans_le (by ring) hV) (hT.trans (Nat.le_mul_of_pos_left N w234067))
      (w573381.trans ((Nat.le_mul_of_pos_left _ c1).trans_eq (by ring)))
      (Eq.trans_le (by ring) ((Nat.mul_le_mul_right _ w040329).trans w043364)) hlg
      (by convert B using 1 <;> ring)
    have J := H V w196953 T h i₀ i₁ v₀ K n E i (c₂ ^ (r + 1) * U) _ N k τ (x ^ r * w) _ hi (by omega)
      ((Nat.le_mul_of_pos_left N w009678).trans hN) hk
      ((Nat.mul_le_mul_left C (Nat.add_le_add_right (Nat.le_add_right _ _) 1)).trans (hw.trans w167091))
      (hn.mul_left _) (hn'.trans w167091) (hU.trans (Nat.le_mul_of_pos_left U w009678))
      ((Nat.mul_le_mul_left C (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ c1))).trans hV)
      (hT.trans (Nat.le_mul_of_pos_right N (by omega))) (w573381.trans (Nat.mul_le_mul_left _ w167091))
      (le_of_eq (by ring)) I
    have := Nat.mul_le_mul (Nat.mul_le_mul_left (C * K) w910205) hlg
    have := Nat.mul_le_mul_left x w910205
    refine v505362.mono J ?_ (w831214 E.1 hi (by simp only [w223006]; omega)) le_rfl le_rfl le_rfl
      (le_of_eq (by ring))
    simp only [w926654.Le, w223006, w439400, w583800, w755129, w870888, w888214, add_one_mul]; omega

def w383179 (C : ℕ) : ℕ := 5 * C + 60

lemma w594267 {k r : ℕ} (n0 : 0 < n) (hn : n ≤ k) (hr : r * C + 1 ≤ k) :
    ∃ w, n ∣ w ∧ 48 * n ≤ w ∧ C * (4 * k + r * C + 1) ≤ w ∧ k ≤ w ∧
      4 * k + r * C + w + 2 * (2 * k) + 3 ≤ w383179 C * k := by
  refine ⟨n * ((5 * C + 48) * k / n + 1), dvd_mul_right _ _, ?_⟩
  have h1 := Nat.lt_mul_div_succ ((5 * C + 48) * k) n0
  have h2 := Nat.mul_div_le ((5 * C + 48) * k) n
  have h3 : C * (4 * k + r * C + 1) ≤ C * (5 * k) := Nat.mul_le_mul_left _ (by omega)
  unfold w383179
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [(C * k).zero_le]

lemma w813447 (H : w234013 x c c₂ C) (E : w038836 V w196953 x C T h i₀ i₁ v₀ K n) (c1 : 1 ≤ c) (w040329 : c ≤ x)
    (xC : x ≤ C)
    (w234067 : 1 ≤ c₂) {i U N k r w Λ R : ℕ} {p : w926654} (hn : n ∣ w) (hn' : 48 * n ≤ w)
    (hw : C * (4 * k + r * C + 1) ≤ w) (hw' : 4 * k + r * C + w + 2 * (2 * k) + 3 ≤ w383179 C * k)
    (hi : i₀ ≤ i) (hi' : i + (3 * r + p.f670928) ≤ i₁) (hN : c₂ ^ r * N ≤ 2 ^ (2 * k))
    (hU : 2 ^ (T / 2 + C) ≤ U) (w665134 : T ≤ N)
    (w573381 : v₀ ≤ c₂ ^ r * U * N * w) (hR : c₂ ^ r * U * N * (x ^ r * w) ≤ R)
    (hR' : c ^ r * U * 2 ^ (2 * k) * (w383179 C * k) ≤ R) (hT : C * R ≤ 2 ^ T) (hΛ : w553964 (x ^ r * w) ≤ Λ)
    (B : w450218 w196953 T h (i + 3 * r) p (c ^ r * U) (2 ^ (2 * k)) (w383179 C * k)) :
    v505362 w196953 T h i (p + w601501 K (3 * r) ((r * C + 2) * Λ * R)) (c₂ ^ r * U) N (4 * k) (x ^ r * w) := by
  have w579066 : 0 < w := by have := E.2.2.2.1; omega
  have w459173 : 0 < Λ := (w362215 _).trans hΛ
  have w971503 := v505362.mono (q := p + ⟨0, R, R + R, 0, 0⟩) (w450218.v024928 (k := 2 * k) B le_rfl hw')
    (by simp only [w926654.Le, w223006, w439400, w583800, w755129, w870888]; omega)
    (w831214 E.1 (by omega) (by simp only [w223006]; omega)) le_rfl hN le_rfl le_rfl
  have hV := (Nat.mul_le_mul_right (c₂ ^ r * U * N) (Nat.pow_le_pow_left w040329 r)).trans
    ((Nat.le_mul_of_pos_right _ w579066).trans (Eq.trans_le (by ring) hR))
  have I := v480059 H E c1 w040329 w234067 (k := 2 * k) hn hn' r i U N (4 * k) hi (by simp only [w223006]; omega)
    hN (by omega) hw hU ((Nat.mul_le_mul_left C hV).trans hT) w665134 w573381 hR hΛ w971503
  have := Nat.le_mul_of_pos_left R (Nat.mul_pos E.2.2.2.2.2.1 w459173)
  have := Nat.le_mul_of_pos_left R w459173
  have := Nat.mul_le_mul_left r (Nat.mul_le_mul_right R (xC.trans (Nat.le_mul_of_pos_right C w459173)))
  have : K * ((r * C + 2) * Λ * R) = r * (C * K * R * Λ) + 2 * (K * Λ * R) := by ring
  have : (r * C + 2) * Λ * R = r * (C * Λ * R) + 2 * (Λ * R) := by ring
  refine v505362.mono I ?_ (w831214 E.1 hi (by simp only [w223006, w601501]; omega)) le_rfl le_rfl le_rfl
    le_rfl
  simp only [w926654.Le, w223006, w439400, w583800, w755129, w870888, w601501]; omega

lemma w026041 (H : w739545 x C C') (E : w038836 V w196953 x C T h i₀ i₁ v₀ K n) {i W N τ w l Λ R : ℕ}
    (hi : i₀ ≤ i) (hi' : i + 3 * l ≤ i₁) (hl : Nat.log 2 T + 3 ≤ l) (w314287 : 0 < N)
    (hN : N ≤ 2 ^ (3 * T)) (hτ : τ ≤ 3 * T)
    (x1 : 1 ≤ x) (hn : n ∣ w) (hw : C' * (7 * T) ^ 5 ≤ w) (hW : 2 ^ (T / 2 + C') ≤ W)
    (w573381 : C' * v₀ ≤ W * N * (x ^ l * w)) (hR : W * N * (x ^ l * w) ≤ R) (hT : C' * (2 * R) ≤ 2 ^ T)
    (hΛ : w553964 (x ^ l * w) ≤ Λ) :
    v505362 w196953 T h i (w601501 K (3 * l) (2 * C' * l * Λ * R)) W N τ (x ^ l * w) := by
  have w682172 : 10 ^ 8 ≤ T := E.2.2.1
  have w624311 := Nat.le_pow_clog one_lt_two N
  have w844260 := w714973.w381760 w314287
  have w809222 := (Nat.clog_le_iff_le_pow one_lt_two).2 hN
  obtain ⟨L, hL⟩ : ∃ L, L = Nat.log 2 (Nat.clog 2 N) + 1 := ⟨_, rfl⟩
  have := Nat.log_mul_base (n := T * 2) one_lt_two (by omega)
  have := Nat.log_mul_base (n := T) one_lt_two (by omega)
  have := Nat.log_mono_right (b := 2) (by omega : Nat.clog 2 N ≤ T * 2 * 2)
  obtain ⟨d, rfl⟩ : ∃ d, l = L + d := ⟨l - L, by omega⟩
  have hX : x ^ (L + d) * w = x ^ L * (x ^ d * w) := by ring
  have w291978 := (Nat.mul_le_mul_right (x ^ (L + d) * w) (Nat.mul_le_mul_left W w844260)).trans
    (Eq.trans_le (by ring) (Nat.mul_le_mul_left 2 hR))
  have J := H V w196953 T h i₀ i₁ v₀ K n E i W N _ τ (x ^ d * w) L
    (W * 2 ^ Nat.clog 2 N * (x ^ (L + d) * w)) hi (by omega) hL w624311
    ((Nat.mul_le_mul_left C' (Nat.pow_le_pow_left (by omega) 5)).trans
      (hw.trans (Nat.le_mul_of_pos_left w (Nat.one_le_pow d x x1))))
    (hn.mul_left _) (le_of_eq (by rw [hX])) (by rw [hX]; gcongr) (w573381.trans (by gcongr))
    ((Nat.mul_le_mul_left C' w291978).trans hT)
  rw [← hX] at J
  have w459173 : 0 < Λ := (w362215 _).trans hΛ
  have :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (C' * K) (Nat.le_add_right L d)) w291978) hΛ
  have := (Nat.mul_le_mul (Nat.mul_le_mul_left C' (Nat.le_add_right L d)) w291978).trans
    (Nat.le_mul_of_pos_right _ w459173)
  have : C' * K * (L + d) * (2 * R) * Λ = K * (2 * C' * (L + d) * Λ * R) := by ring
  have : C' * (L + d) * (2 * R) * Λ = 2 * C' * (L + d) * Λ * R := by ring
  refine v505362.mono J ?_ (w831214 E.1 hi (by simp only [w601501]; omega)) le_rfl le_rfl le_rfl le_rfl
  simp only [w926654.Le, w789624, w601501]; omega

end w147677
end
end w357961.v810778
