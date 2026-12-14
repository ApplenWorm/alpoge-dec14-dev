module

public import P.M57599
public import P.M78704
import P.M98439

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

def v820467 (e x C C' : ℕ) : Prop := ∀ (V : Val) (w196953 : Frame) (T h i₀ i₁ v₀ K n : ℕ), w038836 V w196953 x C T h i₀ i₁ v₀ K n →
  ∀ (i W k k₀ z lam v : ℕ), i₀ ≤ i → i + lam ≤ i₁ → k ≤ T → k ^ 2 ≤ z ^ e → C' ≤ z → (Nat.log 2 T + 2) ^ C' ≤ lam →
    C' * (n + (Nat.log 2 T + 2) ^ 2) ≤ k₀ → W * 2 ^ (2 * k) * (k + 1) ≤ v → 2 ^ (T / 2 + 2 * k + k₀) * T ^ C' ≤ v →
    C' * v₀ ≤ v → z ^ 2 * lam * v ≤ 2 ^ T →
    w450218 w196953 T h i ⟨lam, z ^ 2 * lam * K * v, z ^ 2 * lam * K * v * (k₀ + 1) ^ 2, 0, z ^ 2 * lam * v⟩ W (2 ^ (2 * k)) k

open w147677 in
theorem v879284 {e x c c₂ C C' : ℕ} (h0 : 1 ≤ e) (h1 : 2 ≤ c) (h2 : c ^ e ≤ x) (h3 : c₂ ^ 2 ≤ 2 ^ C) (h4 : x ≤ C)
    (h5 : 2 ≤ c₂) (H : w234013 x c c₂ C) (H' : w739545 x C C') : ∃ C'', v820467 e x C C'' := by
  have w040329 : c ≤ x := (Nat.le_self_pow (by omega) c).trans h2
  have w035916 : 60 ≤ w383179 C := Nat.le_add_left _ _
  obtain ⟨r, μ, w575353, μ2, hX, hA⟩ := w127794 (32 * (2 * w383179 C + 1)) (4 * w383179 C + 2) (by omega) (by omega)
    (h1.trans w040329) h2
  obtain ⟨A, eA⟩ : ∃ A, A = 32 * (2 * w383179 C + 1) * c ^ r := ⟨_, rfl⟩
  obtain ⟨w720465, eβ⟩ : ∃ g, g = 2 * x + (C' + 1) + 11 := ⟨_, rfl⟩
  obtain ⟨γ, eγ⟩ : ∃ γ, γ = r * C + 1 + (w972846 C μ * 4 * c₂ ^ r + w720465) := ⟨_, rfl⟩
  obtain ⟨D₁, w841569⟩ : ∃ D₁, D₁ = 8 * w972846 C μ * x ^ r * w383179 C := ⟨_, rfl⟩
  obtain ⟨δ, w333905⟩ : ∃ δ, δ = (r * C + 2 + 4 * C' + 3 * 10 ^ 8) * (w720465 + (x ^ r * w383179 C + 1) + 1) ^ 3 * D₁ := ⟨_, rfl⟩
  obtain ⟨C'', w087246, w105579, w358612, w862949, w343697, w330112⟩ : ∃ C'', γ * μ ≤ C'' ∧ A ≤ C'' ∧ δ + 4 ≤ C'' ∧ 3 * r + 6 + 2 ≤ C'' ∧
      2 * (C' + 1) ≤ C'' ∧ C ≤ C'' := ⟨γ * μ + A + (δ + 4) + (3 * r + 8) + 2 * (C' + 1) + C, by omega⟩
  refine ⟨C'', fun V w196953 T h i₀ i₁ v₀ K n E i W k k₀ z lam v hi hi' hk hz w543904 w605702 hk₀ hv1 w291978 w677075 w085552 => ?_⟩
  have w682172 : 10 ^ 8 ≤ T := E.2.2.1
  have n0 : 0 < n := E.2.2.2.1
  have A2 : 2 ≤ A := eA ▸ le_trans (by omega) (Nat.le_mul_of_pos_right _ (by positivity))
  obtain ⟨l, el⟩ : ∃ l, l = Nat.log 2 T + 2 := ⟨_, rfl⟩
  rw [← el] at w605702 hk₀
  have w166225 : 3 ≤ l := by have := Nat.log_pos one_lt_two (show 2 ≤ T by omega); omega
  have hT : T ≤ 2 ^ l := (Nat.lt_pow_succ_log_self one_lt_two T).le.trans (Nat.pow_le_pow_right two_pos (by omega))
  have w446746 : ∀ a, a ≤ C'' → l ^ a ≤ lam := fun a ha => (Nat.pow_le_pow_right (by omega) ha).trans w605702
  have hβ := w827167 (x := x) (a := C' + 1) w166225 hT E.2.2.2.2.1
  rw [← eβ] at hβ
  have w247127 : (C' + 1) * (7 * T) ^ 5 ≤ n * ((C' + 1) * (7 * T) ^ 5) := Nat.le_mul_of_pos_left _ n0
  have w187560 : T ≤ (C' + 1) * (7 * T) ^ 5 :=
    (le_trans (by omega) (Nat.le_self_pow (by omega) (7 * T))).trans (Nat.le_mul_of_pos_left _ C'.succ_pos)
  have w850106 : n ∣ n * ((C' + 1) * (7 * T) ^ 5) := dvd_mul_right _ _
  generalize n * ((C' + 1) * (7 * T) ^ 5) = w₀ at *
  have hΛ : w553964 (x ^ (l + 1) * w₀ * (x ^ r * (w383179 C * T))) ≤ (w720465 + (x ^ r * w383179 C + 1) + 1) ^ 3 * l ^ 3 := by
    refine w459166 (by omega) ?_
    rw [add_mul, add_one_mul, pow_add 2, pow_add 2, ← mul_assoc (x ^ r)]
    gcongr
    exact w030067 (by omega) _
  have w525533 : n + l ^ 2 ≤ γ * (n + l ^ 2) := Nat.le_mul_of_pos_left _ (by omega)
  have w607539 : γ * l ≤ γ * (n + l ^ 2) := Nat.mul_le_mul_left _ (le_add_left (Nat.le_self_pow two_ne_zero l))
  have w017321 : γ ≤ γ * l := Nat.le_mul_of_pos_right _ (by omega)
  have w711478 : w972846 C μ * (4 * (x ^ (l + 1) * w₀) * c₂ ^ r) ≤ 2 ^ (γ * (n + l ^ 2)) :=
    calc _ = w972846 C μ * 4 * c₂ ^ r * (x ^ (l + 1) * w₀) := by ring
      _ ≤ 2 ^ (w972846 C μ * 4 * c₂ ^ r * l) * 2 ^ (w720465 * l) := Nat.mul_le_mul (w030067 (by omega) _) hβ
      _ ≤ 2 ^ (γ * l) := by rw [← pow_add, ← add_mul]; gcongr; omega
      _ ≤ _ := Nat.pow_le_pow_right two_pos w607539
  have w840074 : C'' ≤ k₀ := (Nat.le_mul_of_pos_right _ (by omega)).trans hk₀
  have Lv := v538031 H H' E (by omega) w040329 h4 (by omega) (l := l + 1) (κ := γ * (n + l ^ 2)) (k₀ := k₀)
    (W₀ := 2 ^ (T / 2 + k₀)) w575353 (by omega) hX (by omega) w850106 (le_trans (by gcongr; omega) w247127) (w187560.trans w247127) le_rfl
    (le_trans (by rw [mul_right_comm]; gcongr) hk₀) (by omega) (by omega) w711478
    (Nat.pow_le_pow_right two_pos (by omega)) (Nat.pow_le_pow_right two_pos (by omega)) le_rfl
  rw [← eA, ← w841569] at Lv
  have w905631 := w362215 (x ^ (l + 1) * w₀ * (x ^ r * (w383179 C * T)))
  generalize w553964 (x ^ (l + 1) * w₀ * (x ^ r * (w383179 C * T))) = Λ at *
  obtain ⟨D, w121947⟩ : ∃ D, D = (r * C + 2 + 2 * C' * (l + 1) + 3 * 10 ^ 8) * Λ * D₁ := ⟨_, rfl⟩
  rw [← w121947] at Lv
  have D1 : 4000 * (w383179 C + 1) ≤ D :=
    calc 4000 * (w383179 C + 1) ≤ (0 + 3 * 10 ^ 8) * 1 * (8 * 1 * 1 * w383179 C) := by omega
      _ ≤ D := by
          rw [w121947, w841569]
          gcongr
          exacts [Nat.zero_le _, Nat.succ_pos _, Nat.one_le_pow _ _ (by omega)]
  have D2 : D ≤ lam :=
    calc D ≤ (r * C + 2 + 4 * C' + 3 * 10 ^ 8) * l * ((w720465 + (x ^ r * w383179 C + 1) + 1) ^ 3 * l ^ 3) * D₁ := by
          rw [w121947]
          gcongr
          have a1 : r * C + 2 + 3 * 10 ^ 8 ≤ (r * C + 2 + 3 * 10 ^ 8) * l := Nat.le_mul_of_pos_right _ (by omega)
          have a2 : C' * (l + 1) ≤ C' * (2 * l) := Nat.mul_le_mul_left _ (by omega)
          linarith
      _ = δ * l ^ 4 := by rw [w333905]; ring
      _ ≤ l ^ δ * l ^ 4 := Nat.mul_le_mul_right _ (v159485 (by omega) δ)
      _ ≤ lam := by rw [← pow_add]; exact w446746 _ w358612
  have hj : (Nat.log μ k + 1) * (3 * r + 3 * (l + 1)) ≤ lam :=
    calc _ ≤ l * ((3 * r + 6) * l) := by
          have a1 := (Nat.log_anti_left (n := k) one_lt_two μ2).trans (Nat.log_mono_right hk)
          have a2 : r ≤ r * l := Nat.le_mul_of_pos_right _ (by omega)
          exact Nat.mul_le_mul (by omega) (by linarith)
      _ = (3 * r + 6) * l ^ 2 := by ring
      _ ≤ l ^ (3 * r + 6) * l ^ 2 := Nat.mul_le_mul_right _ (v159485 (by omega) _)
      _ ≤ lam := by rw [← pow_add]; exact w446746 _ w862949
  have hg := w559141 (μ := μ) h0 (eA ▸ hA) hz (by omega) (w105579.trans w543904)
  have P0 : 0 < 2 ^ (2 * k) * (k + 1) := by positivity
  have w352017 : W ≤ v / (2 ^ (2 * k) * (k + 1)) := (Nat.le_div_iff_mul_le P0).2 (mul_assoc W _ _ ▸ hv1)
  have w926680 : 2 ^ (T / 2 + k₀) ≤ v / (2 ^ (2 * k) * (k + 1)) := by
    refine (Nat.le_div_iff_mul_le P0).2 (le_trans ?_ w291978)
    rw [← mul_assoc, ← pow_add, add_right_comm]
    refine Nat.mul_le_mul_left _ (le_trans ?_ (Nat.pow_le_pow_right (by omega) (show 2 ≤ C'' by omega)))
    have := Nat.mul_le_mul_right T (show 2 ≤ T by omega)
    rw [sq]; omega
  have w569026 := Nat.div_mul_le_self v (2 ^ (2 * k) * (k + 1))
  have w632733 := Nat.lt_mul_div_succ v P0
  generalize v / (2 ^ (2 * k) * (k + 1)) = W' at *
  have w882381 : 2 ^ (2 * k) * (k + 1) ≤ W' * (2 ^ (2 * k) * (k + 1)) :=
    Nat.le_mul_of_pos_left _ (lt_of_lt_of_le (by positivity) w926680)
  rw [mul_add_one, mul_comm _ W'] at w632733
  rw [← mul_assoc W'] at w569026 w632733 w882381
  change w907786 W' k ≤ v at w569026
  have w447439 : v ≤ 2 * w907786 W' k := by rw [w907786]; omega
  have y : A ^ (Nat.log μ k + 1) * D * w907786 W' k ≤ z ^ 2 * lam * v := by gcongr
  have w437723 : K * (A ^ (Nat.log μ k + 1) * D * w907786 W' k) ≤ z ^ 2 * lam * K * v :=
    (Nat.mul_le_mul_left K y).trans (le_of_eq (by ring))
  have B := v005872 Lv E.1 E.2.2.2.2.2.1 (by omega) (by omega) A2 D1 (Nat.log μ k + 1) i W' k hi (by omega)
    (Nat.lt_pow_succ_log_self μ2 k) hk w926680 (by have := Nat.mul_le_mul_right v₀ w343697; linarith) (y.trans w085552)
  exact w450218.mono B ⟨hj, w437723, Nat.mul_le_mul_right _ w437723, le_rfl, y⟩ (w831214 E.1 hi hi') w352017 le_rfl
    (Nat.le_mul_of_pos_left _ (by omega))

end
end w357961.v810778
