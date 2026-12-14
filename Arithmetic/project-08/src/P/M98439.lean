module

public import P.M71124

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

variable {V : Val} {w196953 : Frame} {T h i₀ i₁ K : ℕ}

lemma v005872 {b μ e A E D k₀ W₀ v₁ : ℕ} (H : v752461 V w196953 T h i₀ i₁ K b μ e A E D k₀ W₀ v₁) (hF : w196953.Flat i₀ i₁ h)
    (K1 : 1 ≤ K) (w310890 : 0 < μ) (w038366 : e ≤ E) (A2 : 2 ≤ A) (hD : 4000 * (b + 1) ≤ D) (j : ℕ) : ∀ i W k, i₀ ≤ i →
    i + j * E ≤ i₁ → k < μ ^ j → k ≤ T → W₀ ≤ W → v₁ ≤ w907786 W k → A ^ j * D * w907786 W k ≤ 2 ^ T →
    w450218 w196953 T h i ⟨j * E, K * (A ^ j * D * w907786 W k), K * (A ^ j * D * w907786 W k) * (k₀ + 1) ^ 2, 0, A ^ j * D * w907786 W k⟩
      W (2 ^ (2 * k)) (b * k) := by
  have plain : ∀ j i W k, i₀ ≤ i → i + j * E ≤ i₁ → k ≤ k₀ →
      w450218 w196953 T h i ⟨j * E, K * (A ^ j * D * w907786 W k), K * (A ^ j * D * w907786 W k) * (k₀ + 1) ^ 2, 0, A ^ j * D * w907786 W k⟩
        W (2 ^ (2 * k)) (b * k) := fun j i W k hi hi' hk => by
    refine w450218.mono (w450218.v425603 le_rfl) ⟨Nat.zero_le _, Nat.zero_le _, ?_, le_rfl, Nat.zero_le _⟩ (w831214 hF hi hi')
      le_rfl le_rfl le_rfl
    calc W * (1000 * 2 ^ (2 * k) * (b * k + 1) * (2 * k + 1) ^ 2)
        ≤ W * (1000 * 2 ^ (2 * k) * ((b + 1) * (k + 1)) * (2 * (k₀ + 1)) ^ 2) := by
          gcongr
          · linarith [b.zero_le, k.zero_le]
          · omega
      _ = 1 * (1 * (4000 * (b + 1)) * w907786 W k) * (k₀ + 1) ^ 2 := by rw [w907786]; ring
      _ ≤ K * (A ^ j * D * w907786 W k) * (k₀ + 1) ^ 2 := by gcongr; exact Nat.one_le_pow _ _ (by omega)
  induction j with
  | zero => exact fun i W k hi hi' hk _ _ _ _ => plain 0 i W k hi hi' (by simp at hk; omega)
  | succ j ih =>
    intro i W k hi hi' hk hT hW w573381 hvol
    rcases le_or_gt k k₀ with hk₀ | hk₀
    · exact plain _ i W k hi hi' hk₀
    have A1 : 1 ≤ A ^ j := Nat.one_le_pow _ _ (by omega)
    have a1 : 2 * (D * w907786 W k) ≤ A ^ (j + 1) * D * w907786 W k :=
      calc 2 * (D * w907786 W k) = 1 * 2 * D * w907786 W k := by ring
        _ ≤ A ^ j * A * D * w907786 W k := by gcongr
    obtain ⟨W', w247127, w187560, w850106, B⟩ := H i W k hi hk₀ hT hW w573381 (by omega)
    have a2 : 2 * (A ^ j * D * w907786 W' (k / μ)) ≤ A ^ (j + 1) * D * w907786 W k :=
      calc 2 * (A ^ j * D * w907786 W' (k / μ)) = A ^ j * D * (2 * w907786 W' (k / μ)) := by ring
        _ ≤ A ^ j * D * (A * w907786 W k) := by gcongr
        _ = _ := by ring
    rw [add_one_mul] at hi'
    have B' := B _ (by simpa only [add_assoc] using hi') (ih (i + e) W' (k / μ) (by omega) (by omega)
      ((Nat.div_lt_iff_lt_mul w310890).2 hk) ((Nat.div_le_self _ _).trans hT) (hW.trans w247127) (w573381.trans w187560) (by omega))
    refine w450218.mono B' ?_ (w831214 hF hi (by simpa only [add_one_mul] using hi')) le_rfl le_rfl le_rfl
    generalize A ^ (j + 1) * D * w907786 W k = y, A ^ j * D * w907786 W' (k / μ) = y', D * w907786 W k = y'' at *
    have a3 : y' + y'' ≤ y := by omega
    have w560602 := Nat.mul_le_mul_left K a3
    have w531508 := Nat.mul_le_mul_right ((k₀ + 1) ^ 2) w560602
    have w142267 : K * y'' ≤ K * y'' * (k₀ + 1) ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
    simp only [w926654.Le, w223006, w439400, w583800, w755129, w870888, w601501, add_one_mul]
    rw [mul_add] at w560602 w531508
    rw [add_mul] at w531508
    omega

lemma w127794 {e x c : ℕ} (a d : ℕ) (a0 : 0 < a) (d0 : 0 < d) (w838305 : 2 ≤ x) (h : c ^ e ≤ x) :
    ∃ r μ, 0 < r ∧ 2 ≤ μ ∧ d * μ ≤ x ^ r ∧ (a * c ^ r) ^ e ≤ μ ^ 2 := by
  have a1 : 1 ≤ a ^ e := Nat.one_le_pow _ _ a0
  obtain ⟨r, hr⟩ : ∃ r, r = 2 * a ^ e * d * d := ⟨_, rfl⟩
  have h1 : r ≤ x ^ r := (Nat.lt_pow_self w838305).le
  have h2 : 2 * a ^ e * d ≤ x ^ r / d := (Nat.le_div_iff_mul_le d0).2 (hr ▸ h1)
  have h3 := Nat.lt_mul_div_succ (x ^ r) d0
  have h4 : 2 ≤ x ^ r / d := le_trans (by nlinarith) h2
  refine ⟨r, x ^ r / d, by rw [hr]; positivity, h4, Nat.mul_div_le _ _, ?_⟩
  generalize x ^ r / d = μ at *
  calc (a * c ^ r) ^ e = a ^ e * (c ^ e) ^ r := by rw [mul_pow, pow_right_comm]
    _ ≤ a ^ e * x ^ r := by gcongr
    _ ≤ a ^ e * (d * (2 * μ)) := Nat.mul_le_mul_left _ (h3.le.trans (by gcongr; omega))
    _ = 2 * a ^ e * d * μ := by ring
    _ ≤ μ * μ := by gcongr
    _ = μ ^ 2 := (sq μ).symm

lemma w559141 {e A μ k z : ℕ} (e1 : 1 ≤ e) (hA : A ^ e ≤ μ ^ 2) (hk : k ^ 2 ≤ z ^ e) (w617143 : 1 ≤ z) (hz : A ≤ z) :
    A ^ (Nat.log μ k + 1) ≤ z ^ 2 := by
  rw [pow_succ, sq]
  refine Nat.mul_le_mul ?_ hz
  rcases k.eq_zero_or_pos with rfl | w450000
  · simpa using w617143
  refine (Nat.pow_le_pow_iff_left (by omega : e ≠ 0)).1 (le_trans ?_ hk)
  calc (A ^ Nat.log μ k) ^ e = (A ^ e) ^ Nat.log μ k := pow_right_comm ..
    _ ≤ (μ ^ 2) ^ Nat.log μ k := by gcongr
    _ = (μ ^ Nat.log μ k) ^ 2 := pow_right_comm ..
    _ ≤ k ^ 2 := by gcongr; exact Nat.pow_log_le_self μ w450000.ne'

lemma v159485 {l : ℕ} (w079641 : 2 ≤ l) (a : ℕ) : a ≤ l ^ a := (Nat.lt_pow_self w079641).le

lemma w030067 {l : ℕ} (l1 : 1 ≤ l) (a : ℕ) : a ≤ 2 ^ (a * l) :=
  (v159485 le_rfl a).trans (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_right _ l1))

lemma w827167 {x a n T l : ℕ} (w166225 : 3 ≤ l) (hT : T ≤ 2 ^ l) (hn : n ≤ T) :
    x ^ (l + 1) * (n * (a * (7 * T) ^ 5)) ≤ 2 ^ ((2 * x + a + 11) * l) :=
  calc x ^ (l + 1) * (n * (a * (7 * T) ^ 5)) ≤ (2 ^ x) ^ (2 * l) * (2 ^ l * (2 ^ (a * l) * (2 ^ l * 2 ^ l) ^ 5)) := by
        gcongr ?_ * (?_ * (?_ * (?_ * ?_) ^ 5))
        · exact (Nat.pow_le_pow_left (v159485 le_rfl x) _).trans (Nat.pow_le_pow_right (by positivity) (by omega))
        · exact hn.trans hT
        · exact w030067 (by omega) a
        · exact le_trans (by norm_num) (Nat.pow_le_pow_right two_pos w166225)
    _ = _ := by simp only [← pow_mul, ← pow_add]; congr 1; ring

lemma w459166 {y g l : ℕ} (l1 : 1 ≤ l) (h : y ≤ 2 ^ (g * l)) : w553964 y ≤ (g + 1) ^ 3 * l ^ 3 := by
  have h1 := (Nat.log_mono_right (b := 2) h).trans_eq (Nat.log_pow one_lt_two _)
  rw [w553964, ← mul_pow]
  exact Nat.pow_le_pow_left (by rw [add_one_mul]; omega) 3

end w147677
end
end w357961.v810778
