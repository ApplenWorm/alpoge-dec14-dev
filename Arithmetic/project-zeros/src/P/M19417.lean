module

public import P.M59184

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.w181844
open w903466

structure v037641 (s : Sc) (n C₀ p : ℕ) : Prop where
  w144903 : 10 ≤ s.J
  w115822 : 2 ≤ s.t
  w804391 : (n : ℝ) + 1 ≤ s.t
  w571296 : s.t ≤ s.lam
  sq_le : s.t ^ 2 ≤ s.J
  w002612 : 16 * s.lam ^ 2 * w927159 s ≤ 1
  w617991 : ∀ k ≤ 2 * n + 51, Real.log (s.v115716 n C₀ k) ≤ s.J
  w278835 : Real.log (p ^ n : ℕ) ≤ s.t ^ 2
  ratio : ∀ k, 2 * (s.v115716 n C₀ k : ℝ) * s.J ^ 5 ≤ s.v115716 n C₀ (k + 1)
  w299219 : ∀ k, 2 * (p : ℝ) ^ (n + 1) * s.J ^ 5 ≤ s.v115716 n C₀ (k + 1)
  w287106 : 1 ≤ p

theorem w289787 (c : ℕ) : ∀ᶠ s : Sc in v620471, s.lam ^ c * w927159 s ≤ s.w109547 c :=
  (w213420 c).and (w163605 0) |>.mono fun _ h =>
    h.1 _ _ (pow_nonneg (inv_nonneg.2 h.2) 3) le_rfl le_rfl

theorem w807532 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) :
    ∀ᶠ s : Sc in v620471, ∀ p : w353565 C₀ s.J, v037641 s n C₀ p.1 := by
  set M : ℝ := (n + 4) * C₀ + 21
  filter_upwards [w163605 10, w375901 4, w028810 4, w028810 (n + 1), w028810 (n * (C₀ + 1)),
    w861565 (1 + (2 * n + 51) * M) 1, w289787 2, w537993 n (by omega : 1 ≤ C₀)]
    with s w513829 hA h4 ht ht' hl hk ⟨hD1, w750152, w453659⟩ p
  obtain ⟨-, w326185, w308795⟩ := hA
  set B : ℝ := (s.v929462 n C₀ : ℝ)
  have hJ1 : 1 ≤ s.J := by linarith
  have hJC : 1 ≤ s.J ^ C₀ := one_le_pow₀ hJ1
  have hB : 6 * s.J ^ 5 ≤ B := le_trans (calc
    6 * s.J ^ 5 ≤ s.J ^ 15 * s.J ^ 5 := by
        gcongr; linarith [le_self_pow₀ hJ1 (by norm_num : 15 ≠ 0)]
    _ = 1 * s.J ^ 20 := by ring
    _ ≤ _ := by gcongr; exact one_le_pow₀ (by linarith)) w453659
  have hB1 : 1 ≤ B := by nlinarith [one_le_pow₀ (n := 5) hJ1]
  have w240261 : ∀ k, (s.v115716 n C₀ k : ℝ) = B ^ k + 2 := fun k => by simp [Sc.v115716, B]
  have w038255 : 1 ≤ s.t := by linarith
  have htl' : s.t ≤ s.lam := le_trans (le_self_pow₀ w038255 (by norm_num)) w326185
  refine ⟨by linarith, by linarith, by linarith, htl', ?_, ?_, fun k hk' => ?_, ?_, fun k => ?_,
    fun k => ?_, p.1.2.one_lt.le⟩
  · nlinarith [le_self_pow₀ (by linarith : 1 ≤ s.lam) (by norm_num : 4 ≠ 0),
      le_self_pow₀ w038255 (by norm_num : 4 ≠ 0)]
  · have := pow_le_pow_left₀ (inv_nonneg.2 (by linarith)) (inv_anti₀ (by norm_num) (by linarith) :
      s.lam⁻¹ ≤ 4⁻¹) 2
    unfold Sc.w109547 at hk; nlinarith
  · have hD0 : 0 ≤ s.w637976 n C₀ := by linarith
    have : s.lam ≤ s.J := le_trans (le_self_pow₀ (by linarith) (by norm_num)) w308795
    rw [pow_one] at hl
    calc Real.log (s.v115716 n C₀ k) ≤ Real.log (3 * B ^ k) :=
          Real.log_le_log (by rw [w240261]; positivity)
            (by rw [w240261]; linarith [one_le_pow₀ (n := k) hB1])
      _ = Real.log 3 + k * s.w637976 n C₀ := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; rfl
      _ ≤ s.t + (2 * n + 51) * (M * s.t) := by
          gcongr
          · linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
          · exact_mod_cast hk'
      _ ≤ s.J := by linarith
  · have w159769 : Real.log (p.1 : ℕ) ≤ (C₀ + 1) * s.t :=
      calc Real.log (p.1 : ℕ) ≤ Real.log (2 * s.J ^ C₀) :=
          Real.log_le_log (by exact_mod_cast p.1.2.pos) p.2.2
        _ = Real.log 2 + C₀ * s.t := by
            rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow]; rfl
        _ ≤ _ := by linarith [Real.log_two_lt_d9]
    rw [Nat.cast_pow, Real.log_pow]; have : (n : ℝ) * (C₀ + 1) ≤ s.t := by linarith
    nlinarith [mul_le_mul_of_nonneg_left w159769 (Nat.cast_nonneg n)]
  · rw [w240261, w240261, pow_succ B]
    have hx : 1 ≤ B ^ k := one_le_pow₀ hB1
    nlinarith [mul_le_mul_of_nonneg_right hB (by linarith : 0 ≤ B ^ k),
      mul_le_mul_of_nonneg_left hx (pow_pos (by linarith : 0 < s.J) 5).le]
  · calc 2 * ((p.1 : ℕ) : ℝ) ^ (n + 1) * s.J ^ 5
          ≤ (2 * s.J ^ C₀) ^ 2 * (2 * s.J ^ C₀) ^ (n + 1) * s.J ^ 20 := by
          gcongr
          · nlinarith
          · exact p.2.2
          · norm_num
      _ = (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 := by ring
      _ ≤ B ^ (k + 1) + 2 := by linarith [le_self_pow₀ hB1 (by omega : k + 1 ≠ 0)]
      _ = _ := (w240261 _).symm

namespace v037641
variable {s : Sc} {n C₀ p : ℕ} (h : v037641 s n C₀ p)
include h
theorem w179413 : 2 ≤ s.J := by linarith [h.w144903]
theorem w885716 : 0 < s.lam := by linarith [h.w115822, h.w571296]
theorem w005002 : (s.w900349 : ℝ) = s.lam := Real.coe_toNNReal _ h.w885716.le
theorem w684300 : 0 ≤ s.v066965 ∧ s.v066965 ≤ 1 := by
  have ht : 1 ≤ Real.log s.J := le_trans one_le_two h.w115822
  have : 0 ≤ (Real.log s.J)⁻¹ := inv_nonneg.2 (by linarith)
  exact ⟨pow_nonneg this 2, pow_le_one₀ this (inv_le_one_of_one_le₀ ht)⟩
theorem w892923 : s.lam ≤ w999028 s.v066965 s.lam ∧ (w999028 s.v066965 s.lam : ℝ) ≤ 2 * s.lam := by
  obtain ⟨e0, e1⟩ := h.w684300
  have hl := h.w885716
  rw [w999028, v579514, Real.coe_toNNReal _ (mul_nonneg hl.le (by linarith))]; constructor <;> nlinarith
theorem w433810 : v489123 s.v066965 ≤ 1 := by
  obtain ⟨e0, e1⟩ := h.w684300
  have hq : 0 < 1 - s.v066965 / 4 := by linarith
  refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) hq)).trans ?_
  rw [div_sub_one hq.ne', div_le_one hq]; linarith
theorem w886673 (r : ℕ) : 1 ≤ s.w687699 r ∧ (s.w687699 r : ℝ) = s.t ^ r := by
  have h1 : 1 ≤ s.t ^ r := one_le_pow₀ (by linarith [h.w115822])
  have h2 : (s.w687699 r : ℝ) = s.t ^ r := Real.coe_toNNReal _ (by linarith)
  exact ⟨by rw [← NNReal.coe_le_coe, h2, NNReal.coe_one]; exact h1, h2⟩
theorem w241360 {ϱ : ℝ} (w041845 : ϱ ≤ 2 * s.lam) : 4 * ϱ * w927159 s ≤ 1 := by
  have hk := w263417 s
  nlinarith [h.w002612, mul_nonneg (sub_nonneg.2 w041845) hk,
    mul_nonneg (mul_nonneg h.w885716.le hk) (by linarith [h.w115822, h.w571296] : 0 ≤ 2 * s.lam - 1)]
theorem w746282 [NeZero p] : Real.log (Fintype.card (ZMod (p ^ n))) ≤ s.J := by
  rw [ZMod.card]; exact h.w278835.trans h.sq_le
theorem w289578 {k : ℕ} (hk : k ≤ 2 * n + 51) :
    Real.log (Fintype.card (ZMod (s.v115716 n C₀ k))) ≤ s.J := by
  rw [ZMod.card]; exact h.w617991 k hk
theorem v463046 {m q : ℝ} (hq : 0 < q) (hm : m * s.J ^ 5 ≤ q) : m / q ≤ s.J⁻¹ ^ 5 := by
  have : 0 < s.J ^ 5 := by have := h.w179413; positivity
  rwa [div_le_iff₀ hq, inv_pow, inv_mul_eq_div, le_div_iff₀ this]
theorem v467792 (a : ℕ) : 0 ≤ s.J⁻¹ ^ (a + 1) ∧ 10 * s.J⁻¹ ^ (a + 1) ≤ s.J⁻¹ ^ a := by
  have i0 : 0 ≤ s.J⁻¹ := inv_nonneg.2 (by linarith [h.w144903])
  have w674330 : s.J⁻¹ ≤ 10⁻¹ := inv_anti₀ (by norm_num) h.w144903
  refine ⟨pow_nonneg i0 _, ?_⟩; rw [pow_succ]
  nlinarith [mul_nonneg (pow_nonneg i0 a) (by linarith : 0 ≤ 1 - 10 * s.J⁻¹)]
theorem w998777 : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) :=
  pow_le_pow_right₀ (by exact_mod_cast h.w287106) n.le_succ
theorem w058736 (k : ℕ) : 2 * (p : ℝ) ^ (n + 1) ≤ s.v115716 n C₀ (k + 1) := by
  have : 1 ≤ s.J ^ 5 := one_le_pow₀ (by linarith [h.w144903])
  nlinarith [h.w299219 k, pow_nonneg (Nat.cast_nonneg (α := ℝ) p) (n + 1)]
theorem w700917 (k : ℕ) : (p : ℝ) ^ n / s.v115716 n C₀ (k + 1) ≤ s.J⁻¹ ^ 5 := by
  have : 0 ≤ s.J ^ 5 := by have := h.w179413; positivity
  refine h.v463046 (Nat.cast_pos.2 (NeZero.pos _)) ?_
  nlinarith [h.w299219 k, mul_le_mul_of_nonneg_right h.w998777 this,
    mul_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) p) (n + 1)) this]

end v037641

end w357961.w080701.w181844
