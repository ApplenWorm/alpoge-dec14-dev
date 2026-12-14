module

public import P.M71561
public import P.M28133
import P.M27479
import P.M88122
import P.M14974
import P.M10674
import P.M78171

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w001798

variable {h : v166225 L} {c : v916385 h.toExt}

theorem w716387 (h : v166225 L) (p : v921748 L) : 0 ≤ h.w866283 p :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)) (Nat.cast_nonneg _)

theorem v734543 (S : ∀ p : v921748 L, w379801 h c p) (s : Finset (v921748 L)) : 0 ≤ v384309 S s :=
  Finset.sum_nonneg fun p _ => mul_nonneg (w716387 h p) (S p).w017880

theorem w589119 {S : ∀ p : v921748 L, w379801 h c p} (ν : w055296 S) (y : h.W.M.F) : ν.w878712 y.w219048 = ν.w878712 y := by
  have w774704 : h.v319926 y.w219048 = h.v319926 y := w553956.w865596 h.toExt (-y.v463997) y
  have hs : ∑ p ∈ ν.supp, h.w866283 p * ((S p).off y.w219048 + (S p).b y.w219048 (ν.n p)) =
      ∑ p ∈ ν.supp, h.w866283 p * ((S p).off y + (S p).b y (ν.n p)) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    have e := (S p).v485645.w110835 1 (-y.v463997) y (ν.n p)
    rw [one_smul, NNReal.coe_one, one_mul] at e
    have e' : (S p).b y.w219048 (ν.n p) = (S p).b y (ν.n p) := e
    rw [← (S p).w525156 y, e']
  simp only [w055296.w878712]
  rw [w774704, hs]

theorem w762641 {S : ∀ p : v921748 L, w379801 h c p} (ν : w055296 S) (y : h.W.M.F) :
    ν.w878712 y = w357067 S ν.supp y - ∑ p ∈ ν.supp, h.w866283 p * (S p).b y (ν.n p) := by
  simp only [w055296.w878712, w357067, mul_add, Finset.sum_add_distrib]
  ring

open Classical in
theorem w678899 {S : ∀ p : v921748 L, w379801 h c p} (ν w213851 : w055296 S) {cn w729349 : Finset (v921748 L)} (hd : Disjoint cn w729349)
    (hQ : w213851.supp = cn ∪ w729349) (w173639 : ∀ p ∈ w729349, w213851.n p = ν.n p) (w621878 : ∀ p ∈ cn, w213851.n p = v887503.o)
    (y : h.W.M.F) : w213851.w878712 y = w357067 S (cn ∪ w729349) y - ∑ p ∈ w729349, h.w866283 p * (S p).b y (ν.n p) := by
  rw [w762641 w213851 y, hQ, Finset.sum_union hd]
  have e1 : ∑ p ∈ cn, h.w866283 p * (S p).b y (w213851.n p) = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [w621878 p hp, show (S p).b y v887503.o = 0 from (S p).v485645.w206923 y, mul_zero]
  have e2 : ∑ p ∈ w729349, h.w866283 p * (S p).b y (w213851.n p) = ∑ p ∈ w729349, h.w866283 p * (S p).b y (ν.n p) :=
    Finset.sum_congr rfl fun p hp => by rw [w173639 p hp]
  rw [e1, e2, zero_add]

theorem w898782 (S : ∀ p : v921748 L, w379801 h c p) (s : Finset (v921748 L)) {y : h.W.M.F} {R B δ₀ : ℝ}
    (hy : h.IsRat y R B) (hp : w225675 (w962033 y) ≤ δ₀) : w357067 S s y ≤ B + δ₀ * v384309 S s := by
  have key : ∀ p ∈ s, -(h.w866283 p * (S p).off y) ≤ h.w866283 p * (δ₀ * (S p).len) := by
    intro p _
    have e := (S p).w857930 y hy.mean
    have e2 : w225675 (w962033 y) * (S p).len ≤ δ₀ * (S p).len := mul_le_mul_of_nonneg_right hp (S p).w017880
    have w694113 : -(S p).off y ≤ δ₀ * (S p).len := by linarith
    calc -(h.w866283 p * (S p).off y) = h.w866283 p * (-(S p).off y) := by ring
      _ ≤ h.w866283 p * (δ₀ * (S p).len) := mul_le_mul_of_nonneg_left w694113 (w716387 h p)
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_neg_distrib] at hsum
  have ht : δ₀ * v384309 S s = ∑ p ∈ s, h.w866283 p * (δ₀ * (S p).len) := by
    unfold v384309
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  unfold w357067
  linarith [hy.ht]

theorem w095600 {R R' δ₀ A : ℝ} (hR : 1 ≤ R) (hδ₀ : 0 < δ₀) (w739633 : 20 * δ₀ ≤ 1) (hA : 1 ≤ A) (hR1 : 1 ≤ R')
    (hR' : R' ≤ 3 * R) :
    R' * Real.log (2 * R' / (δ₀ / A)) ≤ 6 * (R * Real.log (R * A / δ₀) ^ 2) := by
  have hRA : 1 ≤ R * A := by nlinarith
  have hX : 20 ≤ R * A / δ₀ := by
    rw [le_div_iff₀ hδ₀]
    nlinarith
  have w437185 : 0 < R * A / δ₀ := by linarith
  have e : 2 * R' / (δ₀ / A) = 2 * R' * A / δ₀ := by
    field_simp
  have h1 : 2 * R' / (δ₀ / A) ≤ 6 * (R * A / δ₀) := by
    rw [e, mul_div_assoc']
    exact div_le_div_of_nonneg_right (by nlinarith) hδ₀.le
  have w112245 : 1 ≤ 2 * R' / (δ₀ / A) := by
    rw [e, le_div_iff₀ hδ₀]
    nlinarith
  have hpos : 0 < 2 * R' / (δ₀ / A) := by linarith
  have w502370 : Real.log (2 * R' / (δ₀ / A)) ≤ Real.log 6 + Real.log (R * A / δ₀) := by
    rw [← Real.log_mul (by norm_num) w437185.ne']
    exact Real.log_le_log hpos h1
  have w137266 : Real.log 6 ≤ Real.log (R * A / δ₀) := Real.log_le_log (by norm_num) (by linarith)
  have w345303 : 1 ≤ Real.log (R * A / δ₀) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (R * A / δ₀) := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have w823810 : 0 ≤ Real.log (2 * R' / (δ₀ / A)) := Real.log_nonneg w112245
  calc R' * Real.log (2 * R' / (δ₀ / A)) ≤ (3 * R) * (2 * Real.log (R * A / δ₀)) :=
        mul_le_mul hR' (by linarith) w823810 (by linarith)
    _ = 6 * (R * Real.log (R * A / δ₀)) := by ring
    _ ≤ 6 * (R * Real.log (R * A / δ₀) ^ 2) := by
        have hq : Real.log (R * A / δ₀) ≤ Real.log (R * A / δ₀) ^ 2 := by nlinarith
        have := mul_le_mul_of_nonneg_left hq (by linarith : (0 : ℝ) ≤ R)
        linarith

theorem w143234 {R R₂ δ₀ Θ W : ℝ} (hR : 1 ≤ R) (hδ₀ : 0 < δ₀) (w739633 : 20 * δ₀ ≤ 1) (hΘ : 0 ≤ Θ)
    (hW : 0 ≤ W) (hR1 : 1 ≤ R₂) (hR₂ : R₂ ≤ 6 * R) :
    R₂ * Real.log (2 * R₂ * (1 + Θ)) ^ 2 ≤ 6 * (R * Real.log (R * (1 + Θ + W) / δ₀) ^ 2) := by
  have hpos : 0 < 2 * R₂ * (1 + Θ) := by positivity
  have hle : 2 * R₂ * (1 + Θ) ≤ R * (1 + Θ + W) / δ₀ := by
    rw [le_div_iff₀ hδ₀]
    calc 2 * R₂ * (1 + Θ) * δ₀ = R₂ * ((1 + Θ) * (2 * δ₀)) := by ring
      _ ≤ (6 * R) * ((1 + Θ) * (2 * δ₀)) := mul_le_mul_of_nonneg_right hR₂ (by positivity)
      _ = R * (1 + Θ) * (12 * δ₀) := by ring
      _ ≤ R * (1 + Θ) * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ R * (1 + Θ + W) := by nlinarith
  have w823810 : 0 ≤ Real.log (2 * R₂ * (1 + Θ)) := Real.log_nonneg (by nlinarith)
  have w701380 : Real.log (2 * R₂ * (1 + Θ)) ≤ Real.log (R * (1 + Θ + W) / δ₀) := Real.log_le_log hpos hle
  have hsq : Real.log (2 * R₂ * (1 + Θ)) ^ 2 ≤ Real.log (R * (1 + Θ + W) / δ₀) ^ 2 := by nlinarith
  calc R₂ * Real.log (2 * R₂ * (1 + Θ)) ^ 2 ≤ (6 * R) * Real.log (R * (1 + Θ + W) / δ₀) ^ 2 :=
        mul_le_mul hR₂ hsq (sq_nonneg _) (by linarith)
    _ = 6 * (R * Real.log (R * (1 + Θ + W) / δ₀) ^ 2) := by ring

end w001798

open Classical in
theorem w379801.w386260 : ∃ C : ℝ, 0 < C ∧ ∀ (h : v166225 L) (w809109 : ℝ) (m0 : ℕ), v602443 h w809109 m0 →
    ∀ (c : v916385 h.toExt) (S : ∀ p : v921748 L, w379801 h c p) (ν w213851 : w055296 S) (cn w729349 : Finset (v921748 L)),
    Disjoint cn w729349 → ν.supp = cn ∪ w729349 → w213851.supp = cn ∪ w729349 → (∀ p ∈ w729349, w213851.n p = ν.n p) →
    (∀ p ∈ cn, w213851.n p = v887503.o) →
    ∀ (yp w989778 y₂ : h.W.M.F) (R B₁ B₂ B₃ δ₀ W : ℝ), 1 ≤ R → h.IsRat yp R B₁ → h.IsRat w989778 R B₂ →
    h.IsRat y₂ R B₃ → w225675 (w962033 yp) ≤ δ₀ → w225675 (w962033 w989778) ≤ δ₀ → w225675 (w962033 y₂) ≤ δ₀ → 0 < δ₀ →
    20 * δ₀ * (1 + v384309 S (cn ∪ w729349)) ≤ 1 → 0 ≤ W →
    ∑ p ∈ cn ∪ w729349, h.w866283 p * dist (ν.n p) v887503.o ≤ W →
    ∃ p₁ p₂ : h.W.M.F, p₁.v463997 = 0 ∧ p₂.v463997 = 0 ∧
      dist p₁ (yp ⊞₂ w989778) ≤ 8 * (δ₀ / (1 + v384309 S (cn ∪ w729349) + W)) ∧
      dist p₂ (p₁ ⊞₂ y₂) ≤ 8 * (δ₀ / (1 + v384309 S (cn ∪ w729349) + W)) ∧
      ν.w878712 p₁ ≤ B₁ + B₂ - ∑ p ∈ cn ∪ w729349, h.w866283 p * ((S p).b yp (ν.n p) + (S p).b w989778 (ν.n p)) +
          (C * w809109 * R * Real.log (R * (1 + v384309 S (cn ∪ w729349) + W) / δ₀) ^ 2 + 10) ∧
      w213851.w878712 p₁ = ν.w878712 p₁ + ∑ p ∈ cn, h.w866283 p * (S p).b p₁ (ν.n p) ∧
      -(C * w809109 * R * Real.log (R * (1 + v384309 S (cn ∪ w729349) + W) / δ₀) ^ 2 + 10) ≤
        w213851.w878712 p₁ + B₃ - ∑ p ∈ w729349, h.w866283 p * (S p).b y₂ (ν.n p) +
          ∑ p ∈ w729349, h.w866283 p * (S p).b p₂ (ν.n p) := by
  obtain ⟨w929030, hCF, w017495⟩ := w379801.v089797 (L := L)
  refine ⟨6 * w929030 + 12, by positivity, ?_⟩
  intro h w809109 m0 hL c S ν w213851 cn w729349 hdisj w109850 w034466 w173639 w621878 yp w989778 y₂ R B₁ B₂ B₃ δ₀ W hR hyp hyA hy₂ hpp w840784 hp2
    hδ₀ w740289 hW w520554
  have hm := w553956.w136977 h.toExt
  have w916902 : 0 ≤ w809109 := by linarith [hL.hundred]
  have hΘ : 0 ≤ v384309 S (cn ∪ w729349) := w001798.v734543 S _
  obtain ⟨Θ, w064149⟩ : ∃ Θ, Θ = v384309 S (cn ∪ w729349) := ⟨_, rfl⟩
  rw [← w064149] at w740289 hΘ ⊢
  have hA : 1 ≤ 1 + Θ + W := by linarith
  obtain ⟨δ, w930953⟩ : ∃ δ, δ = δ₀ / (1 + Θ + W) := ⟨_, rfl⟩
  rw [← w930953]
  have w082940 : 0 < δ := by rw [w930953]; exact div_pos hδ₀ (by linarith)
  have w104521 : δ * (1 + Θ + W) = δ₀ := by rw [w930953]; exact div_mul_cancel₀ δ₀ (by linarith)
  have w649866 : δ ≤ δ₀ := by rw [w930953]; exact div_le_self hδ₀.le hA
  have w739633 : 20 * δ₀ ≤ 1 := by nlinarith
  have w748546 : δ₀ * Θ ≤ 1 / 20 := by nlinarith
  have h4 : ∀ x : ℝ, x ≤ W → 4 * δ * (Θ + x) ≤ 4 * δ₀ := by
    intro x hx
    nlinarith [mul_le_mul_of_nonneg_left hx w082940.le]
  have hℓ : 0 ≤ w809109 * (R * Real.log (R * (1 + Θ + W) / δ₀) ^ 2) := by positivity
  have w534591 : 0 ≤ w929030 * (w809109 * (R * Real.log (R * (1 + Θ + W) / δ₀) ^ 2)) := by positivity
  obtain ⟨w680947, w020604, w243174, -, ad, am, ap, w338194⟩ := w379801.w847972 S hyp w082940
  obtain ⟨yb, w528889, bM, -, w236842, w221899, bp, w044916⟩ := w379801.w847972 S hyA w082940
  have w388548 := w379801.w821807 ν hL.box w082940 (by linarith only [hR, w082940] : δ ≤ R + 2 * δ) w020604 w528889 w243174 bM
  have w048111 : |(w680947 ⊞₂ yb).v463997| ≤ 4 * δ := by
    have am' := abs_le.1 am
    have w542495 := abs_le.1 w221899
    rw [w560912.w115079]
    exact abs_le.2 ⟨by linarith only [am'.1, w542495.1], by linarith only [am'.2, w542495.2]⟩
  have w492387 : dist (w680947 ⊞₂ yb).w219048 (w680947 ⊞₂ yb) = |(w680947 ⊞₂ yb).v463997| := v645675.w979750 hm _
  have d1 : dist (w680947 ⊞₂ yb).w219048 (yp ⊞₂ w989778) ≤ 8 * δ := by
    have t1 := dist_triangle (w680947 ⊞₂ yb).w219048 (w680947 ⊞₂ yb) (yp ⊞₂ w989778)
    have t2 := w933315 w680947 yb yp w989778
    linarith only [t1, t2, w492387, w048111, ad, w236842]
  have w760332 := w001798.w589119 ν (w680947 ⊞₂ yb)
  have w831651 := w338194 ν
  have w089937 := w044916 ν
  rw [w109850, ← w064149] at w831651 w089937
  have w749762 := w001798.w762641 ν yp
  have w537761 := w001798.w762641 ν w989778
  rw [w109850] at w749762 w537761
  have Hyp := w001798.w898782 S (cn ∪ w729349) hyp hpp
  have w458514 := w001798.w898782 S (cn ∪ w729349) hyA w840784
  rw [← w064149] at Hyp w458514
  have hsplit : ∑ p ∈ cn ∪ w729349, h.w866283 p * ((S p).b yp (ν.n p) + (S p).b w989778 (ν.n p)) =
      ∑ p ∈ cn ∪ w729349, h.w866283 p * (S p).b yp (ν.n p) + ∑ p ∈ cn ∪ w729349, h.w866283 p * (S p).b w989778 (ν.n p) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => mul_add _ _ _
  have w400209 := w001798.w095600 (R' := R + 2 * δ) hR hδ₀ w739633 hA (by linarith only [hR, w082940])
    (by linarith only [hR, w649866, w739633])
  rw [← w930953] at w400209
  have w152260 := mul_le_mul_of_nonneg_left w400209 w916902
  have w683426 : ν.w878712 (w680947 ⊞₂ yb).w219048 ≤ B₁ + B₂ -
      ∑ p ∈ cn ∪ w729349, h.w866283 p * ((S p).b yp (ν.n p) + (S p).b w989778 (ν.n p)) +
        ((6 * w929030 + 12) * w809109 * R * Real.log (R * (1 + Θ + W) / δ₀) ^ 2 + 10) := by
    have t := h4 _ w520554
    linarith only [w760332, w388548, w831651, w089937, t, w749762, w537761, Hyp, w458514, hsplit, w152260, w748546, w739633, hℓ, w534591]
  have r1 : h.IsRat (w680947 ⊞₂ yb).w219048 (2 * R + 8 * δ) (h.v319926 (w680947 ⊞₂ yb)) :=
    w553956.mono (w553956.w219048 (w553956.w939227 h.toExt w020604 w528889) (w032032.box ⟨w243174.2.1, w243174.2.2⟩ ⟨bM.2.1, bM.2.2⟩))
      (by linarith only [w048111]) le_rfl
  have r2 : h.IsRat y₂ (2 * R + 8 * δ) B₃ := w553956.mono hy₂ (by linarith only [hR, w082940]) le_rfl
  obtain ⟨q, w338216, w654380, -, w914363, w693447, qp, w989692⟩ := w379801.w847972 S r1 w082940
  obtain ⟨z, w975828, w966821, -, w084346, w622489, zp, w595411⟩ := w379801.w847972 S r2 w082940
  have w391494 := w379801.w821807 w213851 hL.box w082940 (by linarith only [hR, w082940] : δ ≤ 2 * R + 8 * δ + 2 * δ) w338216 w975828 w654380 w966821
  have w070656 : |(q ⊞₂ z).v463997| ≤ 4 * δ := by
    have w310217 := abs_le.1 w693447
    have w369382 := abs_le.1 w622489
    rw [w560912.w115079]
    exact abs_le.2 ⟨by linarith only [w310217.1, w369382.1], by linarith only [w310217.2, w369382.2]⟩
  have w120576 : dist (q ⊞₂ z).w219048 (q ⊞₂ z) = |(q ⊞₂ z).v463997| := v645675.w979750 hm _
  have d2 : dist (q ⊞₂ z).w219048 ((w680947 ⊞₂ yb).w219048 ⊞₂ y₂) ≤ 8 * δ := by
    have t1 := dist_triangle (q ⊞₂ z).w219048 (q ⊞₂ z) ((w680947 ⊞₂ yb).w219048 ⊞₂ y₂)
    have t2 := w933315 q z (w680947 ⊞₂ yb).w219048 y₂
    linarith only [t1, t2, w120576, w070656, w914363, w084346]
  have w080042 : h.IsRat (q ⊞₂ z).w219048 (4 * R + 24 * δ) (h.v319926 (q ⊞₂ z)) :=
    w553956.mono (w553956.w219048 (w553956.w939227 h.toExt w338216 w975828) (w032032.box ⟨w654380.2.1, w654380.2.2⟩ ⟨w966821.2.1, w966821.2.2⟩))
      (by linarith only [w070656]) le_rfl
  have hpr : w225675 (w962033 (q ⊞₂ z).w219048) ≤ 19 * δ₀ := by
    have e1 := w849039.w188791 (q ⊞₂ z).w219048 (q ⊞₂ z)
    have e2 := v166225.w020176 h q z
    have w694113 := w849039.w188791 (w680947 ⊞₂ yb).w219048 (w680947 ⊞₂ yb)
    have w033666 := v166225.w020176 h w680947 yb
    linarith only [e1, e2, w694113, w033666, w492387, w120576, w048111, w070656, qp, zp, ap, bp, hpp, w840784, hp2, w649866]
  have hfl : w225675 (w962033 (q ⊞₂ z).w219048) * (1 + v384309 S (cn ∪ w729349)) ≤ 1 := by
    rw [← w064149]
    have t := mul_le_mul_of_nonneg_right hpr (by linarith only [hΘ] : (0 : ℝ) ≤ 1 + Θ)
    linarith only [t, w740289]
  have fl := (w017495 h w809109 m0 hL c S (cn ∪ w729349) (q ⊞₂ z).w219048 (4 * R + 24 * δ) _ w080042 (by linarith only [hR, w082940]) hfl).1
  rw [← w064149] at fl
  have hF := w001798.w143234 (R₂ := 4 * R + 24 * δ) (W := W) hR hδ₀ w739633 hΘ hW
    (by linarith only [hR, w082940]) (by linarith only [hR, w649866, w739633])
  have hF' := mul_le_mul_of_nonneg_left hF (by positivity : (0 : ℝ) ≤ w929030 * w809109)
  have w238992 := w001798.w095600 (R' := 2 * R + 8 * δ + 2 * δ) hR hδ₀ w739633 hA
    (by linarith only [hR, w082940]) (by linarith only [hR, w649866, w739633])
  rw [← w930953] at w238992
  have w669096 := mul_le_mul_of_nonneg_left w238992 w916902
  have w447747 : ∑ p ∈ cn ∪ w729349, h.w866283 p * dist (w213851.n p) v887503.o ≤ W := by
    refine le_trans (Finset.sum_le_sum fun p hp => ?_) w520554
    rcases Finset.mem_union.1 hp with hp | hp
    · rw [w621878 p hp, dist_self, mul_zero]
      exact mul_nonneg (w001798.w716387 h p) dist_nonneg
    · rw [w173639 p hp]
  have w350383 := w989692 w213851
  have w270513 := w595411 w213851
  rw [w034466, ← w064149] at w350383 w270513
  have w748172 := w001798.w589119 w213851 (q ⊞₂ z)
  have w640528 := w001798.w678899 ν w213851 hdisj w034466 w173639 w621878 (q ⊞₂ z).w219048
  have w964202 := w001798.w678899 ν w213851 hdisj w034466 w173639 w621878 y₂
  have w494258 := w001798.w898782 S (cn ∪ w729349) hy₂ hp2
  rw [← w064149] at w494258
  have w231960 := w001798.w678899 ν w213851 hdisj w034466 w173639 w621878 (w680947 ⊞₂ yb).w219048
  have w661924 := w001798.w762641 ν (w680947 ⊞₂ yb).w219048
  rw [w109850, Finset.sum_union hdisj] at w661924
  refine ⟨(w680947 ⊞₂ yb).w219048, (q ⊞₂ z).w219048, w560912.w432460 hm _, w560912.w432460 hm _, d1, d2, w683426, ?_, ?_⟩
  · rw [w231960, w661924]
    ring
  · have t := h4 _ w447747
    linarith only [fl, hF', w640528, w748172, w391494, w350383, w270513, t, w964202, w494258, w669096, hℓ, w534591, w748546, w739633]

end w920300
