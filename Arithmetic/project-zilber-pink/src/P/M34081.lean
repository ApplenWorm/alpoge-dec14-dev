module
public import P.M33057
import P.M88122

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086.w514036
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w732390 {L : Type} [w694147 L] {x : w560912 L} {R : ℝ} (h : w032032 x R) : x ≤ w560912.const R := by
  intro a
  rw [w560912.w683294]
  split_ifs with ha
  · exact le_top
  · exact le_of_eq (h.2 a (not_le.mp ha))

theorem w901276 {L : Type} [w694147 L] {x : w560912 L} {R : ℝ} (h : w032032 x R) : w560912.const (-R) ≤ x := by
  intro a
  rw [w560912.w683294]
  split_ifs with ha
  · calc (⊤ : L) = x.step (-R) := h.1.symm
      _ ≤ x.step a := x.anti ha
  · exact bot_le

theorem w873406 {S δ R R' : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) (w221876 : 0 ≤ R) (w887233 : 0 ≤ R')
    (hR : R ≤ S) (hR' : R' ≤ S) :
    max R R' + 2 * (δ / 40) ≤ R + R' + 1 ∧ max R R' + 2 * (δ / 40) ≤ 2 * S ∧
      Real.log (2 * (max R R' + 2 * (δ / 40)) / (δ / 40)) ≤ 3 * Real.log S := by
  have hS0 : 0 < S := by linarith
  have w522544 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hmax : max R R' ≤ R + R' := max_le (by linarith) (by linarith)
  have w309076 : max R R' ≤ S := max_le hR hR'
  have hm0 : 0 ≤ max R R' := le_trans w221876 (le_max_left R R')
  refine ⟨by linarith, by linarith, ?_⟩
  have hSd : 1 ≤ S * δ := by rw [div_le_iff₀ hS0] at hδ; linarith
  have h2 : 2 * (max R R' + 2 * (δ / 40)) / (δ / 40) ≤ S ^ 3 := by
    rw [div_le_iff₀ (by positivity)]
    have h3 : 80 * S * 1 ≤ 80 * S * (S * δ) := mul_le_mul_of_nonneg_left hSd (by positivity)
    have h4 : S ^ 3 * (δ / 40) = S * (S * δ) * (S / 40) := by ring
    nlinarith [mul_le_mul_of_nonneg_left hSd (by positivity : (0 : ℝ) ≤ S * (S / 40))]
  calc Real.log (2 * (max R R' + 2 * (δ / 40)) / (δ / 40)) ≤ Real.log (S ^ 3) :=
        Real.log_le_log (by positivity) h2
    _ = 3 * Real.log S := by rw [Real.log_pow]; norm_num

theorem w596072 (w : w178017 L) : w357961.v296260 (w.W.M.Sub Unit) = 1 := w322504.w948958.trans w.W.mass

theorem w854693 (w : w178017 L) (q : v921748 L) : w357961.v296260 ((w.A.res q.1.P).M.Sub Unit) = 1 :=
  w322504.w948958.trans (w.A.res q.1.P).mass

theorem w284318 (w : w178017 L) (q : v921748 L) (y z : w.W.M.F) :
    dist y z ^ 2 = dist (w.w420401 q y) (w.w420401 q z) ^ 2 +
      2 * (w530770 (w.w420401 q y).w219048 (w.w420401 q z).w219048 - w530770 y.w219048 z.w219048) := by
  obtain ⟨m1, n1⟩ := v166225.w194888 (h := w.tov166225) q y
  obtain ⟨w066881, w570428⟩ := v166225.w194888 (h := w.tov166225) q z
  rw [w560912.w401340 (w854693 w q), w560912.w401340 (w596072 w), m1, w066881]
  unfold w530770
  rw [n1, w570428]
  ring

theorem w694894 (w : w178017 L) (p : v921748 L) {y z : w.W.M.F} (hy : w.w152852 y) (hz : w.w152852 z) {R : ℝ}
    (hR : 0 < R) :
    0 ≤ w.w046855 p y z R ∧
      dist (w.w420401 p (y ⊞₂ z)) (w.w420401 p y ⊞₂ w.w420401 p z) ^ 2 ≤ 8 * R * w.w046855 p y z R ∧
        dist y z ^ 2 ≤ dist (w.w420401 p y) (w.w420401 p z) ^ 2 + 8 * R * w.w046855 p y z R := by
  have e := v166225.w648851 (h := w.tov166225) (p := p) hy hz hR
  have i := v166225.w934199 (h := w.tov166225) p y z
  have d := w284318 w p y z
  have s := sq_nonneg (dist (w.w420401 p (y ⊞₂ z)) (w.w420401 p y ⊞₂ w.w420401 p z))
  have w376869 : 0 ≤ 8 * R * w.w046855 p y z R := by linarith
  exact ⟨(mul_nonneg_iff_of_pos_left (by positivity)).1 w376869, by linarith, by linarith⟩

def w079723 (w : w178017 L) : w.v001272 := ⟨∅, fun _ => v887503.o, fun q => (w.v485645 q).w464316⟩

theorem w038400 (w : w178017 L) (x : w.W.M.F) : w.w664959 (w079723 w) x = w.v319926 x := by
  simp [v166225.w664959, w079723]

theorem w251824 (w : w178017 L) {y : w.W.M.F} (hy : w.w152852 y) (c : ℝ) : w.w152852 (y.v933416 c) := by
  refine ⟨hy.1.subset ?_, fun a => ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨a - c, by simp only [w560912.w328518]⟩
  · simp only [w560912.w328518]
    exact hy.2 (a - c)

theorem w374367 (w : w178017 L) {P : Nat.Primes} (hP : P ∈ w.w467740) (y : w.W.M.F) :
    w.v040221 P y = w.w420401 (w.w526876 P hP) y := by
  unfold w178017.v040221 w178017.w526876
  rw [dif_pos hP]

end w883580.Field.v690086.w514036
