module

public import P.M28257

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
open MeasureTheory
namespace w883580
open w357961 w903466 w904492

variable {A : v746865} (P : Nat.Primes)

theorem w897078 {k : ℕ} (D : v999155 A.M k) (hk : 2 ≤ k) {R₀ : ℕ} (hR : ∀ v, D.R v ≤ R₀) {s t : ℤ}
    (hst : s ≠ t) (hP : ((P : ℕ) : ℤ) ∣ s - t) (ht : D.w932892 ((t : ℚ), 1)) :
    dist ((A.pl P).v885041 ((k : ℝ≥0)⁻¹ • (D.v565840.v892529 ((t : ℚ), 1)).w219048))
        ((A.pl P).v885041 ((k : ℝ≥0)⁻¹ • (D.v565840.v892529 ((s : ℚ), 1)).w219048)) ^ 2 ≤
      4 * R₀ + 2 * (∫ a, w630965 P (D.v565840.step a) s (2 * ((R₀ + 1 : ℕ) : ℝ))) / k := by
  have hm : v296260 (A.M.Sub Unit) = 1 := w080701.w280452 A
  have w306636 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have w218222 : ((k : ℝ≥0)) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have w802658 : ((k : ℝ≥0)⁻¹) ≠ 0 := inv_ne_zero w218222
  have ht' : ((t : ℚ), (1 : ℚ)) ≠ 0 := by simp
  have hs' : ((s : ℚ), (1 : ℚ)) ≠ 0 := by simp
  have hz : w327685 (w381057 (R₀ + 1) ((k : ℝ≥0)⁻¹ • D.v565840.v892529 ((t : ℚ), 1))) (R₀ + 1) := w179018 (R₀ + 1) _
  have htc := w360276 P D.v565840 hst hP hz
  rw [D.w818702 hs'] at htc
  have w557112 : (w320320 t).det ≠ 0 := by simp [w320320, Matrix.det_fin_two]
  have w286148 : (-(w320320 t) 0 1, (w320320 t) 0 0) = ((t : ℚ), (1 : ℚ)) := by simp [w320320]
  have hoff : D.w932892 (-(w320320 t) 0 1, (w320320 t) 0 0) := by rw [w286148]; exact ht
  have hct := w904492.w130284 A.mass D hk (w320320 t) w557112 hoff (k : ℝ≥0) (by simp) w218222 _ (R₀ + 1) hz
  dsimp only at hct
  rw [w286148, ← D.w775319 ht] at hct
  have w098450 := w646757 D ht'
  have w789555 := w613835 D hs' ht'
  have w833458 := D.w093978 ht'
  generalize D.v565840.v892529 ((t : ℚ), 1) = w384056 at hz htc hct w098450 w789555 w833458 ⊢
  generalize D.v565840.v892529 ((s : ℚ), 1) = w357067 at htc w789555 ⊢
  generalize w080598 : w381057 (R₀ + 1) ((k : ℝ≥0)⁻¹ • w384056) = z at hz htc hct
  generalize w414730 : (∫ a, w630965 P (D.v565840.step a) s (2 * ((R₀ + 1 : ℕ) : ℝ))) = I at htc ⊢
  set v := A.pl P with w573381
  have w433012 : ((k : ℝ≥0)⁻¹ • w384056.w219048).v463997 = 0 := by rw [w560912.w064075, w560912.w432460 hm, mul_zero]
  have w240830 : ((k : ℝ≥0)⁻¹ • w357067.w219048).v463997 = 0 := by rw [w560912.w064075, w560912.w432460 hm, mul_zero]
  have hδ : dist z.w219048 ((k : ℝ≥0)⁻¹ • w384056.w219048) ≤ 1 := by
    rw [← w722013 w802658 w384056, ← w080598]
    exact (w560912.w473092 hm _ _).trans (w975970 (by omega) w833458 (w421101 D hR))
  have w522544 : 0 ≤ dist z.w219048 ((k : ℝ≥0)⁻¹ • w384056.w219048) := dist_nonneg
  have hr : w225675 ((k : ℝ≥0)⁻¹ • w384056.w219048) * k = w225675 w384056.w219048 := by
    rw [w889675]; push_cast; field_simp
  have hrs : w225675 ((k : ℝ≥0)⁻¹ • w357067.w219048) = w225675 ((k : ℝ≥0)⁻¹ • w384056.w219048) := by
    rw [w889675, w889675, w789555]
  have hr0 : 0 ≤ w225675 ((k : ℝ≥0)⁻¹ • w384056.w219048) := w603083 _
  have hrR : w225675 ((k : ℝ≥0)⁻¹ • w384056.w219048) ≤ R₀ := by
    have h2 : (D.w492462 : ℝ) ≤ k * R₀ := by exact_mod_cast w421101 D hR
    nlinarith
  generalize w350856 : w225675 ((k : ℝ≥0)⁻¹ • w384056.w219048) = r at hr hrs hr0 hrR
  have w593734 : (k : ℝ) * r ^ 2 - dist z.w219048 ((k : ℝ≥0)⁻¹ • w384056.w219048) * ((k : ℝ) * r) - I ≤ v.b w357067 (v.v885041 z) := by
    rw [← hr] at hct
    push_cast at hct
    have e : (r * k) ^ 2 / k = k * r ^ 2 := by field_simp
    nlinarith [hct, htc, e]
  have hb : ∀ n, v.b ((k : ℝ≥0)⁻¹ • w357067.w219048) n = (k : ℝ)⁻¹ * v.b w357067 n := by
    intro n
    rw [← w722013 w802658 w357067]
    show v.b (((k : ℝ≥0)⁻¹ • w357067).v933416 (-((k : ℝ≥0)⁻¹ • w357067).v463997)) n = _
    rw [v.w110835]
    push_cast
    rfl
  have w362322 : r ^ 2 - dist z.w219048 ((k : ℝ≥0)⁻¹ • w384056.w219048) * r - I / k ≤
      v.b ((k : ℝ≥0)⁻¹ • w357067.w219048) (v.v885041 z) := by
    rw [hb]
    have : r ^ 2 - dist z.w219048 ((k : ℝ≥0)⁻¹ • w384056.w219048) * r - I / k =
        (k : ℝ)⁻¹ * ((k : ℝ) * r ^ 2 - dist z.w219048 ((k : ℝ≥0)⁻¹ • w384056.w219048) * ((k : ℝ) * r) - I) := by
      field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left w593734 (inv_nonneg.2 w306636.le)
  have w483633 : v.w907786 (v.v885041 z) = 0 := (v.w453492 z z).2.1
  have hvt : v.w907786 (v.v885041 ((k : ℝ≥0)⁻¹ • w384056.w219048)) = 0 := (v.w453492 ((k : ℝ≥0)⁻¹ • w384056.w219048) 0).2.1
  have hν : dist (v.v885041 z) (v.v885041 ((k : ℝ≥0)⁻¹ • w384056.w219048)) ≤ dist z.w219048 ((k : ℝ≥0)⁻¹ • w384056.w219048) := by
    have := (v.w453492 z ((k : ℝ≥0)⁻¹ • w384056.w219048)).1
    rwa [w738729 w433012] at this
  have w058641 : v.b ((k : ℝ≥0)⁻¹ • w357067.w219048) (v.v885041 z) - v.b ((k : ℝ≥0)⁻¹ • w357067.w219048) (v.v885041 ((k : ℝ≥0)⁻¹ • w384056.w219048)) ≤
      r * dist z.w219048 ((k : ℝ≥0)⁻¹ • w384056.w219048) := by
    have h := w091262 v w240830 w483633 hvt
    rw [hrs] at h
    calc _ ≤ |v.b ((k : ℝ≥0)⁻¹ • w357067.w219048) (v.v885041 z) - v.b ((k : ℝ≥0)⁻¹ • w357067.w219048) (v.v885041 ((k : ℝ≥0)⁻¹ • w384056.w219048))| :=
          le_abs_self _
      _ ≤ r * dist (v.v885041 z) (v.v885041 ((k : ℝ≥0)⁻¹ • w384056.w219048)) := h
      _ ≤ r * dist z.w219048 ((k : ℝ≥0)⁻¹ • w384056.w219048) := mul_le_mul_of_nonneg_left hν hr0
  have w572701 := (v.w429547 ((k : ℝ≥0)⁻¹ • w357067.w219048) ((k : ℝ≥0)⁻¹ • w357067.w219048)).2 _ hvt
  rw [v.w128974, w738729 w433012, w738729 w240830, hrs, w350856] at w572701
  have hδr : dist z.w219048 ((k : ℝ≥0)⁻¹ • w384056.w219048) * r ≤ R₀ := by nlinarith
  have e2 : 2 * I / k = 2 * (I / k) := by ring
  rw [e2]
  nlinarith [w362322, w058641, w572701, hδr]

end w883580
