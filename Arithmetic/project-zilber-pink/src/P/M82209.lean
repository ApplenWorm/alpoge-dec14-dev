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

theorem w331659 {k : ℕ} (D : v999155 A.M k) (u : ℤ) {q : ℕ} (hq : 1 ≤ q) (R : ℕ) (a : ℝ) :
    ∑ i : Fin q, w630965 P (D.v565840.step a) (u + (P : ℕ) * (i : ℕ)) (2 * (R : ℝ)) ≤
      2 * q ^ 2 * (Set.Ioc (-(D.w492462 : ℝ)) D.w492462).indicator 1 a + 2 * R * v121985 P (D.v565840.step a) (u : ZMod P) q := by
  by_cases ha : a ∈ Set.Ioc (-(D.w492462 : ℝ)) D.w492462
  · rw [Set.indicator_of_mem ha]
    have h := w096780 P (D.v565840.deg a) u hq (2 * R)
    push_cast at h
    have hr := w408682 (D.v565840.step a)
    have w423175 : (0 : ℝ) ≤ 2 * q ^ 2 := by positivity
    simp only [Pi.one_apply, mul_one]
    nlinarith
  · rw [Set.indicator_of_notMem ha, mul_zero, zero_add]
    have w472461 := w866371 P (D.v565840.deg a) (u : ZMod P) q
    have hsum : ∑ i : Fin q, w630965 P (D.v565840.step a) (u + (P : ℕ) * (i : ℕ)) (2 * (R : ℝ)) = 0 := by
      rcases le_or_gt a (-(D.w492462 : ℝ)) with h1 | h1
      · rw [w482282 D h1]
        exact Finset.sum_eq_zero fun i _ => w647888 P _ _
      · have h2 : (D.w492462 : ℝ) < a := by
          by_contra h3
          exact ha ⟨h1, not_lt.1 h3⟩
        rw [w993636 D h2]
        exact Finset.sum_eq_zero fun i _ => w008922 P _ _
    rw [hsum]
    positivity

theorem w491551 {k : ℕ} (D : v999155 A.M k) (u : ℤ) {q : ℕ} (hq : 1 ≤ q) (R : ℕ) :
    ∃ i : Fin q, ∫ a, w630965 P (D.v565840.step a) (u + (P : ℕ) * (i : ℕ)) (2 * (R : ℝ)) ≤
      (4 * q ^ 2 * D.w492462 + 2 * R * v166931 P D.v565840 (u : ZMod P) q) / q := by
  have w190203 : (0 : ℝ) < q := by exact_mod_cast hq
  have hint : ∀ i : Fin q, Integrable fun a => w630965 P (D.v565840.step a) (u + (P : ℕ) * (i : ℕ)) (2 * (R : ℝ)) :=
    fun i => w517528 P D.v565840 _ _
  have w128787 : Integrable ((Set.Ioc (-(D.w492462 : ℝ)) D.w492462).indicator (1 : ℝ → ℝ)) :=
    (continuous_one.integrableOn_Ioc).integrable_indicator measurableSet_Ioc
  have hind : Integrable fun a : ℝ => 2 * (q : ℝ) ^ 2 * (Set.Ioc (-(D.w492462 : ℝ)) D.w492462).indicator 1 a :=
    w128787.const_mul _
  have w472461 : Integrable fun a : ℝ => 2 * (R : ℝ) * v121985 P (D.v565840.step a) (u : ZMod P) q :=
    (w899436 P D.v565840 _ _).const_mul _
  have hsum : ∑ i : Fin q, ∫ a, w630965 P (D.v565840.step a) (u + (P : ℕ) * (i : ℕ)) (2 * (R : ℝ)) ≤
      4 * q ^ 2 * D.w492462 + 2 * R * v166931 P D.v565840 (u : ZMod P) q := by
    rw [← integral_finset_sum _ fun i _ => hint i]
    calc ∫ a, ∑ i : Fin q, w630965 P (D.v565840.step a) (u + (P : ℕ) * (i : ℕ)) (2 * (R : ℝ))
        ≤ ∫ a, (2 * (q : ℝ) ^ 2 * (Set.Ioc (-(D.w492462 : ℝ)) D.w492462).indicator 1 a +
            2 * R * v121985 P (D.v565840.step a) (u : ZMod P) q) :=
          integral_mono (integrable_finset_sum _ fun i _ => hint i) (hind.add w472461)
            fun a => w331659 P D u hq R a
      _ = 4 * q ^ 2 * D.w492462 + 2 * R * v166931 P D.v565840 (u : ZMod P) q := by
          rw [integral_add hind w472461, integral_const_mul, integral_const_mul, integral_indicator_one measurableSet_Ioc,
            Real.volume_real_Ioc_of_le (by have : (0 : ℝ) ≤ D.w492462 := Nat.cast_nonneg _; linarith), v166931]
          ring
  have w713276 : (Finset.univ : Finset (Fin q)).Nonempty := ⟨⟨0, hq⟩, Finset.mem_univ _⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le w713276 (f := fun i : Fin q =>
      ∫ a, w630965 P (D.v565840.step a) (u + (P : ℕ) * (i : ℕ)) (2 * (R : ℝ)))
    (g := fun _ => (4 * q ^ 2 * D.w492462 + 2 * R * v166931 P D.v565840 (u : ZMod P) q) / q) (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_div_cancel₀ _ w190203.ne']
      exact hsum)
  exact ⟨i, hi⟩

end w883580
