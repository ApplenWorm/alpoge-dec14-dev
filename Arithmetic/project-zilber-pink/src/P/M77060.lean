module
public import P.M91876
public import P.M48227
public import P.M89170
public import P.M93951
public import P.M92907
public import P.M07124
public import P.M24548
public import P.M80470

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
open MeasureTheory
namespace w883580.Field
open w357961 w903466 w904492

namespace v640539
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : w322504.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : v640539 𝔽 O M P 𝔓)

theorem w331659 {ι : O →+* w637941 P} {w452652 : w322504.{0} (w637941 P)} (Z : w507421 B ι w452652) {k : ℕ}
    (D : v999155 M k) (u : O) {q : ℕ} (hq : 1 ≤ q) (R : ℕ) (a : ℝ) :
    ∑ i : Fin q, B.w630965 (D.v565840.step a) (u + ((P : ℕ) : O) * ((i : ℕ) : O)) (2 * (R : ℝ)) ≤
      2 * q ^ 2 * (Set.Ioc (-(D.w492462 : ℝ)) D.w492462).indicator 1 a +
        2 * R * Z.v121985 (D.v565840.step a) ((ι u : w637941 P) : OnePoint (w637941 P)) q := by
  have : Infinite 𝔽 := Infinite.of_injective (Nat.cast : ℕ → 𝔽) Nat.cast_injective
  have hE : (2 * (R : ℝ)) = ((2 * R : ℕ) : ℝ) := by push_cast; ring
  by_cases ha : a ∈ Set.Ioc (-(D.w492462 : ℝ)) D.w492462
  · rw [Set.indicator_of_mem ha, hE]
    have h := B.w096780 Z (D.v565840.deg a) u hq (2 * R)
    push_cast at h ⊢
    have hr := w408682 B.w136977 (D.v565840.step a)
    have w423175 : (0 : ℝ) ≤ 2 * q ^ 2 := by positivity
    simp only [Pi.one_apply, mul_one]
    nlinarith
  · rw [Set.indicator_of_notMem ha, mul_zero, zero_add]
    have w472461 := Z.w866371 (D.v565840.deg a) ((ι u : w637941 P) : OnePoint (w637941 P)) q
    have hsum : ∑ i : Fin q, B.w630965 (D.v565840.step a) (u + ((P : ℕ) : O) * ((i : ℕ) : O)) (2 * (R : ℝ)) = 0 := by
      rcases le_or_gt a (-(D.w492462 : ℝ)) with h1 | h1
      · rw [w482282 D h1]
        exact Finset.sum_eq_zero fun i _ => B.w647888 _ _
      · have h2 : (D.w492462 : ℝ) < a := by
          by_contra h3
          exact ha ⟨h1, not_lt.1 h3⟩
        rw [w993636 D h2]
        exact Finset.sum_eq_zero fun i _ => B.w008922 _ _
    rw [hsum]
    positivity

theorem w491551 {ι : O →+* w637941 P} {w452652 : w322504.{0} (w637941 P)} (Z : w507421 B ι w452652) {k : ℕ}
    (D : v999155 M k) (u : O) {q : ℕ} (hq : 1 ≤ q) (R : ℕ) :
    ∃ i : Fin q, ∫ a, B.w630965 (D.v565840.step a) (u + ((P : ℕ) : O) * ((i : ℕ) : O)) (2 * (R : ℝ)) ≤
      (4 * q ^ 2 * D.w492462 + 2 * R * Z.v166931 D.v565840 ((ι u : w637941 P) : OnePoint (w637941 P)) q) / q := by
  have w190203 : (0 : ℝ) < q := by exact_mod_cast hq
  have hint : ∀ i : Fin q, Integrable fun a =>
      B.w630965 (D.v565840.step a) (u + ((P : ℕ) : O) * ((i : ℕ) : O)) (2 * (R : ℝ)) :=
    fun i => B.w517528 D.v565840 _ _
  have w128787 : Integrable ((Set.Ioc (-(D.w492462 : ℝ)) D.w492462).indicator (1 : ℝ → ℝ)) :=
    (continuous_one.integrableOn_Ioc).integrable_indicator measurableSet_Ioc
  have hind : Integrable fun a : ℝ => 2 * (q : ℝ) ^ 2 * (Set.Ioc (-(D.w492462 : ℝ)) D.w492462).indicator 1 a :=
    w128787.const_mul _
  have w472461 : Integrable fun a : ℝ =>
      2 * (R : ℝ) * Z.v121985 (D.v565840.step a) ((ι u : w637941 P) : OnePoint (w637941 P)) q :=
    (Z.w899436 D.v565840 _ _).const_mul _
  have hsum : ∑ i : Fin q, ∫ a, B.w630965 (D.v565840.step a) (u + ((P : ℕ) : O) * ((i : ℕ) : O)) (2 * (R : ℝ)) ≤
      4 * q ^ 2 * D.w492462 + 2 * R * Z.v166931 D.v565840 ((ι u : w637941 P) : OnePoint (w637941 P)) q := by
    rw [← integral_finsetSum _ fun i _ => hint i]
    calc ∫ a, ∑ i : Fin q, B.w630965 (D.v565840.step a) (u + ((P : ℕ) : O) * ((i : ℕ) : O)) (2 * (R : ℝ))
        ≤ ∫ a, (2 * (q : ℝ) ^ 2 * (Set.Ioc (-(D.w492462 : ℝ)) D.w492462).indicator 1 a +
            2 * R * Z.v121985 (D.v565840.step a) ((ι u : w637941 P) : OnePoint (w637941 P)) q) :=
          integral_mono (integrable_finsetSum _ fun i _ => hint i) (hind.add w472461)
            fun a => B.w331659 Z D u hq R a
      _ = 4 * q ^ 2 * D.w492462 + 2 * R * Z.v166931 D.v565840 ((ι u : w637941 P) : OnePoint (w637941 P)) q := by
          rw [integral_add hind w472461, integral_const_mul, integral_const_mul,
            integral_indicator_one measurableSet_Ioc,
            Real.volume_real_Ioc_of_le (by have : (0 : ℝ) ≤ D.w492462 := Nat.cast_nonneg _; linarith),
            w507421.v166931]
          ring
  have w713276 : (Finset.univ : Finset (Fin q)).Nonempty := ⟨⟨0, hq⟩, Finset.mem_univ _⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le w713276 (f := fun i : Fin q =>
      ∫ a, B.w630965 (D.v565840.step a) (u + ((P : ℕ) : O) * ((i : ℕ) : O)) (2 * (R : ℝ)))
    (g := fun _ => (4 * q ^ 2 * D.w492462 + 2 * R * Z.v166931 D.v565840 ((ι u : w637941 P) : OnePoint (w637941 P)) q) / q) (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_div_cancel₀ _ w190203.ne']
      exact hsum)
  exact ⟨i, hi⟩

end v640539
end w883580.Field
