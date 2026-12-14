module
public import P.M05358

@[expose] public section

noncomputable section
namespace w439130.w979832.w952568

theorem w650008 (hR : w940712) (hE : w602211) (hH : w380343) :
    w403621 := by
  intro M K₀ K₁ U hM hK₀ hK₁ hU n m hm X hX I T w795580 hdim hT
  obtain ⟨P, w246785, hP⟩ := hM n m hm X hX I T w795580 hdim hT
  have w722820 : 1 ≤ X ^ (1 / (n + 1) : ℝ) := Real.one_le_rpow hX (by positivity)
  have w597482 : 0 ≤ X ^ (1 / (n + 1) : ℝ) := zero_le_one.trans w722820
  have ha : (0 : ℝ) ≤ M n := by positivity
  have hb : (0 : ℝ) ≤ M n * (M n * K₀ (2 * (n + 1) * M n)) := by positivity
  have he : (0 : ℝ) ≤ M n * K₁ ((n + 1) * M n) := by positivity
  have hu : (0 : ℝ) ≤ M n * U (M n) := by positivity
  have w347990 : ∀ j, ((P j).card : ℝ) ≤ ((M n : ℝ) + M n * (M n * K₀ (2 * (n + 1) * M n)) +
      M n * K₁ ((n + 1) * M n) + M n * U (M n)) * X ^ (1 / (n + 1) : ℝ) := by
    intro j
    have h1 := mul_le_mul_of_nonneg_left w722820 ha
    have h2 := mul_le_mul_of_nonneg_left w722820 hu
    have h3 := mul_nonneg hb w597482
    have h4 := mul_nonneg he w597482
    have h5 := mul_nonneg hu w597482
    have w911673 := mul_nonneg ha w597482
    rcases hP j with h | h | h | h
    · have hc : ((P j).card : ℝ) ≤ M n := by exact_mod_cast h
      nlinarith
    · have hc := hR K₀ m (M n) n X (P j) hK₀ hX h
      nlinarith
    · have hc := hE K₁ m (M n) n X (P j) hK₁ hX h
      nlinarith
    · have hc : ((P j).card : ℝ) ≤ M n * U (M n) := by exact_mod_cast hH U m (M n) (P j) hU h
      nlinarith
  have hcard : (T.card : ℝ) ≤ ∑ j, ((P j).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card w246785).trans Finset.card_biUnion_le
  calc (T.card : ℝ) ≤ ∑ j, ((P j).card : ℝ) := hcard
    _ ≤ ∑ _j : Fin (M n), ((M n : ℝ) + M n * (M n * K₀ (2 * (n + 1) * M n)) +
        M n * K₁ ((n + 1) * M n) + M n * U (M n)) * X ^ (1 / (n + 1) : ℝ) :=
      Finset.sum_le_sum fun j _ => w347990 j
    _ = (w768112 M K₀ K₁ U n : ℝ) * X ^ (1 / (n + 1) : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, w768112]
      push_cast
      ring

end w439130.w979832.w952568
