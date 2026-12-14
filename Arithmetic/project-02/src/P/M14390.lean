import P.M91189

open scoped BigOperators
noncomputable section
namespace w439130.Flat.v033979
open MvPolynomial NumberField v896959 w439130.w906888 Module IsDedekindDomain

namespace w988227

variable {F : Type} [Field F] [NumberField F]

variable {x : F} {θ : ℝ} {a b : 𝓞 F} {r : ℕ} {f : v943885 r} {S : Finset (HeightOneSpectrum (𝓞 F))}
  {m y : HeightOneSpectrum (𝓞 F) → ℕ}

theorem w028940 (hB : v696127 x θ a b) {g : HeightOneSpectrum (𝓞 F) → ℕ}
    (hg : ∀ v ∈ S, g v ≤ 2 * v121985 v (a * b * (a + b))) :
    ∑ v ∈ S, (g v : ℝ) * v296260 v ≤ 2 * (finrank ℚ F * (3 * θ)) := by
  obtain ⟨-, h0⟩ := hB.eq
  have w749115 : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ v296260 v := fun v => Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot))
  have habc := w815677 h0
  have w239942 := (w439130.w906888.w042895.w732037 F (a * b) (a + b)).1
  have w667311 := (w439130.w906888.w042895.w732037 F a b).1
  obtain ⟨la, lb, lc, -⟩ := hB.le
  calc ∑ v ∈ S, (g v : ℝ) * v296260 v ≤ ∑ v ∈ S, 2 * ((v121985 v (a * b * (a + b)) : ℝ) * v296260 v) := by
        refine Finset.sum_le_sum fun v w573381 => ?_
        have h7 : (g v : ℝ) ≤ 2 * (v121985 v (a * b * (a + b)) : ℝ) := by exact_mod_cast hg v w573381
        nlinarith [w749115 v]
    _ = 2 * ∑ v ∈ S, (v121985 v (a * b * (a + b)) : ℝ) * v296260 v := by rw [Finset.mul_sum]
    _ ≤ 2 * (finrank ℚ F * (3 * θ)) := by
        have := w531268 h0 S
        nlinarith

theorem w274099 (hP : w041269) (hB : v696127 x θ a b)
    (hS : ∀ v ∈ S, a * b * (a + b) ∈ v.asIdeal ∧ v121985 v (![a, b, a + b] f.v761929) = v121985 v (![b, a, a] f.v761929) + m v ∧
      w077896 f (m v) (w563511 v) (y v)) :
    ∃ π : 𝓞 F, π ≠ 0 ∧ w168457 π ≤ 7 * θ ∧ (∀ v ∈ S, v121985 v π = y v) ∧
      ∀ v ∉ S, ∀ j, v.asIdeal ^ j ∣ w569765 F → π ∈ v.asIdeal ^ j := by
  have hθ := v734543 hB
  obtain ⟨-, h0⟩ := hB.eq
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have w680299 := (w439130.w906888.w042895.v999155.w570291 F).1
  choose ϖ w845218 hϖ using fun v : HeightOneSpectrum (𝓞 F) => w174183 v
  have hD0 : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  have hI : w569765 F ≠ ⊥ := mul_ne_zero hD0 fun h => hD0 (le_bot_iff.1 (by
    rw [← Ideal.zero_eq_bot, ← h]
    exact Ideal.le_radical))
  have w749115 : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ v296260 v := fun v => Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot))
  have w280082 : 0 ≤ Real.log (Ideal.absNorm (w569765 F)) := Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hI))
  obtain ⟨W, hW⟩ : ∃ W, ∑ v ∈ S, ((y v + 1 : ℕ) : ℝ) * v296260 v + Real.log (Ideal.absNorm (w569765 F)) = W :=
    ⟨_, rfl⟩
  have w547309 : 0 ≤ W := by
    rw [← hW]
    exact add_nonneg (Finset.sum_nonneg fun v _ => mul_nonneg (by positivity) (w749115 v)) w280082
  have hν : (finrank ℚ F : ℝ) * (W / finrank ℚ F) = W := by field_simp
  obtain ⟨z, w333658, w055033, w227709, w110577⟩ := hP F S (fun v => ϖ v ^ y v) (fun v => y v + 1) (w569765 F) 1
    (W / finrank ℚ F) hI (by rw [hν, ← hW]; simp [map_one])
  refine ⟨z, w333658, ?_, fun v w573381 => ?_, w227709⟩
  ·
    have hcR := (w439130.w906888.w042895.v999155.w570291 F).2.1
    have w221587 : 0 ≤ W / finrank ℚ F := div_nonneg w547309 hd.le
    have w552476 : ∀ w : InfinitePlace F, w (z : F) ≤ 3 * w640820 F * Real.exp (W / finrank ℚ F) := fun w => by
      simpa [map_one] using w110577 w
    have h1 := w987430 (by nlinarith [Real.one_le_exp w221587]) w552476
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_exp] at h1
    have hsum : ∑ v ∈ S, ((y v + 1 : ℕ) : ℝ) * v296260 v ≤ 2 * (finrank ℚ F * (3 * θ)) := by
      have habc := w815677 h0
      have w239942 := (w439130.w906888.w042895.w732037 F (a * b) (a + b)).1
      have w667311 := (w439130.w906888.w042895.w732037 F a b).1
      obtain ⟨la, lb, lc, -⟩ := hB.le
      calc ∑ v ∈ S, ((y v + 1 : ℕ) : ℝ) * v296260 v ≤ ∑ v ∈ S, 2 * ((v121985 v (a * b * (a + b)) : ℝ) * v296260 v) := by
            refine Finset.sum_le_sum fun v w573381 => ?_
            obtain ⟨hmem, hm, -, -, w895458, -⟩ := hS v w573381
            obtain ⟨-, -, -, -, w596599⟩ := w634556 hB f.v761929
            have h3 := w349762 hB v
            have h4 : 1 ≤ v121985 v (a * b * (a + b)) := (w029867 v h0 1).1 (by rwa [pow_one])
            have h5 := w596599 v
            have w911673 : y v + 1 ≤ 2 * v121985 v (a * b * (a + b)) := by
              rcases le_max_iff.1 w895458 with h | h <;> omega
            have h7 : ((y v + 1 : ℕ) : ℝ) ≤ 2 * (v121985 v (a * b * (a + b)) : ℝ) := by exact_mod_cast w911673
            nlinarith [w749115 v]
        _ = 2 * ∑ v ∈ S, (v121985 v (a * b * (a + b)) : ℝ) * v296260 v := by rw [Finset.mul_sum]
        _ ≤ 2 * (finrank ℚ F * (3 * θ)) := by
            have := w531268 h0 S
            nlinarith
    have w463900 := w562681 (F := F)
    have w571209 : W / finrank ℚ F ≤ 6 * θ + 2 * w836812 F := by
      rw [div_le_iff₀ hd, ← hW]
      nlinarith
    have w045049 : Real.log (w640820 F) = Real.log 2 + 2 * Real.log (finrank ℚ F) + w836812 F := by
      unfold w640820
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_exp,
        Real.log_pow]
      push_cast
      ring
    have w714531 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
    have w911673 : Real.log 3 + Real.log 2 ≤ 5 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have w596599 := hB.le.2.2.2
    unfold w399445 at w596599
    push_cast at w596599
    nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]
  ·
    have hc : ϖ v ^ y v ≠ 0 := pow_ne_zero _ (w845218 v)
    have ho : v121985 v (ϖ v ^ y v) = y v := by rw [v182947 v (w845218 v), hϖ v, mul_one]
    have := w982640 v hc (by rw [ho]; exact w055033 v w573381)
    rw [this.2, ho]

theorem w083346 (hP : w041269) (hB : v696127 x θ a b)
    (hS : ∀ v ∈ S, a * b * (a + b) ∈ v.asIdeal ∧ v121985 v (![a, b, a + b] f.v761929) = v121985 v (![b, a, a] f.v761929) + m v ∧
      w077896 f (m v) (w563511 v) (y v)) (hs : f.shift = true) :
    ∃ A : 𝓞 F, ![a, b, a + b] f.v761929 - A * ![b, a, a] f.v761929 ≠ 0 ∧
      w168457 (![a, b, a + b] f.v761929 - A * ![b, a, a] f.v761929) ≤ 8 * θ ∧ w168457 A ≤ 7 * θ ∧
      (∀ v ∉ S, ∀ j, v.asIdeal ^ j ∣ w569765 F → A ∈ v.asIdeal ^ j) ∧
      ∀ v ∈ S, (∃ (z : 𝓞 F) (N : ℕ), (N : 𝓞 F) ∈ v.asIdeal ^ w563511 v ∧ 0 < N ∧
          A - z ^ N ∈ v.asIdeal ^ (w563511 v + 1)) ∧
        v121985 v (![b, a, a] f.v761929) + 1 ≤ v121985 v (![a, b, a + b] f.v761929 - A * ![b, a, a] f.v761929) ∧
        v121985 v (![a, b, a + b] f.v761929 - A * ![b, a, a] f.v761929) ≤ v121985 v (![b, a, a] f.v761929) + w563511 v + 1 := by
  have hθ := v734543 hB
  obtain ⟨-, h0⟩ := hB.eq
  obtain ⟨w308160, w341381, w458740, w458174, -⟩ := w634556 hB f.v761929
  rcases S.eq_empty_or_nonempty with hS0 | ⟨v0, w961853⟩
  · subst hS0
    refine ⟨0, by rwa [zero_mul, sub_zero], by rw [zero_mul, sub_zero]; linarith, by rw [w214858]; linarith,
      fun v _ j _ => Submodule.zero_mem _, fun v w573381 => by simp at w573381⟩
  have hloc : ∀ v ∈ S, v121985 v (![a, b, a + b] f.v761929) = v121985 v (![b, a, a] f.v761929) := fun v w573381 => by
    obtain ⟨-, hm, -, -, -, w800729⟩ := hS v w573381
    simp only [hs, if_true] at w800729
    rw [hm, w800729.1, add_zero]
  have hex : ∀ v ∈ S, ∃ c : 𝓞 F, (∃ (z : 𝓞 F) (N : ℕ), (N : 𝓞 F) ∈ v.asIdeal ^ w563511 v ∧ 0 < N ∧
      c - z ^ N ∈ v.asIdeal ^ (w563511 v + 1)) ∧ ![a, b, a + b] f.v761929 - c * ![b, a, a] f.v761929 ≠ 0 ∧
      v121985 v (![b, a, a] f.v761929) + 1 ≤ v121985 v (![a, b, a + b] f.v761929 - c * ![b, a, a] f.v761929) ∧
      v121985 v (![a, b, a + b] f.v761929 - c * ![b, a, a] f.v761929) ≤ v121985 v (![b, a, a] f.v761929) + w563511 v + 1 :=
    fun v w573381 => w246752 v (w563511 v) w308160 w341381 (hloc v w573381)
  choose! c w143730 w076920 hc1 w009678 using hex
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have w680299 := (w439130.w906888.w042895.v999155.w570291 F).1
  have hD0 : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  have hI : w569765 F ≠ ⊥ := mul_ne_zero hD0 fun h => hD0 (le_bot_iff.1 (by
    rw [← Ideal.zero_eq_bot, ← h]
    exact Ideal.le_radical))
  have w749115 : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ v296260 v := fun v => Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot))
  have w280082 : 0 ≤ Real.log (Ideal.absNorm (w569765 F)) := Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hI))
  obtain ⟨W, hW⟩ : ∃ W, ∑ v ∈ S, ((w563511 v + 2 : ℕ) : ℝ) * v296260 v +
      Real.log (Ideal.absNorm (w569765 F)) = W := ⟨_, rfl⟩
  have w547309 : 0 ≤ W := by
    rw [← hW]
    exact add_nonneg (Finset.sum_nonneg fun v _ => mul_nonneg (by positivity) (w749115 v)) w280082
  have hν : (finrank ℚ F : ℝ) * (W / finrank ℚ F) = W := by field_simp
  obtain ⟨A, -, w001722, w335067, w310177⟩ := hP F S c (fun v => w563511 v + 2) (w569765 F) 1
    (W / finrank ℚ F) hI (by rw [hν, ← hW]; simp [map_one])
  have w472461 : ∀ v ∈ S, ![a, b, a + b] f.v761929 - A * ![b, a, a] f.v761929 ≠ 0 ∧
      v121985 v (![a, b, a + b] f.v761929 - A * ![b, a, a] f.v761929) =
        v121985 v (![a, b, a + b] f.v761929 - c v * ![b, a, a] f.v761929) := fun v w573381 => by
    refine w982640 v (w076920 v w573381) ?_
    have h1 : -((A - c v) * ![b, a, a] f.v761929) ∈ v.asIdeal ^ (w563511 v + 2 + v121985 v (![b, a, a] f.v761929)) := by
      rw [Ideal.neg_mem_iff, pow_add]
      exact Ideal.mul_mem_mul (w001722 v w573381) ((w029867 v w341381 _).2 le_rfl)
    rw [show ![a, b, a + b] f.v761929 - A * ![b, a, a] f.v761929 - (![a, b, a + b] f.v761929 - c v * ![b, a, a] f.v761929) =
      -((A - c v) * ![b, a, a] f.v761929) by ring]
    exact Ideal.pow_le_pow_right (by have := w009678 v w573381; omega) h1
  have hcR := (w439130.w906888.w042895.v999155.w570291 F).2.1
  have w221587 : 0 ≤ W / finrank ℚ F := div_nonneg w547309 hd.le
  have w552476 : ∀ w : InfinitePlace F, w (A : F) ≤ 3 * w640820 F * Real.exp (W / finrank ℚ F) := fun w => by
    simpa [map_one] using w310177 w
  have h1 := w987430 (by nlinarith [Real.one_le_exp w221587]) w552476
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
    Real.log_exp] at h1
  have hsum := w028940 (S := S) hB (g := fun v => w563511 v + 2) fun v w573381 => by
    have h3 := w349762 hB v
    have h4 : 1 ≤ v121985 v (a * b * (a + b)) := (w029867 v h0 1).1 (by rw [pow_one]; exact (hS v w573381).1)
    omega
  beta_reduce at hsum
  have w463900 := w562681 (F := F)
  have w571209 : W / finrank ℚ F ≤ 6 * θ + 2 * w836812 F := by
    rw [div_le_iff₀ hd, ← hW]
    nlinarith
  have w045049 : Real.log (w640820 F) = Real.log 2 + 2 * Real.log (finrank ℚ F) + w836812 F := by
    unfold w640820
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_exp,
      Real.log_pow]
    push_cast
    ring
  have w714531 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
  have w911673 : Real.log 3 + Real.log 2 ≤ 5 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have w596599 := hB.le.2.2.2
  unfold w399445 at w596599
  push_cast at w596599
  have w988088 : w168457 A ≤ 6 * θ + (Real.log 3 + Real.log 2 + 2 * Real.log (finrank ℚ F) + 3 * w836812 F) := by
    linarith
  have w740289 : Real.log 2 + (Real.log 3 + Real.log 2 + 2 * Real.log (finrank ℚ F) + 3 * w836812 F) ≤ θ := by
    nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]
  have w667311 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have w491648 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  refine ⟨A, (w472461 v0 w961853).1, ?_, by linarith, w335067, fun v w573381 => ⟨?_, ?_, ?_⟩⟩
  · have h7 := w255018 (![a, b, a + b] f.v761929) (A * ![b, a, a] f.v761929)
    have w376869 := (w439130.w906888.w042895.w732037 F A (![b, a, a] f.v761929)).1
    have w004267 := max_le_iff.2 (⟨by linarith, by linarith⟩ : w168457 (![a, b, a + b] f.v761929) ≤ 7 * θ +
      (Real.log 3 + Real.log 2 + 2 * Real.log (finrank ℚ F) + 3 * w836812 F) ∧
      w168457 (A * ![b, a, a] f.v761929) ≤ 7 * θ +
      (Real.log 3 + Real.log 2 + 2 * Real.log (finrank ℚ F) + 3 * w836812 F))
    linarith
  · obtain ⟨z, N, hN, w595136, hz⟩ := w143730 v w573381
    refine ⟨z, N, hN, w595136, ?_⟩
    rw [show A - z ^ N = (A - c v) + (c v - z ^ N) by ring]
    exact Ideal.add_mem _ (Ideal.pow_le_pow_right (Nat.le_succ _) (w001722 v w573381)) hz
  · rw [(w472461 v w573381).2]
    exact hc1 v w573381
  · rw [(w472461 v w573381).2]
    exact w009678 v w573381


theorem w525763 (hP : w041269) (hB : v696127 x θ a b) (hS1 : ∀ v ∈ S, a * b * (a + b) ∈ v.asIdeal)
    {π L : 𝓞 F} (hπ : π ≠ 0) (w262360 : L ≠ 0)
    (w597129 : w168457 π ≤ 7 * θ) (w041028 : w168457 L ≤ 8 * θ)
    (w472461 : ∀ v ∈ S, v121985 v (![b, a, a] f.v761929) + f.k * v121985 v π ≤ v121985 v L) :
    ∃ n E : 𝓞 F, n ≠ 0 ∧ E ≠ 0 ∧ n * L = π ^ f.k * (E * ![b, a, a] f.v761929) ∧
      w168457 n ≤ ((21 * f.k + 20 : ℕ) : ℝ) * θ ∧ w168457 E ≤ ((14 * f.k + 20 : ℕ) : ℝ) * θ ∧
      (∀ v ∈ S, v121985 v n = w563511 v + 1) ∧
      ∀ v ∉ S, ∀ j, v.asIdeal ^ j ∣ w569765 F → n ∈ v.asIdeal ^ j ∧ E ∈ v.asIdeal ^ j := by
  have hθ := v734543 hB
  obtain ⟨-, h0⟩ := hB.eq
  obtain ⟨-, w341381, -, w458174, -⟩ := w634556 hB f.v761929
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have w680299 := (w439130.w906888.w042895.v999155.w570291 F).1
  obtain ⟨Q, w880091⟩ : ∃ Q, π ^ f.k * ![b, a, a] f.v761929 = Q := ⟨_, rfl⟩
  have w307765 : Q ≠ 0 := w880091 ▸ mul_ne_zero (pow_ne_zero _ hπ) w341381
  have w497336 : w168457 Q ≤ (7 * f.k + 1) * θ := by
    have h1 := (w439130.w906888.w042895.w732037 F (π ^ f.k) (![b, a, a] f.v761929)).1
    have h2 := w200685 π f.k
    have h3 : (f.k : ℝ) * w168457 π ≤ f.k * (7 * θ) := mul_le_mul_of_nonneg_left w597129 (by positivity)
    rw [← w880091]
    nlinarith
  choose ϖ w845218 hϖ using fun v : HeightOneSpectrum (𝓞 F) => w174183 v
  have hD0 : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  have w114902 : w569765 F ≠ ⊥ := mul_ne_zero hD0 fun h => hD0 (le_bot_iff.1 (by
    rw [← Ideal.zero_eq_bot, ← h]
    exact Ideal.le_radical))
  have hQs : Ideal.span {Q} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hI : Ideal.span {Q} * w569765 F ≠ ⊥ := mul_ne_zero hQs w114902
  have w749115 : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ v296260 v := fun v => Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot))
  obtain ⟨W, hW⟩ : ∃ W, ∑ v ∈ S, ((w563511 v + 2 : ℕ) : ℝ) * v296260 v +
      Real.log (Ideal.absNorm (Ideal.span {Q} * w569765 F)) +
      ∑ w : InfinitePlace F, w.mult * Real.posLog (w ((L : F) / Q)) = W := ⟨_, rfl⟩
  have hν : (finrank ℚ F : ℝ) * (W / finrank ℚ F) = W := by field_simp
  obtain ⟨n, w143865, hnS, w748001, w467673⟩ := hP F S (fun v => ϖ v ^ (w563511 v + 1)) (fun v => w563511 v + 2)
    (Ideal.span {Q} * w569765 F) ((L : F) / Q) (W / finrank ℚ F) hI (by rw [hν, ← hW])
  have hon : ∀ v ∈ S, v121985 v n = w563511 v + 1 := fun v w573381 => by
    have hc : ϖ v ^ (w563511 v + 1) ≠ 0 := pow_ne_zero _ (w845218 v)
    have ho : v121985 v (ϖ v ^ (w563511 v + 1)) = w563511 v + 1 := by rw [v182947 v (w845218 v), hϖ v, mul_one]
    have := w982640 v hc (by rw [ho]; exact hnS v w573381)
    rw [this.2, ho]
  have w736725 : ∀ v, v121985 v Q = f.k * v121985 v π + v121985 v (![b, a, a] f.v761929) := fun v => by
    rw [← w880091, v232594 v (pow_ne_zero _ hπ) w341381, v182947 v hπ]
  have w293824 : ∀ v ∉ S, ∀ j, v.asIdeal ^ j ∣ w569765 F → n ∈ v.asIdeal ^ (v121985 v Q + j) := fun v w573381 j hj =>
    w748001 v w573381 _ (by rw [pow_add]; exact mul_dvd_mul (pow_multiplicity_dvd _ _) hj)
  have w157548 : Q ∣ n * L := w412685 w307765 (mul_ne_zero w143865 w262360) fun v => by
    rw [v232594 v w143865 w262360]
    by_cases w573381 : v ∈ S
    · rw [w736725 v, hon v w573381]
      have := w472461 v w573381
      omega
    · have := (w029867 v w143865 _).1 (w293824 v w573381 0 (by simp))
      omega
  obtain ⟨E, hE⟩ := w157548
  have w076856 : E ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hE
    exact mul_ne_zero w143865 w262360 hE
  have hEF : ((E : 𝓞 F) : F) = (n : F) * ((L : F) / Q) := by
    have hQF : ((Q : 𝓞 F) : F) ≠ 0 := by exact_mod_cast w307765
    have := congrArg (fun t : 𝓞 F => (t : F)) hE
    simp only [map_mul] at this
    rw [mul_div_assoc', eq_div_iff hQF]
    linear_combination -this
  have hcR := (w439130.w906888.w042895.v999155.w570291 F).2.1
  have w547309 : 0 ≤ W := by
    rw [← hW]
    refine add_nonneg (add_nonneg (Finset.sum_nonneg fun v _ => mul_nonneg (by positivity) (w749115 v))
      (Real.log_nonneg ?_)) (Finset.sum_nonneg fun w _ => mul_nonneg (by positivity) (Real.posLog_nonneg))
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hI)
  have w571209 : W / finrank ℚ F ≤ (7 * f.k + 15) * θ + 2 * w836812 F := by
    have h1 := w028940 (S := S) hB (g := fun v => w563511 v + 2) fun v w573381 => by
      have h3 := w349762 hB v
      have h4 : 1 ≤ v121985 v (a * b * (a + b)) := (w029867 v h0 1).1 (by rw [pow_one]; exact hS1 v w573381)
      omega
    beta_reduce at h1
    have h2 := w667045 (L := L) w307765
    have h3 := w562681 (F := F)
    have w068227 : 0 < Ideal.absNorm (Ideal.span {Q}) := Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff])
    have w188591 : 0 < Ideal.absNorm (w569765 F) := Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff])
    have h5 : (finrank ℚ F : ℝ) * (w168457 L + w168457 Q) ≤ finrank ℚ F * ((7 * f.k + 9) * θ) :=
      mul_le_mul_of_nonneg_left (by linarith) hd.le
    rw [div_le_iff₀ hd, ← hW, map_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    nlinarith
  have w221587 : 0 ≤ W / finrank ℚ F := div_nonneg w547309 hd.le
  have w240261 : ∀ w : InfinitePlace F, w (n : F) ≤ 3 * w640820 F * Real.exp (W / finrank ℚ F) ∧
      w (E : F) ≤ 3 * w640820 F * Real.exp (W / finrank ℚ F) := fun w => by
    have h := w467673 w
    have hw0 : 0 ≤ w (n : F) := apply_nonneg w _
    have hm1 := le_max_left 1 (w ((L : F) / Q))
    have w304552 := le_max_right 1 (w ((L : F) / Q))
    constructor
    · nlinarith
    · rw [hEF, map_mul]
      nlinarith
  have hcR := (w439130.w906888.w042895.v999155.w570291 F).2.1
  have w045049 : Real.log (w640820 F) = Real.log 2 + 2 * Real.log (finrank ℚ F) + w836812 F := by
    unfold w640820
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_exp,
      Real.log_pow]
    push_cast
    ring
  have w714531 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
  have w911673 : Real.log 3 + Real.log 2 ≤ 5 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have w596599 := hB.le.2.2.2
  unfold w399445 at w596599
  push_cast at w596599
  have w634171 : 0 ≤ (f.k : ℝ) * θ := by positivity
  have hB1 : 1 ≤ 3 * w640820 F * Real.exp (W / finrank ℚ F) := by nlinarith [Real.one_le_exp w221587]
  have w317100 : Real.log (3 * w640820 F * Real.exp (W / finrank ℚ F)) =
      Real.log 3 + Real.log (w640820 F) + W / finrank ℚ F := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_exp]
  have hsn := w987430 hB1 fun w => (w240261 w).1
  have w036893 := w987430 hB1 fun w => (w240261 w).2
  rw [w317100] at hsn w036893
  refine ⟨n, E, w143865, w076856, by rw [hE, ← w880091]; ring, ?_, ?_, hon, fun v w573381 j hj => ⟨?_, ?_⟩⟩
  · push_cast
    nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]
  · push_cast
    nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]
  · exact Ideal.pow_le_pow_right (Nat.le_add_left _ _) (w293824 v w573381 j hj)
  · have h1 := (w029867 v w143865 _).1 (w293824 v w573381 j hj)
    have h2 := congrArg (v121985 v) hE
    rw [v232594 v w143865 w262360, v232594 v w307765 w076856] at h2
    exact (w029867 v w076856 _).2 (by omega)


theorem w612520 (hR : w343613) (hT : w699321) (hL : w332718) (hP : w041269) {x : F} {θ : ℝ}
    {a b : 𝓞 F} {r : ℕ} {f : v943885 r} {S : Finset (HeightOneSpectrum (𝓞 F))} {m y : HeightOneSpectrum (𝓞 F) → ℕ}
    (hB : v696127 x θ a b) (hf : f.isLeft)
    (hS : ∀ v ∈ S, a * b * (a + b) ∈ v.asIdeal ∧ v121985 v (![a, b, a + b] f.v761929) = v121985 v (![b, a, a] f.v761929) + m v ∧
      w077896 f (m v) (w563511 v) (y v)) :
    ∃ π A n E L : 𝓞 F, π ≠ 0 ∧ n ≠ 0 ∧ E ≠ 0 ∧ L ≠ 0 ∧
      L = (if f.shift then ![a, b, a + b] f.v761929 - A * ![b, a, a] f.v761929 else ![a, b, a + b] f.v761929) ∧
      (f.shift = false → A = 0) ∧ n * L = π ^ f.k * (E * ![b, a, a] f.v761929) ∧
      w168457 π ≤ 7 * θ ∧ w168457 E ≤ ((14 * f.k + 20 : ℕ) : ℝ) * θ ∧ w168457 n ≤ ((21 * f.k + 20 : ℕ) : ℝ) * θ ∧ w168457 A ≤ 7 * θ ∧
      w168457 L ≤ ((if f.shift then 8 else 1 : ℕ) : ℝ) * θ ∧
      w780992 2 (π ^ f.e) ∧ w780992 2 E ∧ w780992 2 n ∧ w780992 2 A ∧
      ∀ v ∈ S, v121985 v π = y v ∧ v121985 v n = w563511 v + 1 ∧
        (f.shift = true → v121985 v (![b, a, a] f.v761929) + 1 ≤ v121985 v L ∧
          v121985 v L ≤ v121985 v (![b, a, a] f.v761929) + w563511 v + 1) := by
  have hθ := v734543 hB
  obtain ⟨w308160, w341381, w458740, w458174, -⟩ := w634556 hB f.v761929
  obtain ⟨π, hπ, w597129, w282206, w432081⟩ := w274099 hP hB hS
  obtain ⟨A, w671926, w452776, w041028, w975141, w427552, w980278⟩ : ∃ A : 𝓞 F, (f.shift = false → A = 0) ∧
      (if f.shift then ![a, b, a + b] f.v761929 - A * ![b, a, a] f.v761929 else ![a, b, a + b] f.v761929) ≠ 0 ∧
      w168457 (if f.shift then ![a, b, a + b] f.v761929 - A * ![b, a, a] f.v761929 else ![a, b, a + b] f.v761929) ≤
        ((if f.shift then 8 else 1 : ℕ) : ℝ) * θ ∧ w168457 A ≤ 7 * θ ∧ w780992 2 A ∧
      ∀ v ∈ S, f.shift = true → v121985 v (![b, a, a] f.v761929) + 1 ≤
          v121985 v (if f.shift then ![a, b, a + b] f.v761929 - A * ![b, a, a] f.v761929 else ![a, b, a + b] f.v761929) ∧
        v121985 v (if f.shift then ![a, b, a + b] f.v761929 - A * ![b, a, a] f.v761929 else ![a, b, a + b] f.v761929) ≤
          v121985 v (![b, a, a] f.v761929) + w563511 v + 1 := by
    cases hs : f.shift
    · refine ⟨0, fun _ => rfl, by simpa using w308160, by simpa using w458740, by rw [w214858]; linarith,
        by simpa using (hR (𝓞 F) 2).1 0, fun _ _ h => absurd h (by simp)⟩
    · obtain ⟨A, h1, h2, h3, h4, h5⟩ := w083346 hP hB hS hs
      refine ⟨A, fun h => absurd h (by simp), by simpa using h1, by simpa using h2, h3, ?_,
        fun v w573381 _ => by simpa using (h5 v w573381).2⟩
      refine w400930 hT hL A fun v e hd _ => ?_
      by_cases w573381 : v ∈ S
      · obtain ⟨z, N, hN, w595136, hz⟩ := (h5 v w573381).1
        have he := w745587 v e hd
        exact ⟨z, N, Ideal.pow_le_pow_right (by omega) hN, w595136, Ideal.pow_le_pow_right he hz⟩
      · obtain ⟨N, hN, w595136⟩ := w640839 v (e - 1)
        exact ⟨0, N, hN, w595136, by rw [zero_pow w595136.ne', sub_zero]; exact h4 v w573381 e hd⟩
  have w719646 : ∀ v ∈ S, v121985 v (![b, a, a] f.v761929) + f.k * v121985 v π ≤
      v121985 v (if f.shift then ![a, b, a + b] f.v761929 - A * ![b, a, a] f.v761929 else ![a, b, a + b] f.v761929) := by
    intro v w573381
    obtain ⟨-, hm, -, -, -, w800729⟩ := hS v w573381
    rw [w282206 v w573381]
    cases hs : f.shift
    · simp only [hs, Bool.false_eq_true, if_false] at w800729 ⊢
      rw [hm]
      generalize f.k * y v = Q at w800729 ⊢
      omega
    · simp only [hs, if_true] at w800729
      obtain ⟨-, -, hk, hy⟩ := w800729
      rw [hk, hy]
      have := (w980278 v w573381 hs).1
      simp only [hs, if_true] at this ⊢
      omega
  have w376869 : ((if f.shift then 8 else 1 : ℕ) : ℝ) ≤ 8 := by split_ifs <;> norm_num
  obtain ⟨n, E, hn, hE, hrel, w669737, w392112, on, w790378⟩ :=
    w525763 hP hB (fun v w573381 => (hS v w573381).1) hπ w452776 w597129 (le_trans w041028 (mul_le_mul_of_nonneg_right w376869 hθ)) w719646
  have he1 := w865919 f
  refine ⟨π, A, n, E, _, hπ, hn, hE, w452776, rfl, w671926, hrel, w597129, w392112, w669737, w975141, w041028, ?_, ?_, ?_, w427552,
    fun v w573381 => ⟨w282206 v w573381, on v w573381, w980278 v w573381⟩⟩
  · refine w870955 hT hL _ fun v e hd _ => ?_
    by_cases w573381 : v ∈ S
    · have he := w745587 v e hd
      obtain ⟨-, -, -, w681325, -⟩ := hS v w573381
      refine (w029867 v (pow_ne_zero _ hπ) e).2 ?_
      rw [v182947 v hπ, w282206 v w573381]
      omega
    · exact Ideal.pow_mem_of_mem _ (w432081 v w573381 e hd) _ he1
  · refine w870955 hT hL _ fun v e hd _ => ?_
    by_cases w573381 : v ∈ S
    · have he := w745587 v e hd
      have h1 := w719646 v w573381
      have h2 := congrArg (v121985 v) hrel
      rw [v232594 v hn w452776, v232594 v (pow_ne_zero _ hπ) (mul_ne_zero hE w341381), v182947 v hπ,
        v232594 v hE w341381, on v w573381] at h2
      refine (w029867 v hE e).2 ?_
      generalize f.k * v121985 v π = Q at h1 h2
      omega
    · exact (w790378 v w573381 e hd).2
  · refine w870955 hT hL _ fun v e hd _ => ?_
    by_cases w573381 : v ∈ S
    · have he := w745587 v e hd
      refine (w029867 v hn e).2 ?_
      rw [on v w573381]
      exact he
    · exact (w790378 v w573381 e hd).1

end w988227

end w439130.Flat.v033979
