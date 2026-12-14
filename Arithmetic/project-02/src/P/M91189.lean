import P.M34108
import P.M89165
import P.M52525

open scoped BigOperators
noncomputable section
namespace w439130.Flat.v033979
open MvPolynomial NumberField v896959 w439130.w906888 Module IsDedekindDomain

namespace w988227

variable {F : Type} [Field F] [NumberField F]

theorem w894321 (v : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F} (hx : x ≠ 0) :
    FiniteMultiplicity v.asIdeal (Ideal.span {x}) :=
  FiniteMultiplicity.of_not_isUnit (by rw [Ideal.isUnit_iff]; exact v.isPrime.ne_top)
    (by rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot])

theorem v232594 (v : HeightOneSpectrum (𝓞 F)) {x y : 𝓞 F} (hx : x ≠ 0) (hy : y ≠ 0) :
    v121985 v (x * y) = v121985 v x + v121985 v y := by
  unfold v121985
  rw [← Ideal.span_singleton_mul_span_singleton]
  exact multiplicity_mul (Ideal.prime_of_isPrime v.ne_bot v.isPrime)
    (by rw [Ideal.span_singleton_mul_span_singleton]; exact w894321 v (mul_ne_zero hx hy))

theorem v182947 (v : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F} (hx : x ≠ 0) (j : ℕ) : v121985 v (x ^ j) = j * v121985 v x := by
  induction j with
  | zero =>
    rw [pow_zero, zero_mul]
    unfold v121985
    exact (multiplicity_eq_zero (w894321 v one_ne_zero)).2 (by
      rw [Ideal.dvd_span_singleton]
      exact fun h => v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h))
  | succ j ih => rw [pow_succ, v232594 v (pow_ne_zero _ hx) hx, ih]; ring

theorem w029867 (v : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F} (hx : x ≠ 0) (j : ℕ) :
    x ∈ v.asIdeal ^ j ↔ j ≤ v121985 v x := by
  rw [← Ideal.dvd_span_singleton]
  exact (w894321 v hx).pow_dvd_iff_le_multiplicity

theorem w640839 (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) :
    ∃ N : ℕ, (N : 𝓞 F) ∈ v.asIdeal ^ j ∧ 0 < N := by
  refine ⟨Ideal.absNorm v.asIdeal ^ j, ?_, ?_⟩
  · push_cast
    exact Ideal.pow_mem_pow (Ideal.absNorm_mem _) j
  · exact pow_pos (Nat.pos_of_ne_zero (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot)) j

theorem w870955 (hT : w699321) (hL : w332718) (x : 𝓞 F)
    (hx : ∀ (v : HeightOneSpectrum (𝓞 F)) (e : ℕ), v.asIdeal ^ e ∣ w569765 F →
      ¬ v.asIdeal ^ (e + 1) ∣ w569765 F → x ∈ v.asIdeal ^ e) : w780992 2 x :=
  hT _ x (hL F x fun v e h1 h2 => by
    obtain ⟨N, hN, w595136⟩ := w640839 v (e - 1)
    exact ⟨0, N, hN, w595136, by rw [zero_pow w595136.ne', sub_zero]; exact hx v e h1 h2⟩)

theorem w779849 (x : 𝓞 F) : 0 ≤ w168457 x := Real.log_nonneg (le_max_left _ _)

theorem w915336 : w168457 (1 : 𝓞 F) = 0 := by simp [w168457, NumberField.house]

theorem w200685 (x : 𝓞 F) (j : ℕ) : w168457 (x ^ j) ≤ j * w168457 x := by
  induction j with
  | zero => simp [w915336]
  | succ j ih =>
    rw [pow_succ]
    have := (w439130.w906888.w042895.w732037 F (x ^ j) x).1
    push_cast
    linarith

theorem w634556 {x : F} {θ : ℝ} {a b : 𝓞 F} (hB : v696127 x θ a b) (j : Fin 3) :
    ![a, b, a + b] j ≠ 0 ∧ ![b, a, a] j ≠ 0 ∧ w168457 (![a, b, a + b] j) ≤ θ ∧ w168457 (![b, a, a] j) ≤ θ ∧
      ∀ v : HeightOneSpectrum (𝓞 F), v121985 v (![a, b, a + b] j) + v121985 v (![b, a, a] j) ≤ v121985 v (a * b * (a + b)) := by
  obtain ⟨-, h0⟩ := hB.eq
  have ha : a ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul h0)
  have hb : b ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul h0)
  have hc : a + b ≠ 0 := right_ne_zero_of_mul h0
  obtain ⟨la, lb, lc, -⟩ := hB.le
  have w472461 : ∀ v, v121985 v (a * b * (a + b)) = v121985 v a + v121985 v b + v121985 v (a + b) := fun v => by
    rw [v232594 v (mul_ne_zero ha hb) hc, v232594 v ha hb]
  fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one] <;> refine ⟨by assumption, by assumption, by assumption, by assumption,
      fun v => by rw [w472461 v]; omega⟩

theorem w349762 {x : F} {θ : ℝ} {a b : 𝓞 F} (hB : v696127 x θ a b) (v : HeightOneSpectrum (𝓞 F)) :
    3 * w563511 v ≤ v121985 v (a * b * (a + b)) := by
  obtain ⟨-, h0⟩ := hB.eq
  have ha : a ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul h0)
  have hb : b ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul h0)
  have hc : a + b ≠ 0 := right_ne_zero_of_mul h0
  have hD : w569765 F ≤ v.asIdeal ^ w563511 v :=
    le_trans Ideal.mul_le_left (Ideal.le_of_dvd (pow_multiplicity_dvd v.asIdeal (differentIdeal ℤ (𝓞 F))))
  have hm : ∀ z ∈ w569765 F, z ≠ 0 → w563511 v ≤ v121985 v z := fun z hz w333658 => (w029867 v w333658 _).1 (hD hz)
  rw [v232594 v (mul_ne_zero ha hb) hc, v232594 v ha hb]
  have h1 := hm a hB.mem.1 ha
  have h2 := hm b hB.mem.2 hb
  have h3 := hm (a + b) (Ideal.add_mem _ hB.mem.1 hB.mem.2) hc
  omega

theorem v734543 {x : F} {θ : ℝ} {a b : 𝓞 F} (hB : v696127 x θ a b) : 0 ≤ θ := by
  have h1 := (w439130.w906888.w042895.v999155.w570291 F).1
  refine le_trans ?_ hB.le.2.2.2
  unfold w399445
  exact mul_nonneg (by positivity) (by nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))])

theorem w400930 (hT : w699321) (hL : w332718) (x : 𝓞 F)
    (hx : ∀ (v : HeightOneSpectrum (𝓞 F)) (e : ℕ), v.asIdeal ^ e ∣ w569765 F →
      ¬ v.asIdeal ^ (e + 1) ∣ w569765 F → ∃ (z : 𝓞 F) (N : ℕ), (N : 𝓞 F) ∈ v.asIdeal ^ (e - 1) ∧ 0 < N ∧
        x - z ^ N ∈ v.asIdeal ^ e) : w780992 2 x :=
  hT _ x (hL F x hx)

theorem w214858 : w168457 (0 : 𝓞 F) = 0 := by simp [w168457, NumberField.house]

theorem w865919 {r : ℕ} (f : v943885 r) : 0 < f.e := by
  rcases f with f | f <;> simp [v943885.e]

theorem w745587 (v : HeightOneSpectrum (𝓞 F)) (e : ℕ) (he : v.asIdeal ^ e ∣ w569765 F) :
    e ≤ w563511 v + 1 := by
  obtain ⟨δ, hδ⟩ : ∃ δ, multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F)) = δ := ⟨_, rfl⟩
  have hD0 : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  have w221876 : (differentIdeal ℤ (𝓞 F)).radical ≠ ⊥ := fun h => hD0 (le_bot_iff.1 (h ▸ Ideal.le_radical))
  have w577635 : ¬ IsUnit v.asIdeal := by rw [Ideal.isUnit_iff]; exact v.isPrime.ne_top
  have hP0 : v.asIdeal ≠ 0 := v.ne_bot
  have hPp : Prime v.asIdeal := Ideal.prime_of_isPrime v.ne_bot v.isPrime
  have fin : ∀ I : Ideal (𝓞 F), I ≠ ⊥ → FiniteMultiplicity v.asIdeal I := fun I hI =>
    FiniteMultiplicity.of_not_isUnit w577635 hI
  obtain ⟨D', hD'⟩ := pow_multiplicity_dvd v.asIdeal (differentIdeal ℤ (𝓞 F))
  rw [hδ] at hD'
  have w042429 : ¬ v.asIdeal ∣ D' := by
    intro h
    have h1 : v.asIdeal ^ (δ + 1) ∣ differentIdeal ℤ (𝓞 F) := by
      rw [pow_succ, hD']
      exact mul_dvd_mul_left _ h
    have := ((fin _ hD0).pow_dvd_iff_le_multiplicity).1 h1
    omega
  have hle : v.asIdeal * D' ≤ (differentIdeal ℤ (𝓞 F)).radical := by
    intro z hz
    refine ⟨δ + 1, ?_⟩
    rw [hD']
    have h1 := Ideal.pow_mem_pow hz (δ + 1)
    rw [mul_pow] at h1
    exact Ideal.mul_mono (Ideal.pow_le_pow_right (Nat.le_succ _)) (Ideal.pow_le_self (Nat.succ_ne_zero _)) h1
  have w043364 : ¬ v.asIdeal ^ 2 ∣ (differentIdeal ℤ (𝓞 F)).radical := by
    intro h
    have h2 : v.asIdeal ^ 2 ∣ v.asIdeal * D' := Ideal.dvd_iff_le.2 (le_trans hle (Ideal.le_of_dvd h))
    rw [pow_two] at h2
    exact w042429 ((mul_dvd_mul_iff_left hP0).1 h2)
  have w944736 : multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F)).radical ≤ 1 := by
    by_contra h
    exact w043364 (((fin _ w221876).pow_dvd_iff_le_multiplicity).2 (by omega))
  have hmul := multiplicity_mul hPp (fin _ (mul_ne_zero hD0 w221876))
  have := ((fin _ (mul_ne_zero hD0 w221876)).pow_dvd_iff_le_multiplicity).1 he
  unfold w569765 at this
  unfold w563511
  omega

theorem w174183 (v : HeightOneSpectrum (𝓞 F)) : ∃ ϖ : 𝓞 F, ϖ ≠ 0 ∧ v121985 v ϖ = 1 := by
  have w713276 : v.asIdeal ^ 2 ≠ v.asIdeal := by
    intro h
    have h1 : v.asIdeal * v.asIdeal = v.asIdeal * 1 := by rw [mul_one, ← pow_two, h]
    have := mul_left_cancel₀ (show v.asIdeal ≠ 0 from v.ne_bot) h1
    exact v.isPrime.ne_top (by rw [this, Ideal.one_eq_top])
  obtain ⟨ϖ, hϖ, w092456⟩ := SetLike.exists_of_lt (lt_of_le_of_ne (Ideal.pow_le_self two_ne_zero) w713276)
  have h0 : ϖ ≠ 0 := fun h => w092456 (h ▸ Submodule.zero_mem _)
  refine ⟨ϖ, h0, le_antisymm ?_ ?_⟩
  · by_contra h
    exact w092456 ((w029867 v h0 2).2 (by omega))
  · exact (w029867 v h0 1).1 (by rwa [pow_one])

theorem w982640 (v : HeightOneSpectrum (𝓞 F)) {z c : 𝓞 F} (hc : c ≠ 0)
    (hz : z - c ∈ v.asIdeal ^ (v121985 v c + 1)) : z ≠ 0 ∧ v121985 v z = v121985 v c := by
  have hc1 : c ∉ v.asIdeal ^ (v121985 v c + 1) := fun h => by
    have := (w029867 v hc _).1 h
    omega
  have w333658 : z ≠ 0 := by
    rintro rfl
    rw [zero_sub, Ideal.neg_mem_iff] at hz
    exact hc1 hz
  refine ⟨w333658, le_antisymm ?_ ?_⟩
  · by_contra h
    have := Ideal.sub_mem _ ((w029867 v w333658 _).2 (by omega : v121985 v c + 1 ≤ v121985 v z)) hz
    rw [sub_sub_cancel] at this
    exact hc1 this
  · refine (w029867 v w333658 _).1 ?_
    have := Ideal.add_mem _ (Ideal.pow_le_pow_right (Nat.le_succ _) hz) ((w029867 v hc _).2 le_rfl)
    rwa [sub_add_cancel] at this

theorem w987430 {z : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (h : ∀ w : InfinitePlace F, w (z : F) ≤ B) :
    w168457 z ≤ Real.log B := by
  unfold w168457
  refine Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le hB ?_)
  unfold NumberField.house
  refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun φ => ?_
  rw [NumberField.canonicalEmbedding.apply_at]
  exact h (InfinitePlace.mk φ)

theorem w531268 {x : 𝓞 F} (hx : x ≠ 0) (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∑ v ∈ S, (v121985 v x : ℝ) * v296260 v ≤ Real.log (Ideal.absNorm (Ideal.span {x})) := by
  have hdvd : ∏ v ∈ S, v.asIdeal ^ v121985 v x ∣ Ideal.span {x} := by
    refine Finset.prod_dvd_of_coprime ?_ fun v _ => pow_multiplicity_dvd _ _
    intro v _ w _ hvw
    exact IsCoprime.pow (Ideal.isCoprime_iff_sup_eq.2
      (Ideal.IsMaximal.coprime_of_ne v.isMaximal w.isMaximal fun h => hvw (HeightOneSpectrum.ext h)))
  have w595136 : Ideal.absNorm (Ideal.span {x}) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact hx
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero w595136) (map_dvd Ideal.absNorm hdvd)
  rw [map_prod] at hle
  have hpos : ∀ v : HeightOneSpectrum (𝓞 F), 0 < Ideal.absNorm v.asIdeal := fun v =>
    Nat.pos_of_ne_zero (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot)
  calc ∑ v ∈ S, (v121985 v x : ℝ) * v296260 v
      = Real.log (∏ v ∈ S, ((Ideal.absNorm (v.asIdeal ^ v121985 v x) : ℕ) : ℝ)) := by
        rw [Real.log_prod]
        · refine Finset.sum_congr rfl fun v _ => ?_
          rw [map_pow, Nat.cast_pow, Real.log_pow]
          rfl
        · intro v _
          have := hpos v
          rw [map_pow, Nat.cast_pow]
          positivity
    _ ≤ _ := by
        refine Real.log_le_log ?_ (by exact_mod_cast hle)
        refine Finset.prod_pos fun v _ => ?_
        have := hpos v
        rw [map_pow, Nat.cast_pow]
        positivity

theorem w815677 {x : 𝓞 F} (hx : x ≠ 0) :
    Real.log (Ideal.absNorm (Ideal.span {x})) ≤ finrank ℚ F * w168457 x := by
  have h := (w439130.w906888.w042895.w732037 F x x).2
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold w370835 v023688 at h
  rw [div_le_iff₀ hd] at h
  rw [Ideal.absNorm_span_singleton]
  calc Real.log ((Algebra.norm ℤ x).natAbs : ℝ) ≤ Real.log (max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)|) := by
        rw [Nat.cast_natAbs, Int.cast_abs]
        exact Real.log_le_log (by
          have : (Algebra.norm ℤ x) ≠ 0 := by
            rwa [Ne, Algebra.norm_eq_zero_iff]
          positivity) (le_max_right _ _)
    _ ≤ _ := by linarith

theorem w562681 :
    Real.log (Ideal.absNorm (w569765 F)) ≤ 2 * (finrank ℚ F * w836812 F) := by
  have hD0 : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  have w393929 : 0 < Ideal.absNorm (differentIdeal ℤ (𝓞 F)) :=
    Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff])
  have hdvd : (differentIdeal ℤ (𝓞 F)).radical ∣ differentIdeal ℤ (𝓞 F) := Ideal.dvd_iff_le.2 Ideal.le_radical
  have hR := Nat.le_of_dvd w393929 (map_dvd Ideal.absNorm hdvd)
  have w157310 : 0 < Ideal.absNorm (differentIdeal ℤ (𝓞 F)).radical := Nat.pos_of_ne_zero fun h => by
    rw [Ideal.absNorm_eq_zero_iff] at h
    exact hD0 (le_bot_iff.1 (h ▸ Ideal.le_radical))
  have w579870 : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  have hd : (finrank ℚ F : ℝ) * w836812 F = Real.log (Ideal.absNorm (differentIdeal ℤ (𝓞 F))) := by
    unfold w836812
    rw [NumberField.absNorm_differentIdeal (K := F) (𝒪 := 𝓞 F), Nat.cast_natAbs, Int.cast_abs]
    field_simp
  unfold w569765
  rw [map_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), hd]
  have := Real.log_le_log (by exact_mod_cast w157310) (by exact_mod_cast hR :
    ((Ideal.absNorm (differentIdeal ℤ (𝓞 F)).radical : ℕ)  : ℝ) ≤ Ideal.absNorm (differentIdeal ℤ (𝓞 F)))
  linarith

theorem w412685 {x z : 𝓞 F} (hx : x ≠ 0) (hz : z ≠ 0)
    (h : ∀ v : HeightOneSpectrum (𝓞 F), v121985 v x ≤ v121985 v z) : x ∣ z := by
  rw [← Ideal.span_singleton_le_span_singleton, ← Ideal.dvd_iff_le]
  have hx' : Ideal.span {x} ≠ 0 := by rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  have hz' : Ideal.span {z} ≠ 0 := by rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hx' hz', Multiset.le_iff_count]
  intro P
  by_cases hP : P ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {x})
  · have hprime := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
    have w573381 := h ⟨P, Ideal.isPrime_of_prime hprime, hprime.ne_zero⟩
    unfold v121985 at w573381
    rwa [UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hprime.irreducible hx',
      UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hprime.irreducible hz', normalize_eq] at w573381
  · rw [Multiset.count_eq_zero.2 hP]
    exact Nat.zero_le _

theorem w665184 (w : InfinitePlace F) (z : 𝓞 F) : Real.posLog (w (z : F)) ≤ w168457 z := by
  have hwz : w (z : F) ≤ house (z : F) := by
    rw [← InfinitePlace.norm_embedding_eq w, NumberField.house, ← NumberField.canonicalEmbedding.apply_at]
    exact norm_le_pi_norm _ _
  rw [Real.posLog_def]
  refine max_le (w779849 z) ?_
  beta_reduce
  unfold w168457
  rcases (apply_nonneg w (z : F)).eq_or_lt with h | h
  · rw [← h, Real.log_zero]
    exact Real.log_nonneg (le_max_left _ _)
  · exact Real.log_le_log h (le_trans hwz (le_max_right _ _))

theorem w667045 {Q L : 𝓞 F} (hQ : Q ≠ 0) :
    ∑ w : InfinitePlace F, w.mult * Real.posLog (w ((L : F) / Q)) + Real.log (Ideal.absNorm (Ideal.span {Q})) ≤
      finrank ℚ F * (w168457 L + w168457 Q) := by
  have hQF : ((Q : 𝓞 F) : F) ≠ 0 := by exact_mod_cast hQ
  have hw : ∀ w : InfinitePlace F, 0 < w (Q : F) := fun w => InfinitePlace.pos_iff.2 hQF
  have w728137 : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (Q : F)) =
      Real.log (Ideal.absNorm (Ideal.span {Q})) := by
    have h1 := InfinitePlace.prod_eq_abs_norm (Q : F)
    rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]
    have h2 : ((Algebra.norm ℤ Q : ℤ) : ℝ) = ((Algebra.norm ℚ (Q : F) : ℚ) : ℝ) := by
      rw [← Algebra.coe_norm_int, Rat.cast_intCast]
    rw [h2, ← Rat.cast_abs, ← h1, Real.log_prod]
    · refine Finset.sum_congr rfl fun w _ => ?_
      rw [Real.log_pow]
    · intro w _
      exact pow_ne_zero _ (hw w).ne'
  have w220495 : ∀ w : InfinitePlace F, Real.posLog (w ((L : F) / Q)) + Real.log (w (Q : F)) ≤
      Real.posLog (w (L : F)) + Real.posLog (w (Q : F)) := fun w => by
    rw [map_div₀, div_eq_mul_inv]
    have h1 := Real.posLog_mul (x := w (L : F)) (y := (w (Q : F))⁻¹)
    have h2 := Real.posLog_sub_posLog_inv (x := w (Q : F))
    linarith
  calc ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w ((L : F) / Q)) +
        Real.log (Ideal.absNorm (Ideal.span {Q}))
      = ∑ w : InfinitePlace F, (w.mult : ℝ) * (Real.posLog (w ((L : F) / Q)) + Real.log (w (Q : F))) := by
        rw [← w728137, ← Finset.sum_add_distrib]
        simp only [mul_add]
    _ ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * (w168457 L + w168457 Q) := by
        refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
        have := w220495 w
        have := w665184 w L
        have := w665184 w Q
        linarith
    _ = finrank ℚ F * (w168457 L + w168457 Q) := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast InfinitePlace.sum_mult_eq

theorem w555026 (v : HeightOneSpectrum (𝓞 F)) (t : 𝓞 F) (j : ℕ) :
    t ^ (Ideal.absNorm v.asIdeal ^ j) - t ∈ v.asIdeal := by
  haveI := v.isMaximal
  letI : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field _
  have w713276 : Ideal.absNorm v.asIdeal ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  haveI : Finite (𝓞 F ⧸ v.asIdeal) := Nat.finite_of_card_ne_zero (by
    rwa [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply])
  letI := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
  have hcard : Fintype.card (𝓞 F ⧸ v.asIdeal) = Ideal.absNorm v.asIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, ← hcard, FiniteField.pow_card_pow, sub_self]

theorem v755959 (v : HeightOneSpectrum (𝓞 F)) (z : 𝓞 F) : v121985 v (-z) = v121985 v z := by
  unfold v121985
  rw [Ideal.span_singleton_neg]

theorem v768555 (v : HeightOneSpectrum (𝓞 F)) {l l' : 𝓞 F} (hl : l ≠ 0) (hl' : l' ≠ 0)
    (h : v121985 v l = v121985 v l') : ∃ t : 𝓞 F, l - t * l' ∈ v.asIdeal ^ (v121985 v l' + 1) := by
  have w513829 : Ideal.span {l'} ⊔ v.asIdeal ^ (v121985 v l' + 1) ∣ v.asIdeal ^ (v121985 v l' + 1) :=
    Ideal.dvd_iff_le.2 le_sup_right
  obtain ⟨i, hi, w979145⟩ := (dvd_prime_pow (Ideal.prime_of_isPrime v.ne_bot v.isPrime) _).1 w513829
  rw [associated_iff_eq] at w979145
  have hiu : i ≤ v121985 v l' := by
    by_contra hc
    have hi' : i = v121985 v l' + 1 := by omega
    have h1 : Ideal.span {l'} ≤ v.asIdeal ^ (v121985 v l' + 1) := by
      rw [← hi', ← w979145]
      exact le_sup_left
    have := (w029867 v hl' _).1 (h1 (Ideal.mem_span_singleton_self l'))
    omega
  have w676600 : l ∈ Ideal.span {l'} ⊔ v.asIdeal ^ (v121985 v l' + 1) := by
    rw [w979145]
    exact Ideal.pow_le_pow_right hiu ((w029867 v hl _).2 (by omega))
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 w676600
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 hy
  exact ⟨t, by rw [← hyz, add_sub_cancel_left]; exact hz⟩

theorem w246752 (v : HeightOneSpectrum (𝓞 F)) (δ : ℕ) {l l' : 𝓞 F} (hl : l ≠ 0) (hl' : l' ≠ 0)
    (h : v121985 v l = v121985 v l') : ∃ c : 𝓞 F, (∃ (z : 𝓞 F) (N : ℕ), (N : 𝓞 F) ∈ v.asIdeal ^ δ ∧ 0 < N ∧
      c - z ^ N ∈ v.asIdeal ^ (δ + 1)) ∧ l - c * l' ≠ 0 ∧ v121985 v l' + 1 ≤ v121985 v (l - c * l') ∧
      v121985 v (l - c * l') ≤ v121985 v l' + δ + 1 := by
  obtain ⟨t, ht⟩ := v768555 v hl hl' h
  have hq : 0 < Ideal.absNorm v.asIdeal := Nat.pos_of_ne_zero (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot)
  have hN : ((Ideal.absNorm v.asIdeal ^ δ : ℕ) : 𝓞 F) ∈ v.asIdeal ^ δ := by
    push_cast
    exact Ideal.pow_mem_pow (Ideal.absNorm_mem _) δ
  have w595136 : 0 < Ideal.absNorm v.asIdeal ^ δ := pow_pos hq δ
  have hs : l - t ^ (Ideal.absNorm v.asIdeal ^ δ) * l' ∈ v.asIdeal ^ (v121985 v l' + 1) := by
    have h1 : (t ^ (Ideal.absNorm v.asIdeal ^ δ) - t) * l' ∈ v.asIdeal ^ (v121985 v l' + 1) := by
      rw [pow_succ']
      exact Ideal.mul_mem_mul (w555026 v t δ) ((w029867 v hl' _).2 le_rfl)
    have := Ideal.sub_mem _ ht h1
    rw [show l - t * l' - (t ^ (Ideal.absNorm v.asIdeal ^ δ) - t) * l' =
      l - t ^ (Ideal.absNorm v.asIdeal ^ δ) * l' by ring] at this
    exact this
  obtain ⟨ϖ, w845218, hϖ⟩ := w174183 v
  by_cases hc : l - t ^ (Ideal.absNorm v.asIdeal ^ δ) * l' ∈ v.asIdeal ^ (v121985 v l' + δ + 2)
  · refine ⟨t ^ (Ideal.absNorm v.asIdeal ^ δ) + ϖ ^ (δ + 1), ⟨t, _, hN, w595136, ?_⟩, ?_⟩
    · rw [add_sub_cancel_left]
      exact (w029867 v (pow_ne_zero _ w845218) _).2 (by rw [v182947 v w845218, hϖ, mul_one])
    · have w579870 : -(ϖ ^ (δ + 1) * l') ≠ 0 := neg_ne_zero.2 (mul_ne_zero (pow_ne_zero _ w845218) hl')
      have w088828 : v121985 v (-(ϖ ^ (δ + 1) * l')) = v121985 v l' + δ + 1 := by
        rw [v755959, v232594 v (pow_ne_zero _ w845218) hl', v182947 v w845218, hϖ]
        ring
      have := w982640 v w579870 (z := l - (t ^ (Ideal.absNorm v.asIdeal ^ δ) + ϖ ^ (δ + 1)) * l') (by
        rw [w088828, show l - (t ^ (Ideal.absNorm v.asIdeal ^ δ) + ϖ ^ (δ + 1)) * l' - -(ϖ ^ (δ + 1) * l') =
          l - t ^ (Ideal.absNorm v.asIdeal ^ δ) * l' by ring]
        exact hc)
      refine ⟨this.1, ?_, ?_⟩ <;> rw [this.2, w088828] <;> omega
  · have w713276 : l - t ^ (Ideal.absNorm v.asIdeal ^ δ) * l' ≠ 0 := fun h0 => hc (h0 ▸ Submodule.zero_mem _)
    refine ⟨t ^ (Ideal.absNorm v.asIdeal ^ δ), ⟨t, _, hN, w595136, by rw [sub_self]; exact Submodule.zero_mem _⟩,
      w713276, (w029867 v w713276 _).1 hs, ?_⟩
    by_contra h2
    exact hc ((w029867 v w713276 _).2 (by omega))

theorem w255018 (x y : 𝓞 F) : w168457 (x - y) ≤ Real.log 2 + max (w168457 x) (w168457 y) := by
  have h1 : house ((x - y : 𝓞 F) : F) ≤ house (x : F) + house (y : F) := by
    push_cast
    unfold NumberField.house
    rw [map_sub]
    exact norm_sub_le _ _
  unfold w168457
  have hX : 1 ≤ max 1 (house (x : F)) := le_max_left _ _
  have hY : 1 ≤ max 1 (house (y : F)) := le_max_left _ _
  have hx' : house (x : F) ≤ max 1 (house (x : F)) := le_max_right _ _
  have hy' : house (y : F) ≤ max 1 (house (y : F)) := le_max_right _ _
  rcases le_total (max 1 (house (x : F))) (max 1 (house (y : F))) with h | h
  · have h2 : max 1 (house ((x - y : 𝓞 F) : F)) ≤ 2 * max 1 (house (y : F)) := max_le (by linarith) (by linarith)
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_mul (by norm_num) (by positivity)] at h3
    have h4 := Real.log_le_log (by positivity) h
    have := le_max_right (Real.log (max 1 (house (x : F)))) (Real.log (max 1 (house (y : F))))
    linarith
  · have h2 : max 1 (house ((x - y : 𝓞 F) : F)) ≤ 2 * max 1 (house (x : F)) := max_le (by linarith) (by linarith)
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_mul (by norm_num) (by positivity)] at h3
    have := le_max_left (Real.log (max 1 (house (x : F)))) (Real.log (max 1 (house (y : F))))
    linarith

end w988227

end w439130.Flat.v033979
