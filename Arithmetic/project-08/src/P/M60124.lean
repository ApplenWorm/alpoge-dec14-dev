module
public import P.M26965

@[expose] public section


namespace w387988.w875162.w549608

open Real Filter Topology w387988.w875162.w618339

theorem w797205 (E A B d l S P : ℝ) (hl : 10 ≤ l) (hd : 0 < d) (hdl : d * l ≤ 1 / 4) (hE : 0 ≤ E)
    (hB0 : 0 ≤ B) (hB : B ≤ A) (hS : S ≤ (2 * π * d) ^ 2 * E) (hP0 : 0 ≤ P)
    (hP : P ≤ B / d ^ 2 + 300 * l ^ 2 * A) : S * P ≤ A * (325 * l ^ 2 * E) := by
  have hA : 0 ≤ A := hB0.trans hB
  have w790510 : π ^ 2 ≤ 16 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
  have w871354 : (d * l) ^ 2 ≤ 1 / 16 := by nlinarith [mul_pos hd (by linarith : (0 : ℝ) < l)]
  calc S * P ≤ ((2 * π * d) ^ 2 * E) * (B / d ^ 2 + 300 * l ^ 2 * A) :=
        mul_le_mul hS hP hP0 (by positivity)
    _ = 4 * π ^ 2 * E * B + 1200 * π ^ 2 * (d * l) ^ 2 * E * A := by
        field_simp; ring
    _ ≤ 4 * 16 * E * A + 1200 * 16 * (1 / 16) * E * A := by gcongr
    _ ≤ A * (325 * l ^ 2 * E) := by
        have w715732 : (100 : ℝ) ≤ l ^ 2 := by nlinarith
        have w129952 : 0 ≤ E * A := by positivity
        nlinarith [mul_le_mul_of_nonneg_right w715732 w129952]

theorem w037267 (E A B l S P : ℝ) (hE : 0 ≤ E) (hB : B ≤ A) (hS : S ≤ E)
    (hP0 : 0 ≤ P) (hP : P ≤ 16 * l ^ 2 * B + 300 * l ^ 2 * A) : S * P ≤ A * (325 * l ^ 2 * E) := by
  have w667311 : 0 ≤ l ^ 2 := sq_nonneg l
  have h1 : P ≤ 316 * l ^ 2 * A := by nlinarith
  have hA : 0 ≤ 316 * l ^ 2 * A := hP0.trans h1
  calc S * P ≤ E * (316 * l ^ 2 * A) := mul_le_mul hS h1 hP0 hE
    _ ≤ A * (325 * l ^ 2 * E) := by nlinarith [mul_nonneg hE hA]

theorem w667355 (w147088 : w925277) (p : ℕ) (hp : Odd p) (Λ : PeriodPair) (w418967 : w707386 Λ)
    (l Y : ℝ) (hl : 10 ≤ l) (hτ : ‖Λ.ω₂ / Λ.ω₁‖ ≤ l) (ω σ : ℂ)
    (w675528 : ω = Λ.ω₁ ∧ σ = Λ.ω₂ / Λ.ω₁ ∨ ω = Λ.ω₂ ∧ σ = Λ.ω₁ / Λ.ω₂) (hσ : 1 / (2 * l) ≤ |σ.im|)
    (a : Fin 2 → ZMod p) (u : ℂ) (hu : |u.im| < Y + 1 + 1 / l)
    (hnot : ω / 2 + u * ω / p + w030968 Λ a ∉ Λ.lattice) :
    ‖w960153 σ ⌊(Y + 2) / |σ.im|⌋₊ u ^ 2 * Λ.weierstrassP (ω / 2 + u * ω / p + w030968 Λ a)‖ ≤
      (p / ‖Λ.ω₁‖) ^ 2 * (325 * l ^ 2 * Real.exp (2 * π * (2 * ⌊(Y + 2) / |σ.im|⌋₊ + 1) *
        (|u.im| + ⌊(Y + 2) / |σ.im|⌋₊ * |σ.im|))) := by
  set K := ⌊(Y + 2) / |σ.im|⌋₊ with hK
  set z := ω / 2 + u * ω / p + w030968 Λ a with hz
  set E := Real.exp (2 * π * (2 * K + 1) * (|u.im| + K * |σ.im|)) with w730890
  have w308160 : 0 < l := by linarith
  have w732630 : 0 < |σ.im| := lt_of_lt_of_le (by positivity) hσ
  have h1 : Λ.ω₁ ≠ 0 := by simpa using Λ.indep.ne_zero 0
  have w038838 : ω ≠ 0 := by
    rcases w675528 with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact h1
    · simpa using Λ.indep.ne_zero 1
  have w897446 : ‖Λ.ω₁‖ ≤ ‖ω‖ := by
    rcases w675528 with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact le_rfl
    · exact w418967.1
  have hp1 : (1 : ℝ) ≤ p := by
    obtain ⟨r, rfl⟩ := hp; push_cast; linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  have hn1 : 0 < ‖Λ.ω₁‖ := norm_pos_iff.mpr h1
  have w646643 : 0 < ‖ω‖ := norm_pos_iff.mpr w038838
  set A := (p / ‖Λ.ω₁‖) ^ 2 with w948971
  have w671926 : 0 ≤ A := by positivity
  have hA : (p / ‖ω‖) ^ 2 ≤ A := by
    have : (p : ℝ) / ‖ω‖ ≤ p / ‖Λ.ω₁‖ := div_le_div_of_nonneg_left (by positivity) hn1 w897446
    exact pow_le_pow_left₀ (by positivity) this 2
  have w979881 : 300 * ‖Λ.ω₂ / Λ.ω₁‖ ^ 2 / ‖Λ.ω₁‖ ^ 2 ≤ 300 * l ^ 2 * A := by
    have hτ2 : ‖Λ.ω₂ / Λ.ω₁‖ ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hτ 2
    have hp2 : (1 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
    rw [w948971, div_pow]
    calc 300 * ‖Λ.ω₂ / Λ.ω₁‖ ^ 2 / ‖Λ.ω₁‖ ^ 2 ≤ 300 * l ^ 2 / ‖Λ.ω₁‖ ^ 2 := by gcongr
      _ = 300 * l ^ 2 * (1 / ‖Λ.ω₁‖ ^ 2) := by ring
      _ ≤ 300 * l ^ 2 * ((p : ℝ) ^ 2 / ‖Λ.ω₁‖ ^ 2) := by gcongr
  have hdist : ∀ w ∈ Λ.lattice, ∃ j k : ℤ, ‖z - w‖ = ‖ω‖ / p * ‖u - (j - 1 / 2 + k * σ)‖ := by
    intro w hw
    obtain ⟨j, k, hjk⟩ := w543692 p Λ ω σ a hp w675528 w hw
    exact ⟨j, k, by rw [hz, hjk u, norm_mul, norm_div, Complex.norm_natCast]⟩
  have w553763 := (w147088 Λ w418967).1 z
  have hE : ‖w960153 σ K u ^ 2‖ ≤ E := w599065 σ u K
  have w076856 : 0 < E := Real.exp_pos _
  have hY : 0 ≤ Y + 2 := by
    have : 1 / l ≤ 1 := by rw [div_le_one w308160]; linarith
    linarith [abs_nonneg u.im]
  have w040100 : 1 / l + 1 / (4 * l) ≤ 1 := by
    rw [div_add_div _ _ w308160.ne' (by positivity), div_le_one (by positivity)]; nlinarith
  rw [norm_mul]
  by_cases w752278 : ∃ j k : ℤ, ‖u - (j - 1 / 2 + k * σ)‖ < 1 / (4 * l)
  · obtain ⟨j₀, k₀, h₀⟩ := w752278
    set d := ‖u - (j₀ - 1 / 2 + k₀ * σ)‖ with hd
    have hk₀ : |k₀| ≤ (K : ℤ) := by
      apply w646245 σ Y k₀ w732630
      have w588651 : |(k₀ : ℝ)| * |σ.im| ≤ |u.im| + d := by
        rw [← abs_mul, ← w536542 σ j₀ k₀]
        have h2 := Complex.abs_im_le_norm (u - (j₀ - 1 / 2 + k₀ * σ))
        rw [Complex.sub_im] at h2
        have h3 := abs_sub u.im (u.im - ((j₀ : ℂ) - 1 / 2 + k₀ * σ).im)
        rw [sub_sub_cancel] at h3
        linarith
      linarith
    rcases (norm_nonneg (u - (j₀ - 1 / 2 + k₀ * σ))).eq_or_lt with w579870 | w579870
    · have hu0 : u = j₀ - 1 / 2 + k₀ * σ := sub_eq_zero.mp (norm_eq_zero.mp w579870.symm)
      rw [hu0, w169524 σ K j₀ k₀ hk₀]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, norm_zero, zero_mul]
      positivity
    · rw [← hd] at w579870
      have hδ : ∀ w ∈ Λ.lattice, ‖ω‖ / p * d ≤ ‖z - w‖ := by
        intro w hw
        obtain ⟨j, k, hjk⟩ := hdist w hw
        rw [hjk]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        by_cases w195378 : j = j₀ ∧ k = k₀
        · obtain ⟨rfl, rfl⟩ := w195378; exact le_rfl
        · have hsep := w745471 σ l (by linarith) hσ j k j₀ k₀ w195378
          have w631905 : ‖((j : ℂ) - 1 / 2 + k * σ) - (j₀ - 1 / 2 + k₀ * σ)‖ ≤
              ‖u - (j - 1 / 2 + k * σ)‖ + d := by
            calc _ = ‖(u - (j₀ - 1 / 2 + k₀ * σ)) - (u - (j - 1 / 2 + k * σ))‖ := by ring_nf
              _ ≤ ‖u - (j₀ - 1 / 2 + k₀ * σ)‖ + ‖u - (j - 1 / 2 + k * σ)‖ := norm_sub_le _ _
              _ = _ := by rw [hd]; ring
          have : 1 / (2 * l) = 2 * (1 / (4 * l)) := by field_simp; norm_num
          linarith
      have hP := w553763 (‖ω‖ / p * d) (by positivity) hδ
      have w842573 : π * d ≤ 1 := by
        have w780940 : d ≤ 1 / 4 := by
          have : 1 / (4 * l) ≤ 1 / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          linarith
        nlinarith [Real.pi_lt_four, Real.pi_pos]
      have hS := w478558 σ u K j₀ k₀ hk₀ w842573
      rw [← hd] at hS
      have hinv : (‖ω‖ / p * d)⁻¹ ^ 2 = (p / ‖ω‖) ^ 2 / d ^ 2 := by
        field_simp
      rw [hinv] at hP
      have hP' : ‖Λ.weierstrassP z‖ ≤ (p / ‖ω‖) ^ 2 / d ^ 2 + 300 * l ^ 2 * A := by linarith
      have hdl : d * l ≤ 1 / 4 := by
        have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * l)).mp (by rw [one_div] at h₀ ⊢; exact h₀)
        linarith
      exact w797205 E A _ d l _ _ hl w579870 hdl w076856.le (by positivity) hA hS (norm_nonneg _) hP'
  · simp only [not_exists, not_lt] at w752278
    have hδ : ∀ w ∈ Λ.lattice, ‖ω‖ / p * (1 / (4 * l)) ≤ ‖z - w‖ := by
      intro w hw
      obtain ⟨j, k, hjk⟩ := hdist w hw
      rw [hjk]
      exact mul_le_mul_of_nonneg_left (w752278 j k) (by positivity)
    have hP := w553763 _ (by positivity) hδ
    have hinv : (‖ω‖ / p * (1 / (4 * l)))⁻¹ ^ 2 = 16 * l ^ 2 * (p / ‖ω‖) ^ 2 := by
      field_simp; ring
    rw [hinv] at hP
    exact w037267 E A _ l _ _ w076856.le hA hE (norm_nonneg _) (by linarith)

theorem w663994 (l Y s c : ℝ) (K : ℕ) (hl : 10 ≤ l) (w108215 : l ≤ Y) (hs0 : 0 ≤ s)
    (hs : s ≤ Y + 1 + 1 / l) (hc : 1 / (2 * l) ≤ c) (hKc : K * c ≤ Y + 2) :
    325 * l ^ 2 * Real.exp (2 * π * (2 * K + 1) * (s + K * c)) ≤ Real.exp (150 * l * Y ^ 2) := by
  have w308160 : 0 < l := by linarith
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  have hK : (K : ℝ) ≤ 2 * l * (Y + 2) := by
    have h2 : (K : ℝ) * (1 / (2 * l)) ≤ Y + 2 :=
      (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg K)).trans hKc
    rw [mul_one_div, div_le_iff₀ (by positivity)] at h2
    linarith
  have hpos : 0 < 325 * l ^ 2 := by positivity
  rw [← Real.exp_log hpos, ← Real.exp_add, Real.exp_le_exp]
  have w463900 : Real.log (325 * l ^ 2) ≤ 325 * l ^ 2 := by
    have := Real.log_le_sub_one_of_pos hpos; linarith
  have w425870 : 1 / l ≤ 1 / 10 := by
    rw [div_le_div_iff₀ w308160 (by norm_num)]; linarith
  have h1 : 2 * (K : ℝ) + 1 ≤ 4 * l * (Y + 2) + 1 := by linarith
  have h2 : s + K * c ≤ 2 * Y + 31 / 10 := by linarith
  have h3 : (2 * (K : ℝ) + 1) * (s + K * c) ≤ (4 * l * (Y + 2) + 1) * (2 * Y + 31 / 10) :=
    mul_le_mul h1 h2 (by positivity) (by nlinarith)
  have h4 : 2 * π ≤ 63 / 10 := by linarith [Real.pi_lt_d2]
  have h5 : 2 * π * (2 * K + 1) * (s + K * c) ≤ 63 / 10 * ((4 * l * (Y + 2) + 1) * (2 * Y + 31 / 10)) := by
    rw [mul_assoc]
    exact mul_le_mul h4 h3 (by positivity) (by norm_num)
  have hY : 10 ≤ Y := by linarith
  have e1 : l ^ 2 ≤ l * Y := by nlinarith
  have e2 : 10 * (l * Y) ≤ l * Y ^ 2 := by nlinarith [mul_nonneg w308160.le (by linarith : (0 : ℝ) ≤ Y - 10)]
  have w694113 : 10 * l ≤ l * Y := by nlinarith
  have w033666 : 10 * Y ≤ l * Y := by nlinarith
  have w574061 : 100 ≤ l * Y := by nlinarith
  nlinarith

theorem w317207 (l Y : ℝ) (K : ℕ) (hl : 10 ≤ l) (w108215 : l ≤ Y) (hK : (K : ℝ) ≤ 2 * l * (Y + 2)) :
    (8 * l) ^ (-(12 * l * Y)) ≤ (1 / (8 * l)) ^ (2 * (2 * K + 1)) := by
  have w308160 : 0 < l := by linarith
  rw [show (1 / (8 * l)) ^ (2 * (2 * K + 1)) = (8 * l) ^ (-((2 * (2 * K + 1) : ℕ) : ℝ)) by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, one_div, inv_pow]]
  apply Real.rpow_le_rpow_of_exponent_le (by linarith)
  push_cast
  nlinarith

end w387988.w875162.w549608

namespace w387988.w875162

open Real Filter Topology w549608 w387988.w875162.w618339

theorem w366193 : w549608 := by
  intro w147088 p Λ l Y ω hp w418967 hl w108215 hτ hω
  obtain ⟨σ, w675528⟩ : ∃ σ : ℂ, ω = Λ.ω₁ ∧ σ = Λ.ω₂ / Λ.ω₁ ∨ ω = Λ.ω₂ ∧ σ = Λ.ω₁ / Λ.ω₂ := by
    rcases hω with h | h
    · exact ⟨_, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨_, Or.inr ⟨h, rfl⟩⟩
  have w239942 : 1 ≤ l := by linarith
  have w308160 : 0 < l := by linarith
  have hσ : 1 / (2 * l) ≤ |σ.im| := by
    rcases w675528 with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact (w925867 Λ l w418967 w239942 hτ).1
    · exact (w925867 Λ l w418967 w239942 hτ).2
  have w732630 : 0 < |σ.im| := lt_of_lt_of_le (by positivity) hσ
  set K := ⌊(Y + 2) / |σ.im|⌋₊ with hK
  have w132294 : (K : ℝ) * |σ.im| ≤ Y + 2 := by
    have := Nat.floor_le (div_nonneg (by linarith) w732630.le : 0 ≤ (Y + 2) / |σ.im|)
    rwa [le_div_iff₀ w732630] at this
  have hK2 : (K : ℝ) ≤ 2 * l * (Y + 2) := by
    have h2 : (K : ℝ) * (1 / (2 * l)) ≤ Y + 2 :=
      (mul_le_mul_of_nonneg_left hσ (Nat.cast_nonneg K)).trans w132294
    rw [mul_one_div, div_le_iff₀ (by positivity)] at h2
    linarith
  have w038838 : ω ≠ 0 := by
    rcases w675528 with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · simpa using Λ.indep.ne_zero 0
    · simpa using Λ.indep.ne_zero 1
  have hp0 : (p : ℂ) ≠ 0 := by
    obtain ⟨r, rfl⟩ := hp; norm_cast
  have hc : ω / p ≠ 0 := div_ne_zero w038838 hp0
  have hzeq : ∀ (a : Fin 2 → ZMod p) (t : ℂ),
      ω / 2 + t * ω / p + w030968 Λ a = ω / p * t + (ω / 2 + w030968 Λ a) :=
    fun a t => by ring
  have w359813 : ∀ (a : Fin 2 → ZMod p) (u : ℂ), |u.im| < Y + 1 + 1 / l →
      ω / p * u + (ω / 2 + w030968 Λ a) ∉ Λ.lattice →
      ‖w960153 σ K u ^ 2 * Λ.weierstrassP (ω / p * u + (ω / 2 + w030968 Λ a))‖ ≤
        (p / ‖Λ.ω₁‖) ^ 2 * Real.exp (150 * l * Y ^ 2) := by
    intro a u hu hnot
    rw [← hzeq] at hnot ⊢
    refine (w667355 w147088 p hp Λ w418967 l Y hl hτ ω σ w675528 hσ a u hu hnot).trans ?_
    gcongr
    exact w663994 l Y |u.im| |σ.im| K hl w108215 (abs_nonneg _) hu.le hσ w132294
  refine ⟨fun t => w960153 σ K t ^ 2,
    fun a => w805289 Λ (ω / p) (ω / 2 + w030968 Λ a) fun t => w960153 σ K t ^ 2,
    fun t => w746089 σ K t, fun t ht => ?_, fun a => ?_⟩
  · exact (w317207 l Y K hl w108215 hK2).trans (w177291 σ t K l w239942 hσ ht)
  have hA : AnalyticOnNhd ℂ (w805289 Λ (ω / p) (ω / 2 + w030968 Λ a)
      fun t => w960153 σ K t ^ 2) {t | |t.im| ≤ Y + 1} := by
    intro t ht
    replace ht : |t.im| ≤ Y + 1 := ht
    by_cases hz : ω / p * t + (ω / 2 + w030968 Λ a) ∈ Λ.lattice
    · obtain ⟨j, k, hjk⟩ := w543692 p Λ ω σ a hp w675528 _ hz
      have h0 := hjk t
      rw [hzeq, sub_self, eq_comm, mul_eq_zero] at h0
      have w082701 : t = j - 1 / 2 + k * σ := sub_eq_zero.mp (h0.resolve_left hc)
      have hk : |k| ≤ (K : ℤ) := by
        apply w646245 σ Y k w732630
        rw [← abs_mul, ← w536542 σ j k, ← w082701]
        linarith
      exact w752914 Λ _ _ hc (w960153 σ K) (w770773 σ K) t
        (by rw [w082701]; exact w169524 σ K j k hk) hz
    · exact w024569 Λ _ _ _ ((w770773 σ K).pow 2) t hz
  refine ⟨fun t ht => hA t (by simpa using ht), fun t ht => ⟨?_, fun hnot => ?_⟩⟩
  · apply w235464 Λ _ _ hc _ t (hA t (by simpa using ht))
    have w425870 : 0 < 1 / l := by positivity
    have hopen : ∀ᶠ u in 𝓝 t, |u.im| < Y + 1 + 1 / l :=
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).mem_nhds
        (by show |t.im| < Y + 1 + 1 / l; linarith)
    filter_upwards [nhdsWithin_le_nhds hopen] with u hu hnot using w359813 a u hu hnot
  · rw [hzeq] at hnot ⊢
    simp only [w805289, ite_eq_right hnot]

end w387988.w875162
