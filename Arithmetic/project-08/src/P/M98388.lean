module
public import P.M95243

@[expose] public section

noncomputable section

namespace w439130.v262029.v131027

open w351061 w387988 IsDedekindDomain NumberField Real Module
open scoped Classical

namespace w906950

variable {F : Type} [Field F] [NumberField F]

lemma w026976 {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0) :
    w698702 v x = 0 ↔ v.valuation F x = 1 := by
  have h0 : v.valuation F x ≠ 0 := by simpa using hx
  constructor
  · intro h
    have h' : WithZero.log (v.valuation F x) = 0 := by
      unfold w698702 at h; omega
    rw [← WithZero.exp_log h0, h', WithZero.exp_zero]
  · intro h
    simp [w698702, h]

lemma w830758 {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0) :
    0 ≤ w698702 v x ↔ v.valuation F x ≤ 1 := by
  have h0 : v.valuation F x ≠ 0 := by simpa using hx
  unfold w698702
  rw [neg_nonneg, WithZero.log_le_iff_le_exp h0, WithZero.exp_zero]

lemma w241310 {v : HeightOneSpectrum (𝓞 F)} {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    w698702 v (x * y) = w698702 v x + w698702 v y := by
  have hx0 : v.valuation F x ≠ 0 := by simpa using hx
  have hy0 : v.valuation F y ≠ 0 := by simpa using hy
  unfold w698702
  rw [map_mul, WithZero.log_mul hx0 hy0]
  ring

lemma w028879 {v : HeightOneSpectrum (𝓞 F)} {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    w698702 v (x / y) = w698702 v x - w698702 v y := by
  have hx0 : v.valuation F x ≠ 0 := by simpa using hx
  have hy0 : v.valuation F y ≠ 0 := by simpa using hy
  unfold w698702
  rw [map_div₀, WithZero.log_div hx0 hy0]
  ring

lemma w978745 (v : HeightOneSpectrum (𝓞 F)) (x : F) (n : ℕ) :
    w698702 v (x ^ n) = n * w698702 v x := by
  unfold w698702
  rw [map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

lemma w431697 (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) : v.valuation F (n : F) ≤ 1 := by
  simpa using v.valuation_le_one (n : 𝓞 F)

lemma w092171 (v : HeightOneSpectrum (𝓞 F)) {n : ℕ} (hn : n ≠ 0) : 0 ≤ w698702 v (n : F) :=
  (w830758 (by exact_mod_cast hn)).2 (w431697 v n)

lemma w044936 {v : HeightOneSpectrum (𝓞 F)} {p : ℕ} (hp : p ≠ 0)
    (h : v.valuation F ((6 * p : ℕ) : F) = 1) : v.valuation F (1728 : F) = 1 := by
  have w258551 : w698702 v ((6 * p : ℕ) : F) = 0 :=
    (w026976 (by exact_mod_cast Nat.mul_ne_zero (by norm_num) hp)).2 h
  have w132615 : ((6 * p : ℕ) : F) = 2 * 3 * (p : F) := by push_cast; ring
  have w916483 : (1728 : F) = 2 ^ 6 * 3 ^ 3 := by norm_num
  have h2 : 0 ≤ w698702 v (2 : F) := by simpa using w092171 (F := F) v (n := 2) (by norm_num)
  have h3 : 0 ≤ w698702 v (3 : F) := by simpa using w092171 (F := F) v (n := 3) (by norm_num)
  have hpn := w092171 (F := F) v hp
  have w570428 : (2 : F) ≠ 0 := by norm_num
  have w074350 : (3 : F) ≠ 0 := by norm_num
  have w951349 : (p : F) ≠ 0 := by exact_mod_cast hp
  rw [w132615, w241310 (mul_ne_zero w570428 w074350) w951349, w241310 w570428 w074350] at w258551
  refine (w026976 (by norm_num)).1 ?_
  rw [w916483, w241310 (pow_ne_zero _ w570428) (pow_ne_zero _ w074350), w978745, w978745]
  omega

lemma w667004 {k : ℕ} {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ 0 ∨ b ≠ 0)
    (hk : k = 2 ∨ k = 10 ∧ (3 : ℤ) ∣ a) : (1 : ℝ) ≤ a / 3 + b / 2 + (w985259 k a b : ℝ) / 24 := by
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb
  unfold w985259
  split_ifs with h1 h2 h3
  · have : (b : ℝ) = 1 := by exact_mod_cast h1
    push_cast; linarith
  · have : (a : ℝ) = 1 := by exact_mod_cast h2.2
    push_cast; linarith
  · have : (a : ℝ) = 2 := by exact_mod_cast h3.2
    push_cast; linarith
  · have : 3 ≤ a ∨ 2 ≤ b := by omega
    rcases this with h | h
    · have : (3 : ℝ) ≤ a := by exact_mod_cast h
      push_cast; linarith
    · have : (2 : ℝ) ≤ b := by exact_mod_cast h
      push_cast; linarith

lemma v249451 (v : HeightOneSpectrum (𝓞 F)) {j : F} (hj : j ≠ 0) (hj' : j - 1728 ≠ 0) {m k : ℕ}
    (hm : v.valuation F (m : F) = 1 → v.valuation F (1728 : F) = 1)
    (hk : v.valuation F (m : F) = 1 → 0 ≤ w698702 v j → k = 2 ∨ k = 10 ∧ (3 : ℤ) ∣ w698702 v j) :
    (if v.valuation F (j / 1728) ≠ 1 ∨ v.valuation F (j / 1728 - 1) ≠ 1 then (1 : ℝ) else 0) ≤
      (if v.valuation F (m : F) ≠ 1 then (1 : ℝ) else 0) + (if 1 < v.valuation F j then (1 : ℝ) else 0) +
        (((max 0 (w698702 v j) : ℤ) : ℝ) / 3 + ((max 0 (w698702 v (j - 1728)) : ℤ) : ℝ) / 2 +
          (w083999 m k j v : ℝ) / 24) := by
  have hL : (if v.valuation F (j / 1728) ≠ 1 ∨ v.valuation F (j / 1728 - 1) ≠ 1 then (1 : ℝ) else 0) ≤ 1 := by
    split_ifs <;> norm_num
  have hA : (0 : ℝ) ≤ (if v.valuation F (m : F) ≠ 1 then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  have hB : (0 : ℝ) ≤ (if 1 < v.valuation F j then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  have w512847 : (0 : ℝ) ≤ ((max 0 (w698702 v j) : ℤ) : ℝ) := by exact_mod_cast le_max_left _ _
  have hZ' : (0 : ℝ) ≤ ((max 0 (w698702 v (j - 1728)) : ℤ) : ℝ) := by exact_mod_cast le_max_left _ _
  have hG : (0 : ℝ) ≤ (w083999 m k j v : ℝ) := by positivity
  by_cases w911673 : v.valuation F (m : F) = 1
  swap
  · rw [ite_eq_left w911673]; linarith
  by_cases w937357 : 1 < v.valuation F j
  · rw [ite_eq_left w937357]; linarith
  have hint : v.valuation F j ≤ 1 := not_lt.1 w937357
  have h1728 := hm w911673
  have ha : 0 ≤ w698702 v j := (w830758 hj).2 hint
  have hb : 0 ≤ w698702 v (j - 1728) := by
    refine (w830758 hj').2 ((Valuation.map_sub _ _ _).trans ?_)
    rw [h1728]
    exact max_le hint le_rfl
  have w169087 : w083999 m k j v = w985259 k (w698702 v j) (w698702 v (j - 1728)) := by
    unfold w083999
    rw [ite_eq_left (⟨w911673, ha⟩ : _ ∧ _)]
  rw [w169087, max_eq_right ha, max_eq_right hb]
  by_cases hab : w698702 v j = 0 ∧ w698702 v (j - 1728) = 0
  · have e1 : v.valuation F (j / 1728) = 1 := by
      rw [map_div₀, h1728, div_one]
      exact (w026976 hj).1 hab.1
    have e2 : v.valuation F (j / 1728 - 1) = 1 := by
      have : j / 1728 - 1 = (j - 1728) / 1728 := by field_simp
      rw [this, map_div₀, h1728, div_one]
      exact (w026976 hj').1 hab.2
    rw [ite_eq_right (by simp [e1, e2])]
    have ha' : (0 : ℝ) ≤ w698702 v j := by exact_mod_cast ha
    have hb' : (0 : ℝ) ≤ w698702 v (j - 1728) := by exact_mod_cast hb
    have hg' : (0 : ℝ) ≤ (w985259 k (w698702 v j) (w698702 v (j - 1728)) : ℝ) := by positivity
    linarith
  · have hab' : w698702 v j ≠ 0 ∨ w698702 v (j - 1728) ≠ 0 := by tauto
    have := w667004 ha hb hab' (hk w911673 ha)
    linarith


lemma w121200 (v : HeightOneSpectrum (𝓞 F)) {j : F} (hj : j ≠ 0) (hj' : j - 1728 ≠ 0) {m k : ℕ}
    (hm : v.valuation F (m : F) = 1 → v.valuation F (1728 : F) = 1)
    (hk : v.valuation F (m : F) = 1 → 0 ≤ w698702 v j → k = 2 ∨ k = 10 ∧ (3 : ℤ) ∣ w698702 v j) :
    (if v.valuation F (j / 1728) ≠ 1 ∨ v.valuation F (j / 1728 - 1) ≠ 1 then (1 : ℝ) else 0) *
        log (Ideal.absNorm v.asIdeal) ≤
      (if v.valuation F (m : F) ≠ 1 then (1 : ℝ) else 0) * log (Ideal.absNorm v.asIdeal) +
        (if 1 < v.valuation F j then (1 : ℝ) else 0) * log (Ideal.absNorm v.asIdeal) +
        ((max 0 (w698702 v j) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal) / 3 +
        ((max 0 (w698702 v (j - 1728)) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal) / 2 +
        (w083999 m k j v : ℝ) * log (Ideal.absNorm v.asIdeal) / 24 := by
  have h := mul_le_mul_of_nonneg_right (v249451 v hj hj' hm hk)
    (Real.log_natCast_nonneg (Ideal.absNorm v.asIdeal))
  calc _ ≤ _ := h
    _ = _ := by ring

lemma w820579 : Infinite (HeightOneSpectrum (𝓞 F)) := by
  have hinj := FaithfulSMul.algebraMap_injective ℤ (𝓞 F)
  have w257393 : ∀ q : Nat.Primes, ∃ Q : Ideal (𝓞 F), Q.IsPrime ∧ Ideal.under ℤ Q = Ideal.span {((q : ℕ) : ℤ)} := by
    intro q
    have : (Ideal.span {((q : ℕ) : ℤ)}).IsPrime :=
      (Ideal.span_singleton_prime (by exact_mod_cast q.2.ne_zero)).mpr (Nat.prime_iff_prime_int.mp q.2)
    refine Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain _ ?_
    rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]
    exact bot_le
  choose Q hQ w659561 using w257393
  have hmem : ∀ q : Nat.Primes, algebraMap ℤ (𝓞 F) ((q : ℕ) : ℤ) ∈ Q q := fun q => by
    rw [← Ideal.mem_comap]
    change _ ∈ Ideal.under ℤ (Q q)
    rw [w659561 q]
    exact Ideal.mem_span_singleton_self _
  let e : Nat.Primes → HeightOneSpectrum (𝓞 F) := fun q => ⟨Q q, hQ q, fun h => by
    have := hmem q
    rw [h, Ideal.mem_bot] at this
    exact q.2.ne_zero (by exact_mod_cast hinj (this.trans (map_zero _).symm))⟩
  refine Infinite.of_injective e fun q r h => ?_
  have w477261 : Ideal.span {((q : ℕ) : ℤ)} = Ideal.span {((r : ℕ) : ℤ)} := by
    rw [← w659561 q, ← w659561 r]
    exact congrArg (fun v : HeightOneSpectrum (𝓞 F) => Ideal.under ℤ v.asIdeal) h
  rw [Ideal.span_singleton_eq_span_singleton, Int.associated_iff_natAbs] at w477261
  exact Subtype.ext (by simpa using w477261)

lemma w841836 (v : HeightOneSpectrum (𝓞 F)) : 0 < log (Ideal.absNorm v.asIdeal) := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by exact_mod_cast NumberField.HeightOneSpectrum.absNorm_ne_zero v
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  exact Real.log_pos (by exact_mod_cast Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨h0, h1⟩)

lemma w193839 {x : F}
    (h : ∀ v : HeightOneSpectrum (𝓞 F), v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1) : w647290 x = 0 := by
  have := w820579 (F := F)
  unfold w647290
  rw [finsum_of_infinite_support, zero_div]
  refine Set.infinite_univ.mono fun v _ => ?_
  rw [Function.mem_support, finsum_eq_if, ite_eq_left (h v)]
  exact (w841836 v).ne'

lemma w062152 {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0)
    (h : v ∉ HeightOneSpectrum.Support (𝓞 F) x ∪ HeightOneSpectrum.Support (𝓞 F) x⁻¹) :
    v.valuation F x = 1 := by
  have h1 : ¬ 1 < v.valuation F x := fun hh => h (Or.inl hh)
  have h2 : ¬ 1 < v.valuation F x⁻¹ := fun hh => h (Or.inr hh)
  rw [map_inv₀] at h2
  have h0 : 0 < v.valuation F x := zero_lt_iff.mpr (by simpa using hx)
  exact le_antisymm (not_lt.1 h1) ((inv_le_one₀ h0).1 (not_lt.1 h2))

omit [NumberField F] in
lemma w232345 (s : Finset (HeightOneSpectrum (𝓞 F))) (f : HeightOneSpectrum (𝓞 F) → ℝ)
    (hf : ∀ v, v ∉ s → f v = 0) : ∑ᶠ v, f v = ∑ v ∈ s, f v :=
  finsum_eq_sum_of_support_subset f fun v w573381 => by
    by_contra h
    exact w573381 (hf v (by simpa using h))

omit [NumberField F] in
lemma w041494 (s : Finset (HeightOneSpectrum (𝓞 F))) (P : HeightOneSpectrum (𝓞 F) → Prop)
    [DecidablePred P] (g : HeightOneSpectrum (𝓞 F) → ℝ) (hP : ∀ v, v ∉ s → ¬ P v) :
    (∑ᶠ (v) (_ : P v), g v) = ∑ v ∈ s, (if P v then (1 : ℝ) else 0) * g v := by
  rw [w232345 s _ fun v w573381 => by rw [finsum_eq_if]; simp [hP v w573381]]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [finsum_eq_if]
  split_ifs <;> simp

lemma w181033 {v : HeightOneSpectrum (𝓞 F)} {j : F} (h1728 : v.valuation F (1728 : F) = 1)
    (h1 : v.valuation F j = 1) (h2 : v.valuation F (j - 1728) = 1) :
    v.valuation F (j / 1728) = 1 ∧ v.valuation F (j / 1728 - 1) = 1 := by
  refine ⟨by rw [map_div₀, h1728, div_one, h1], ?_⟩
  have : j / 1728 - 1 = (j - 1728) / 1728 := by field_simp
  rw [this, map_div₀, h1728, div_one, h2]

end w906950

open w906950 in
theorem w044504 : w906950 := by
  intro w767865 F _ _ W p k hΔ hp hk w937357 w169087
  have hp0 : p ≠ 0 := by omega
  have w718960 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have w800614 : log 3 ≤ log p := Real.log_le_log (by norm_num) w718960
  have w317100 : 0 < log 3 := Real.log_pos (by norm_num)
  have w774704 : 0 ≤ ht (w420111 W) := by unfold ht; positivity
  have hrhs : 0 ≤ (23 / 24 + 1 / (p : ℝ)) * ht (w420111 W) + 50 * log p := by
    have : 0 ≤ (23 / 24 + 1 / (p : ℝ)) * ht (w420111 W) := by positivity
    linarith
  set j := w420111 W with w882727
  by_cases hj : j = 0
  · rw [w193839 fun v => Or.inl (by simp [hj])]
    exact hrhs
  by_cases hj' : j - 1728 = 0
  · have h0 : j / 1728 - 1 = 0 := by rw [sub_eq_zero.1 hj']; norm_num
    rw [w193839 fun v =>              Or.inr (by simp [h0])]
    exact hrhs
  have w148024 : W.c₄ ≠ 0 := fun h => hj (by simp [w882727, w420111, h])
  have hk' : ∀ v : HeightOneSpectrum (𝓞 F), v.valuation F ((6 * p : ℕ) : F) = 1 → 0 ≤ w698702 v j →
      k = 2 ∨ k = 10 ∧ (3 : ℤ) ∣ w698702 v j := by
    intro v w911673 ha
    rcases hk with hk | ⟨hk, h3⟩
    · exact Or.inl hk
    · refine Or.inr ⟨hk, ?_⟩
      have e : w698702 v j = 3 * w698702 v W.c₄ - w698702 v W.Δ := by
        rw [w882727, w420111, w028879 (pow_ne_zero _ w148024) hΔ, w978745]
        push_cast
        ring
      rw [e]
      exact dvd_sub (dvd_mul_right _ _) (h3 v w911673 ha)
  have hc0 : ((6 * p : ℕ) : F) ≠ 0 := by exact_mod_cast Nat.mul_ne_zero (by norm_num) hp0
  set s := (((HeightOneSpectrum.Support.finite (𝓞 F) j).union (HeightOneSpectrum.Support.finite (𝓞 F) j⁻¹)).union
    (((HeightOneSpectrum.Support.finite (𝓞 F) (j - 1728)).union
      (HeightOneSpectrum.Support.finite (𝓞 F) (j - 1728)⁻¹)).union
      ((HeightOneSpectrum.Support.finite (𝓞 F) ((6 * p : ℕ) : F)).union
        (HeightOneSpectrum.Support.finite (𝓞 F) ((6 * p : ℕ) : F)⁻¹)))).toFinset with hs
  have hout : ∀ v, v ∉ s → v.valuation F j = 1 ∧ v.valuation F (j - 1728) = 1 ∧
      v.valuation F ((6 * p : ℕ) : F) = 1 := by
    intro v w573381
    rw [hs, Set.Finite.mem_toFinset] at w573381
    exact ⟨w062152 hj fun h => w573381 (Or.inl h),
      w062152 hj' fun h => w573381 (Or.inr (Or.inl h)),
      w062152 hc0 fun h => w573381 (Or.inr (Or.inr h))⟩
  have w465394 := w041494 s (fun v => v.valuation F (j / 1728) ≠ 1 ∨ v.valuation F (j / 1728 - 1) ≠ 1)
    (fun v => log (Ideal.absNorm v.asIdeal)) fun v w573381 => by
      obtain ⟨h1, h2, h3⟩ := hout v w573381
      have := w181033 (w044936 hp0 h3) h1 h2
      simp [this.1, this.2]
  have w849025 := w041494 s (fun v => v.valuation F ((6 * p : ℕ) : F) ≠ 1)
    (fun v => log (Ideal.absNorm v.asIdeal)) fun v w573381 h => h (hout v w573381).2.2
  have EB := w041494 s (fun v => 1 < v.valuation F j)
    (fun v => log (Ideal.absNorm v.asIdeal)) fun v w573381 => by simp [(hout v w573381).1]
  have w494364 := w232345 s
    (fun v => ((max 0 (w698702 v j) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) fun v w573381 => by
      simp [(w026976 hj).2 (hout v w573381).1]
  have w742528 := w232345 s
    (fun v => ((max 0 (w698702 v (j - 1728)) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) fun v w573381 => by
      simp [(w026976 hj').2 (hout v w573381).2.1]
  have w275468 := w232345 s
    (fun v => (w083999 (6 * p) k j v : ℝ) * log (Ideal.absNorm v.asIdeal)) fun v w573381 => by
      obtain ⟨h1, h2, h3⟩ := hout v w573381
      have ha := (w026976 hj).2 h1
      have hb := (w026976 hj').2 h2
      have : w083999 (6 * p) k j v = 0 := by
        unfold w083999
        rw [ite_eq_left (⟨h3, ha.ge⟩ : _ ∧ _), ha, hb]
        simp [w985259]
      simp [this]
  obtain ⟨w322687, hsub, hM⟩ := w767865 F j (6 * p) (by omega)
  obtain ⟨w034426, -, -⟩ := w767865 F (j - 1728) 1 le_rfl
  unfold w280357 at w937357
  rw [w849025] at hM
  rw [EB] at w937357
  rw [w494364] at w322687
  rw [w742528] at w034426
  rw [w275468] at w169087
  have key := Finset.sum_le_sum (s := s) fun v _ =>
    w121200 v hj hj' (m := 6 * p) (k := k) (w044936 hp0) (hk' v)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_div] at key
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have w258551 : log ((6 * p : ℕ) : ℝ) = log 6 + log p := by
    push_cast
    exact Real.log_mul (by norm_num) (by positivity)
  have w911673 : log 6 ≤ 2 * log 3 := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have w457592 : log 3456 ≤ 8 * log 3 := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  rw [w258551] at hM
  unfold w647290
  rw [w465394, add_mul]
  have hsplit : ∀ a b c d e D : ℝ,
      (a + b + c / 3 + d / 2 + e / 24) / D = a / D + b / D + c / D / 3 + d / D / 2 + e / D / 24 := by
    intros; ring
  have w036682 := div_le_div_of_nonneg_right key hd.le
  rw [hsplit] at w036682
  linarith

end w439130.v262029.v131027
