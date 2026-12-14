module
public import P.M53530
public import P.M74666

@[expose] public section

namespace w387988

open w351061 w560260 IsDedekindDomain NumberField Real Module
open scoped Classical

private theorem w603808 {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F)
    (p : ℕ)
    (hp : 13 ≤ p) (x y : F) (L : Type) [Field L] [NumberField L] [Algebra F L] (r : Fin 2 → L)
    (hr : ∀ i, r i ≠ 0) (hx : algebraMap F L x = r 0 + r 1) (hy : algebraMap F L y = r 0 * r 1)
    (hloc : ∀ (P : HeightOneSpectrum (𝓞 L)) (i : Fin 2),
        (0 ≤ w698702 P (algebraMap F L (w420111 W)) → w698702 P (r i) ≤ 12 * (p - 1) * w698702 P (6 : L)) ∧
        (w698702 P (algebraMap F L (w420111 W)) < 0 →
          w698702 P (r i) ≤ (p - 1) * w698702 P (algebraMap F L (w420111 W)) ∨
          p * w698702 P (r i) = -(p - 1) * w698702 P (algebraMap F L (w420111 W))))
    (h1 : ∀ w : HeightOneSpectrum (𝓞 F), 1 < w.valuation F (w420111 W) → w.valuation F (p : F) = 1 →
      ¬ (w.valuation F x < 1 ∧ w.valuation F y < 1))
    (h2 : ∀ w : HeightOneSpectrum (𝓞 F), 1 < w.valuation F (w420111 W) → w.valuation F (p : F) < 1 →
      -((p : ℤ) ^ 2 - 1) * w698702 w (w420111 W) ≤ 12 * w698702 w (p : F) ∨
        ¬ (w.valuation F x < 1 ∧ w.valuation F y < 1))
    (w : HeightOneSpectrum (𝓞 F)) :
    w698702 w y + ((p : ℤ) - 2) * max 0 (-w698702 w (w420111 W)) ≤
      24 * p * w698702 w ((6 : ℕ) : F) + w698702 w (p : F) := by
  obtain ⟨P, e, he, w106157⟩ := w069520 (L := L) w
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, map_zero] at hy
    exact mul_ne_zero (hr 0) (hr 1) hy.symm
  have hpz : (13 : ℤ) ≤ p := by exact_mod_cast hp
  have w134867 : (0 : ℤ) < e := by exact_mod_cast he
  have w911673 : 0 ≤ w698702 w ((6 : ℕ) : F) := w092171 w 6
  have hpo : 0 ≤ w698702 w (p : F) := w092171 w p
  set O := w698702 w (w420111 W) with hO
  set a := w698702 P (r 0) with ha
  set b := w698702 P (r 1) with hb
  have hab : (e : ℤ) * w698702 w y = a + b := by
    rw [← (w106157 y).2, hy, w241310 P (hr 0) (hr 1)]
  have w044308 : w698702 P (algebraMap F L (w420111 W)) = e * O := (w106157 _).2
  have w341284 : w698702 P (6 : L) = e * w698702 w ((6 : ℕ) : F) := by
    rw [← (w106157 _).2, map_natCast]
    norm_num
  rcases le_or_gt 0 O with w121756 | w121756
  · have hj0 : 0 ≤ w698702 P (algebraMap F L (w420111 W)) := by rw [w044308]; positivity
    have ha' := (hloc P 0).1 hj0
    have hb' := (hloc P 1).1 hj0
    rw [w341284, ← ha] at ha'
    rw [w341284, ← hb] at hb'
    have hm : max 0 (-O) = 0 := max_eq_left (by linarith)
    rw [hm, mul_zero, add_zero]
    have key : (e : ℤ) * w698702 w y ≤ e * (24 * (p - 1) * w698702 w ((6 : ℕ) : F)) := by
      rw [hab]; nlinarith
    have := le_of_mul_le_mul_left key w134867
    nlinarith
  · have w064105 : w698702 P (algebraMap F L (w420111 W)) < 0 := by
      rw [w044308]; exact mul_neg_of_pos_of_neg w134867 w121756
    have ha' := (hloc P 0).2 w064105
    have hb' := (hloc P 1).2 w064105
    rw [w044308, ← ha] at ha'
    rw [w044308, ← hb] at hb'
    set E := (e : ℤ) * O with hE
    have hm : max 0 (-O) = -O := max_eq_right (by linarith)
    rw [hm]
    have w578394 : (e : ℤ) * O < 0 := mul_neg_of_pos_of_neg w134867 w121756
    have w740289 : (p * a = -(p - 1) * (e * O) ∧ p * b = -(p - 1) * (e * O)) →
        w.valuation F x < 1 ∧ w.valuation F y < 1 := by
      rintro ⟨h0, w860464⟩
      have hpa : 0 < a := by nlinarith
      have hpb : 0 < b := by nlinarith
      have v0 := (w714523 P (hr 0)).1 hpa
      have v1 := (w714523 P (hr 1)).1 hpb
      refine ⟨?_, ?_⟩
      · have hxv : P.valuation L (algebraMap F L x) < 1 := by
          rw [hx]; exact Valuation.map_add_lt _ v0 v1
        rw [(w106157 x).1] at hxv
        exact (pow_lt_one_iff he.ne').mp hxv
      · have : 0 < w698702 w y := by
          have : 0 < (e : ℤ) * w698702 w y := by rw [hab]; linarith
          exact pos_of_mul_pos_right this w134867.le
        exact (w714523 w hy0).1 this
    have w173450 : 1 < w.valuation F (w420111 W) := (w356466 w _).1 w121756
    have canon : ¬ (p * a = -(p - 1) * (e * O) ∧ p * b = -(p - 1) * (e * O)) →
        w698702 w y + (p - 2) * -O ≤ 24 * p * w698702 w ((6 : ℕ) : F) + w698702 w (p : F) := by
      intro hnot
      have key : (p : ℤ) * (e * w698702 w y) ≤ p * ((p - 2) * (e * O)) := by
        rw [hab]
        have hp0 : (0 : ℤ) ≤ p := by linarith
        rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb'
        · have s : a + b ≤ (p - 2) * E := by nlinarith
          exact mul_le_mul_of_nonneg_left s hp0
        · nlinarith [mul_le_mul_of_nonneg_left ha' hp0]
        · nlinarith [mul_le_mul_of_nonneg_left hb' hp0]
        · exact absurd ⟨ha', hb'⟩ hnot
      have w475049 := le_of_mul_le_mul_left key (by linarith)
      have w303567 : (e : ℤ) * w698702 w y ≤ e * ((p - 2) * O) := by linarith
      have := le_of_mul_le_mul_left w303567 w134867
      nlinarith
    rcases (w431697 w p).lt_or_eq with w573381 | w573381
    · rcases h2 w w173450 w573381 with w472461 | hnc
      ·
        have w488808 : a ≤ -(e * O) := by
          rcases ha' with ha' | ha'
          · nlinarith
          · nlinarith
        have w091031 : b ≤ -(e * O) := by
          rcases hb' with hb' | hb'
          · nlinarith
          · nlinarith
        have w303567 : (e : ℤ) * w698702 w y ≤ e * (-2 * O) := by rw [hab]; linarith
        have w824431 := le_of_mul_le_mul_left w303567 w134867
        have w353047 : 12 * ((p : ℤ) * -O) ≤ 12 * w698702 w (p : F) := by nlinarith
        nlinarith
      · exact canon (fun h => hnc (w740289 h))
    · exact canon (fun h => h1 w w173450 w573381 (w740289 h))
private theorem w675677 {F : Type} [Field F] (p : ℕ) (j x y : F)
    (hy : y ≠ 0)
    (φ : F →+* ℂ)
    (h3 : ∀ r : ℂ, r ^ 2 - φ x * r + φ y = 0 → -log (max 1 ‖φ j‖) - 24 * log p - 1000 ≤ log ‖r‖)
    (h4 : log (max 1 ‖φ j‖) ≤ 8 * log p ^ 20 ∨ ∃ r : ℂ, r ^ 2 - φ x * r + φ y = 0 ∧
      ((p : ℝ) - 1) * (log (max 1 ‖φ j‖) - 10) ≤ log ‖r‖ + 20 * log p) :
    ((p : ℝ) - 2) * log (max 1 ‖φ j‖) - (8 * p * log p ^ 20 + 10 * p + 48 * log p + 2000) ≤
      log ‖φ y‖ := by
  have w513829 : 0 ≤ log (max 1 ‖φ j‖) := Real.log_nonneg (le_max_left _ _)
  have hL : 0 ≤ log (p : ℝ) := Real.log_natCast_nonneg p
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hB : 0 ≤ 8 * (p : ℝ) * log p ^ 20 := by positivity
  have w162481 : φ y ≠ 0 := (map_ne_zero φ).2 hy
  have split : ∀ s : ℂ, s ^ 2 - φ x * s + φ y = 0 →
      log ‖φ y‖ = log ‖s‖ + log ‖φ x - s‖ ∧ (φ x - s) ^ 2 - φ x * (φ x - s) + φ y = 0 := by
    intro s hs
    have e1 : φ y = s * (φ x - s) := by linear_combination hs
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [zero_mul] at e1
      exact w162481 e1
    have hs1 : φ x - s ≠ 0 := by
      intro h
      rw [h, mul_zero] at e1
      exact w162481 e1
    refine ⟨?_, by linear_combination hs⟩
    rw [e1, norm_mul, Real.log_mul (norm_ne_zero_iff.2 hs0) (norm_ne_zero_iff.2 hs1)]
  rcases h4 with w740289 | ⟨s, hs, w619423⟩
  · obtain ⟨s, hs⟩ : ∃ s : ℂ, s ^ 2 - φ x * s + φ y = 0 := by
      obtain ⟨d, hd⟩ := IsAlgClosed.exists_eq_mul_self (discrim (1 : ℂ) (-φ x) (φ y))
      obtain ⟨s, hs⟩ := exists_quadratic_eq_zero (one_ne_zero) ⟨d, hd⟩
      exact ⟨s, by linear_combination hs⟩
    obtain ⟨e, hs'⟩ := split s hs
    have a1 := h3 s hs
    have a2 := h3 _ hs'
    have : (p : ℝ) * log (max 1 ‖φ j‖) ≤ p * (8 * log p ^ 20) :=
      mul_le_mul_of_nonneg_left w740289 hp0
    nlinarith
  · obtain ⟨e, hs'⟩ := split s hs
    have a2 := h3 _ hs'
    nlinarith

private theorem w189385 {t : ℝ} (ht : 0 ≤ t) : log (max 1 t) = log⁺ t := by
  rcases le_total t 1 with h | h
  · rw [max_eq_left h, Real.log_one, Real.posLog, max_eq_left (Real.log_nonpos ht h)]
  · rw [max_eq_right h, Real.posLog, max_eq_right (Real.log_nonneg h)]

private theorem w646200 {F : Type} [Field F] (v : InfinitePlace F)
    (n : ℕ) :
    v (n : F) = n := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]

private theorem w250125 {F : Type} [Field F] [NumberField F] {n : ℕ} (hn : n ≠ 0) :
    ∑ᶠ w : HeightOneSpectrum (𝓞 F), (w698702 w (n : F) : ℝ) * log (Ideal.absNorm w.asIdeal) =
      finrank ℚ F * log n := by
  rw [← w157120 (by exact_mod_cast hn : (n : F) ≠ 0)]
  simp_rw [w646200]
  rw [← Finset.sum_mul, w039085]

private theorem w064752 {F : Type} [Field F] [NumberField F] (j y : F) (hy : y ≠ 0)
    (c' k : ℤ)
    (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) (B : ℝ)
    (hfin : ∀ w : HeightOneSpectrum (𝓞 F),
      w698702 w y + c' * max 0 (-w698702 w j) ≤ k * w698702 w (m : F) + w698702 w (n : F))
    (hinf : ∀ v : InfinitePlace F, (c' : ℝ) * log⁺ (v j) - B ≤ log (v y)) :
    (c' : ℝ) * Height.logHeight₁ j ≤ finrank ℚ F * (B + k * log m + log n) := by
  have w595136 : ∀ w : HeightOneSpectrum (𝓞 F), 0 ≤ log (Ideal.absNorm w.asIdeal : ℝ) :=
    fun w => Real.log_natCast_nonneg _
  have fin := (((w885881 y).union (w885881 j)).union
    ((w885881 (m : F)).union (w885881 (n : F))))
  set S := fin.toFinset with hS
  have out : ∀ (z : F) (w : HeightOneSpectrum (𝓞 F)), z = y ∨ z = j ∨ z = (m : F) ∨ z = (n : F) →
      w ∉ S → w698702 w z = 0 := by
    intro z w hz hw
    by_contra h
    apply hw
    rw [hS, Set.Finite.mem_toFinset]
    rcases hz with rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have toS : ∀ f : HeightOneSpectrum (𝓞 F) → ℝ, (∀ w ∉ S, f w = 0) → ∑ᶠ w, f w = ∑ w ∈ S, f w := by
    intro f hf
    apply finsum_eq_sum_of_support_subset
    intro w hw
    by_contra h
    exact hw (hf w h)
  have w445233 := w157120 hy
  rw [toS _ (fun w hw => by rw [out y w (Or.inl rfl) hw]; simp)] at w445233
  have em := w250125 (F := F) hm
  rw [toS _ (fun w hw => by rw [out _ w (Or.inr (Or.inr (Or.inl rfl))) hw]; simp)] at em
  have en := w250125 (F := F) hn
  rw [toS _ (fun w hw => by rw [out _ w (Or.inr (Or.inr (Or.inr rfl))) hw]; simp)] at en
  have w766643 := w092599 j
  rw [toS _ (fun w hw => by rw [out j w (Or.inr (Or.inl rfl)) hw]; simp)] at w766643
  have hsum : ∑ w ∈ S, ((w698702 w y + c' * max 0 (-w698702 w j) : ℤ) : ℝ) *
        log (Ideal.absNorm w.asIdeal : ℝ) ≤
      ∑ w ∈ S, ((k * w698702 w (m : F) + w698702 w (n : F) : ℤ) : ℝ) *
        log (Ideal.absNorm w.asIdeal : ℝ) :=
    Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hfin w) (w595136 w)
  have l1 : ∑ w ∈ S, ((w698702 w y + c' * max 0 (-w698702 w j) : ℤ) : ℝ) *
      log (Ideal.absNorm w.asIdeal : ℝ) =
      ∑ w ∈ S, (w698702 w y : ℝ) * log (Ideal.absNorm w.asIdeal : ℝ) +
        (c' : ℝ) * ∑ w ∈ S, ((max 0 (-w698702 w j) : ℤ) : ℝ) * log (Ideal.absNorm w.asIdeal : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    push_cast
    ring
  have r1 : ∑ w ∈ S, ((k * w698702 w (m : F) + w698702 w (n : F) : ℤ) : ℝ) *
      log (Ideal.absNorm w.asIdeal : ℝ) =
      (k : ℝ) * ∑ w ∈ S, (w698702 w (m : F) : ℝ) * log (Ideal.absNorm w.asIdeal : ℝ) +
        ∑ w ∈ S, (w698702 w (n : F) : ℝ) * log (Ideal.absNorm w.asIdeal : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    push_cast
    ring
  have w752375 : ∑ v : InfinitePlace F, (v.mult : ℝ) * ((c' : ℝ) * log⁺ (v j) - B) ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * log (v y) :=
    Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hinf v) (Nat.cast_nonneg _)
  have w079641 : ∑ v : InfinitePlace F, (v.mult : ℝ) * ((c' : ℝ) * log⁺ (v j) - B) =
      (c' : ℝ) * ∑ v : InfinitePlace F, (v.mult : ℝ) * log⁺ (v j) - B * finrank ℚ F := by
    rw [← w039085, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  rw [l1, r1, em, en] at hsum
  rw [w079641] at w752375
  rw [w766643, mul_add]
  have eq : (k : ℝ) * (finrank ℚ F * log m) + finrank ℚ F * log n + B * finrank ℚ F =
      finrank ℚ F * (B + k * log m + log n) := by ring
  linarith

private theorem w188019 {P L : ℝ} (hP : 100 ≤ P) (hL : 100 ≤ L) (hLP : L ≤ P) :
    8 * P * L ^ 20 + 10 * P + 48 * L + 2000 + 24 * P * log 6 + L ≤ (P - 2) * L ^ 21 := by
  have ht : 100 ≤ L ^ 20 := le_trans hL (le_self_pow₀ (by linarith) (by norm_num))
  have w137266 : log 6 ≤ 5 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6)
    linarith
  have f1 : P * log 6 ≤ P * 5 := mul_le_mul_of_nonneg_left w137266 (by linarith)
  have f2 : P * 100 ≤ P * L ^ 20 := mul_le_mul_of_nonneg_left ht (by linarith)
  have w207706 : (P - 2) * 100 * L ^ 20 ≤ (P - 2) * L * L ^ 20 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL (by linarith)) (by positivity)
  have w816711 : 0 ≤ L ^ 20 * (90 * P - 200) := mul_nonneg (by positivity) (by linarith)
  have w240154 : L ^ 21 = L * L ^ 20 := by ring
  rw [w240154]
  nlinarith

private def w663078 (k : ℕ) : ℕ := 2 ^ 2 ^ k

private theorem w382733 : w336002 = w663078 160 := rfl

private theorem w778818 (k : ℕ) (hk : 8 ≤ k) : 2 ^ 200 ≤ w663078 k :=
  Nat.pow_le_pow_right (by norm_num)
    (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk))

private theorem w050556 {p : ℕ} (hp : w336002 ≤ p) :
    2 ^ 200 ≤ p ∧ (100 : ℝ) ≤ log p := by
  have h0 : 2 ^ 200 ≤ w336002 :=
    w382733 ▸ w778818 160 (by norm_num)
  have h1 : 2 ^ 200 ≤ p := le_trans h0 hp
  refine ⟨h1, ?_⟩
  have h2 : (2 : ℝ) ^ 200 ≤ p := by exact_mod_cast h1
  have h3 : Real.exp 100 ≤ 2 ^ 200 := by
    have e : Real.exp 100 = Real.exp 1 ^ 100 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    calc Real.exp 1 ^ 100 ≤ (3 : ℝ) ^ 100 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) 100
      _ ≤ 2 ^ 200 := by norm_num
  calc (100 : ℝ) = log (Real.exp 100) := (Real.log_exp 100).symm
    _ ≤ log p := Real.log_le_log (Real.exp_pos 100) (h3.trans h2)

theorem w495248 : w801446 := by
  intro hloc F _ _ W p T x y hΔ hp hpc w063764 hxy h1 h2 h3 h4
  obtain ⟨w164283, hL⟩ := w050556 hpc
  have w692786 : 13 ≤ p := le_trans (by norm_num) w164283
  have hP : (100 : ℝ) ≤ p := by
    have : (100 : ℕ) ≤ p := le_trans (by norm_num) w164283
    exact_mod_cast this
  refine w874910 W p T x y hΔ hp (by omega) w063764.1 hxy hloc _ ?_
  intro L _ _ _ r hr hx hy hlr
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, map_zero] at hy
    exact mul_ne_zero (hr 0) (hr 1) hy.symm
  have key := w064752 (w420111 W) y hy0 ((p : ℤ) - 2) (24 * p) 6 p (by norm_num)
    hp.ne_zero (8 * p * log p ^ 20 + 10 * p + 48 * log p + 2000)
    (fun w => w603808 W p w692786 x y L r hr hx hy hlr h1 h2 w)
    (fun v => by
      have := w675677 p (w420111 W) x y hy0 v.embedding (h3 v.embedding) (h4 v.embedding)
      rw [w189385 (norm_nonneg _), InfinitePlace.norm_embedding_eq,
        InfinitePlace.norm_embedding_eq] at this
      push_cast
      exact this)
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hLP : log (p : ℝ) ≤ p := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < p)
    linarith
  have num := w188019 hP hL hLP
  unfold ht
  rw [div_le_iff₀ hd]
  push_cast at key
  have hc : (0 : ℝ) < p - 2 := by linarith
  have : ((p : ℝ) - 2) * Height.logHeight₁ (w420111 W) ≤
      ((p : ℝ) - 2) * (log p ^ 21 * finrank ℚ F) := by
    nlinarith
  exact le_of_mul_le_mul_left this hc

end w387988
