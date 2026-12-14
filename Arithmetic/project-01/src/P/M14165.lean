import P.M52151
import P.M66174

namespace w595962.v274497

open w242173.K w123946 Matrix w807688 NumberField Height Module w544855 v240081 w439130.w611278.v274497
open scoped Polynomial AlgebraicGeometry

namespace w411038

theorem w886777 {c : w340002} {n : ℕ} (h : w230632 c n) (a : ℕ) : w230632 c (a * n) := by
  obtain ⟨c', hc', e⟩ := h
  exact ⟨a * c', (isIntegral_natCast a).mul hc', by rw [Nat.cast_mul, ← e]; ring⟩

theorem w317038 [Algebra w340002 ℂ] {W ι : Type} [Add W] [Fintype ι] {p : W → ι → ℂ} {n : ℕ}
    (h : w822559 p n) (k : ℕ) : w822559 p (n * k) := by
  obtain ⟨S, T, hS, hT, h⟩ := h
  refine ⟨S, fun t a => k * T t a, hS, fun t a => (isIntegral_natCast k).mul (hT t a), fun b c => ?_⟩
  obtain ⟨y, h1, h2⟩ := h b c
  refine ⟨y, h1, fun t => ?_⟩
  rw [Nat.cast_mul, mul_comm (n : ℂ), mul_assoc, h2 t, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_natCast, mul_assoc]

theorem w446614 [Algebra w340002 ℂ] {W ι : Type} {G : ℕ} {p : W → ι → ℂ} {f : Option (Fin G) → ι}
    {L : w870640} {δ n : ℕ} {u₀ : Fin G → ℤ} {l : ι → MvPolynomial (Fin G) w340002}
    {Φ : ι → (MvPolynomial (Fin G) w340002)[X]}
    (h : w439130.w611278.v274497.w161533 p f L δ n u₀ l Φ) (a : ℕ) :
    w439130.w611278.v274497.w161533 p f L δ (a * n) u₀ l Φ := by
  intro i
  obtain ⟨⟨w097175, de, w132972, le, r, s, q, hrs, e, w269440⟩, ev⟩ := h i
  exact ⟨⟨w097175, de, w132972, w886777 le a, r, s, q, hrs, e, w886777 w269440 a⟩, ev⟩

theorem w030701 {G M c : ℕ} (c₀ : 0 < c) (h : c * 4 = M) {Ω : Matrix (Fin G) (Fin G) ℂ} (w976298 : Ω.IsSymm)
    (b : w529675 (Fin G) 4) : v779970 4 Ω 0 b = w071700 M Ω (w064460.w730065 c₀ h b) := by
  simp [w071700, v779970, v761929, w064460.w165978, sym, w722466 w976298, w561525.w287139]

theorem w002451 (G : ℕ) : Fintype.card (w529675 (Fin G) 4) = 16 ^ G := by
  simp [Fintype.card_prod, ← mul_pow]

theorem w374898 (hC : v462320) {L : w870640} [NumberField L] {κ : Type} [Finite κ] (y : κ → L) :
    ∃ d : L, d ≠ 0 ∧ ∀ i, IsIntegral ℤ (d * y i) ∧ house (d * y i) ≤ Real.exp (2 * logHeight y) := by
  have := Fintype.ofFinite κ
  by_cases hy : y = 0
  · refine ⟨1, one_ne_zero, fun i => ?_⟩
    simp only [hy, Pi.zero_apply, mul_zero]
    exact ⟨isIntegral_zero, by simp [house]⟩
  · exact (hC L κ y).1 hy

theorem w998045 [Algebra w340002 ℂ] (hA : v105724) (hC : v462320) {G M : ℕ} {L : w870640} [NumberField L]
    (z : w644027 G M L) (hz : z.i = v929462 L) (hM : 4 ∣ M) (M₀ : M ≠ 0) :
    ∃ m : ℕ, m ≠ 0 ∧ Real.log m ≤ 16 ^ G * (finrank ℚ L * (2 * logHeight z.y)) ∧
      w822559 (w632358 z.Ω) (4 ^ G * m ^ 2) := by
  obtain ⟨c, rfl⟩ := hM
  have c₀ : 0 < c := Nat.pos_of_ne_zero fun h => M₀ (by rw [h])
  have e : c * 4 = 4 * c := mul_comm _ _
  obtain ⟨d, d₀, hd⟩ := w374898 hC z.y
  let y : w529675 (Fin G) 4 → L := fun b => d * z.y (w064460.w730065 c₀ e b)
  have hy : ∀ b, IsIntegral ℤ (y b) ∧ house (y b) ≤ Real.exp (2 * logHeight z.y) := fun b => hd _
  obtain ⟨m, m₀, hm, w157548⟩ := (hC L _ y).2 _ (by have := logHeight_nonneg z.y; positivity) hy
  refine ⟨m, m₀, by rw [w002451] at hm; exact_mod_cast hm, hA G z.Ω (fun b => (y b : w340002)) m z.w499241 ?_ fun b =>
    ⟨by simpa using (hy b).1.algebraMap (B := w340002), fun h => w157548 b fun h' => h (by simp [h'])⟩⟩
  obtain ⟨κ, w568087, hκ⟩ := z.w799957
  refine ⟨κ / z.i d, div_ne_zero w568087 ((map_ne_zero z.i).2 d₀), funext fun b => ?_⟩
  rw [w030701 c₀ e z.w499241.1, hκ]
  have : z.i d ≠ 0 := (map_ne_zero z.i).2 d₀
  simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, y]
  rw [hz] at this ⊢
  simp only [v929462, RingHom.comp_apply, IntermediateField.algebraMap_apply, IntermediateField.coe_mul,
    map_mul] at this ⊢
  field_simp

theorem w171332 {L : w870640} {G δ : ℕ} (d : L) (v : (Fin δ → Option (Option (Fin G))) → L) :
    v748800 (fun m => d * v m) = .C (.C (d : w340002)) * v748800 v := by
  simp only [v748800, Finset.mul_sum, IntermediateField.coe_mul, map_mul, mul_assoc]

theorem w372625 {L : w870640} {G δ : ℕ} {d : L} (d₀ : d ≠ 0)
    {v : (Fin δ → Option (Option (Fin G))) → L}
    (h : v006994 (v748800 v)) : v006994 (v748800 fun m => d * v m) := by
  have c₀ : (MvPolynomial.C (d : w340002) : MvPolynomial (Fin G) w340002) ≠ 0 := by simpa using d₀
  rw [w171332]
  refine ⟨by rw [Polynomial.natDegree_C_mul c₀]; exact h.1, ?_⟩
  rw [Polynomial.map_mul, Polynomial.map_C]
  refine Polynomial.Separable.unit_mul (Polynomial.isUnit_C.2 (Ne.isUnit ?_)) h.2
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 c₀

theorem w610788 [Algebra w340002 ℂ] (hC : v462320) (hR : w920012) (hM : w866591) {G M : ℕ}
    {L : w870640} [NumberField L] (z : w644027 G M L) (hz : z.i = v929462 L) (M₀ : M ≠ 0)
    (hdvd : 4 * (w100696 G 4).factorial ∣ M) {f : Option (Fin G) → w529675 (Fin G) 4} (hf : w026923 z.Ω f)
    {D : ℕ}
    (hD : finrank ℚ L ≤ D) : ∃ k : ℕ, k ≠ 0 ∧
      Real.log k ≤ ((G + w100696 G 4 + 16 ^ G + D : ℕ) + 2 : ℝ) ^ 9 *
        (1 + 2 * ((G + 2 : ℝ) ^ w100696 G 4 *
          ((G + 2 : ℝ) ^ w100696 G 4 * D + w100696 G 4 * logHeight z.y))) ∧
      ∃ u₀ l Φ, w439130.w611278.v274497.w161533 (w632358 z.Ω) f L (w100696 G 4) k u₀ l Φ := by
  set δ := w100696 G 4
  set A : ℝ := (G + 2 : ℝ) ^ δ
  set H : ℝ := 2 * (A * (A * D + δ * logHeight z.y))
  have h₀ := logHeight_nonneg z.y
  have A₀ : 0 ≤ A := by positivity
  have w573381 : ∀ i, ∃ v : (Fin δ → Option (Option (Fin G))) → L, v006994 (v748800 v) ∧
      (∀ m, IsIntegral ℤ (v m) ∧ house (v m) ≤ Real.exp H) ∧ ∀ b, w632358 z.Ω b (f none) ≠ 0 →
        (v748800 v).eval₂ (MvPolynomial.aeval (v456095 (w632358 z.Ω) f b)).toRingHom
          (v455516 (w632358 z.Ω) f b i) = 0 := by
    intro i
    obtain ⟨v, sep, ht, ev⟩ := hR G M L z hz M₀ hdvd f i hf
    have v₀ : v ≠ 0 := by
      rintro rfl
      simp [v748800, v006994] at sep
    obtain ⟨d, d₀, hd⟩ := (hC L _ v).1 v₀
    refine ⟨fun m => d * v m, w372625 d₀ sep, fun m => ⟨(hd m).1, (hd m).2.trans ?_⟩, fun b hb => ?_⟩
    · have hF : (finrank ℚ L : ℝ) ≤ D := by exact_mod_cast hD
      simp only [H]
      gcongr
      calc logHeight v ≤ A * (A * finrank ℚ L + δ * logHeight z.y) := ht
        _ ≤ A * (A * D + δ * logHeight z.y) := by gcongr
    · rw [w171332, Polynomial.eval₂_mul, ev b hb, mul_zero]
  choose v w573381 using w573381
  obtain ⟨u₀, k, k₀, hk, heq⟩ := hM L (w529675 (Fin G) 4) G δ (G + δ + 16 ^ G + D) H v
    (by rw [w002451]; linarith) (by positivity) fun i => ⟨(w573381 i).1, (w573381 i).2.1⟩
  refine ⟨k, k₀, by exact_mod_cast hk, u₀, fun i => (v748800 (v i)).leadingCoeff,
    fun i => (v748800 (v i)).integralNormalization, fun i => ⟨heq i, fun b hb => ?_⟩⟩
  rw [show MvPolynomial.aeval (v456095 (w632358 z.Ω) f b) (v748800 (v i)).leadingCoeff =
      (MvPolynomial.aeval (v456095 (w632358 z.Ω) f b)).toRingHom (v748800 (v i)).leadingCoeff from rfl,
    Polynomial.integralNormalization_eval₂_leadingCoeff_mul (w573381 i).1.1, (w573381 i).2.2 b hb, mul_zero]

theorem w347564 {G D δ : ℕ} {F h lm w265582 : ℝ} (hF : F ≤ D) (hF0 : 0 ≤ F) (h₀ : 0 ≤ h)
    (hm : lm ≤ 16 ^ G * (F * (2 * h)))
    (hk : w265582 ≤ ((G + δ + 16 ^ G + D : ℕ) + 2 : ℝ) ^ 9 *
      (1 + 2 * ((G + 2 : ℝ) ^ δ * ((G + 2 : ℝ) ^ δ * D + δ * h)))) :
    G * Real.log 4 + 2 * lm + w265582 ≤
      ((G + δ + 16 ^ G + D : ℕ) + 2 : ℝ) ^ (2 * (G + δ + 16 ^ G + D) + 14) * (1 + h) := by
  set t := G + δ + 16 ^ G + D with ht
  set T : ℝ := (t : ℝ) + 2 with hT
  have w568198 : (t : ℝ) ≤ T := by linarith
  have w074002 : 2 ≤ T := by have : (0 : ℝ) ≤ t := t.cast_nonneg; linarith
  have w744651 : 0 ≤ T := by linarith
  have w112793 : (G : ℝ) ≤ t := by exact_mod_cast (le_add_right (le_add_right (le_add_right le_rfl)) : G ≤ t)
  have hG : (G : ℝ) ≤ T := w112793.trans w568198
  have hD : (D : ℝ) ≤ T := le_trans (by exact_mod_cast (le_add_left le_rfl : D ≤ t)) w568198
  have w939792 : δ ≤ t := le_add_right (le_add_right (le_add_left le_rfl))
  have hδ : (δ : ℝ) ≤ T := le_trans (by exact_mod_cast w939792) w568198
  have w306891 : (16 : ℝ) ^ G ≤ T := le_trans (by exact_mod_cast (le_add_right (le_add_left le_rfl) : 16 ^ G ≤ t)) w568198
  have w276988 : 4 ≤ T ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) w074002 2
    norm_num at this
    exact this
  set X : ℝ := 1 + h with hX
  have w778853 : 1 ≤ X := by linarith
  set P : ℝ := T ^ t with hP
  have w047994 : 1 ≤ P := one_le_pow₀ (by linarith)
  have w260135 : 1 ≤ P ^ 2 := one_le_pow₀ w047994
  have hA : (G + 2 : ℝ) ^ δ ≤ P :=
    (pow_le_pow_left₀ (by positivity) (by linarith) δ).trans (pow_le_pow_right₀ (by linarith) w939792)
  have w671926 : 0 ≤ (G + 2 : ℝ) ^ δ := by positivity
  have w109557 : (0 : ℝ) ≤ D := D.cast_nonneg
  have w660186 : (G + 2 : ℝ) ^ δ * D + δ * h ≤ P * T * X := by
    have e1 : (G + 2 : ℝ) ^ δ * D ≤ P * T := mul_le_mul hA hD w109557 (by linarith)
    have e2 : (δ : ℝ) * h ≤ P * T * h := by
      have : (δ : ℝ) ≤ P * T := hδ.trans (le_mul_of_one_le_left w744651 w047994)
      exact mul_le_mul_of_nonneg_right this h₀
    have w694113 : P * T * X = P * T + P * T * h := by rw [hX]; ring
    linarith
  have hH : 1 + 2 * ((G + 2 : ℝ) ^ δ * ((G + 2 : ℝ) ^ δ * D + δ * h)) ≤ T ^ 3 * P ^ 2 * X := by
    have e1 : (G + 2 : ℝ) ^ δ * ((G + 2 : ℝ) ^ δ * D + δ * h) ≤ P * (P * T * X) :=
      mul_le_mul hA w660186 (by positivity) (by linarith)
    have e2 : (1 : ℝ) ≤ P ^ 2 * (T * X) := by
      have : (1 : ℝ) ≤ T * X := by
        have := mul_le_mul w074002 w778853 zero_le_one w744651
        linarith
      have := mul_le_mul w260135 this zero_le_one (by positivity)
      linarith
    have w694113 : 3 * T ≤ T ^ 3 := by
      have := mul_le_mul_of_nonneg_left w276988 w744651
      have e : T ^ 3 = T * T ^ 2 := by ring
      linarith
    have w033666 := mul_le_mul_of_nonneg_right w694113 (by positivity : (0 : ℝ) ≤ P ^ 2 * X)
    have w574061 : P * (P * T * X) = P ^ 2 * (T * X) := by ring
    have w727708 : 3 * T * (P ^ 2 * X) = 3 * (P ^ 2 * (T * X)) := by ring
    have w586233 : T ^ 3 * (P ^ 2 * X) = T ^ 3 * P ^ 2 * X := by ring
    linarith
  have hlk : w265582 ≤ T ^ 12 * P ^ 2 * X := by
    refine hk.trans ?_
    calc T ^ 9 * (1 + 2 * ((G + 2 : ℝ) ^ δ * ((G + 2 : ℝ) ^ δ * D + δ * h)))
        ≤ T ^ 9 * (T ^ 3 * P ^ 2 * X) := by gcongr
      _ = T ^ 12 * P ^ 2 * X := by ring
  have hlm : 2 * lm ≤ 4 * T ^ 2 * X := by
    have e1 : (16 : ℝ) ^ G * (F * (2 * h)) ≤ T * (T * (2 * h)) := by
      gcongr
      exact hF.trans hD
    have e2 : 4 * T ^ 2 * h ≤ 4 * T ^ 2 * X := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have w694113 : T * (T * (2 * h)) = 2 * T ^ 2 * h := by ring
    linarith
  have w040100 : G * Real.log 4 ≤ 3 * T ^ 2 * X := by
    have e1 : Real.log 4 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
    have e2 : (G : ℝ) * Real.log 4 ≤ T * 3 := mul_le_mul hG e1 (Real.log_nonneg (by norm_num)) w744651
    have w694113 : T ≤ T ^ 2 := by
      have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ T) w744651
      have e : T ^ 2 = T * T := by ring
      linarith
    have w033666 : 3 * T ^ 2 ≤ 3 * T ^ 2 * X := le_mul_of_one_le_right (by positivity) w778853
    linarith
  have key : 7 * T ^ 2 ≤ T ^ 12 * P ^ 2 := by
    have a2 : (7 : ℝ) ≤ T ^ 10 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) w074002 10)
    calc 7 * T ^ 2 ≤ T ^ 10 * T ^ 2 := mul_le_mul_of_nonneg_right a2 (by positivity)
      _ ≤ T ^ 10 * T ^ 2 * P ^ 2 := le_mul_of_one_le_right (by positivity) w260135
      _ = T ^ 12 * P ^ 2 := by ring
  have w747348 : 2 * (T ^ 12 * P ^ 2) ≤ T ^ 14 * P ^ 2 := by
    have := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ T ^ 2)
      (by positivity : (0 : ℝ) ≤ T ^ 12 * P ^ 2)
    have e : T ^ 14 * P ^ 2 = T ^ 2 * (T ^ 12 * P ^ 2) := by ring
    linarith
  have fin : T ^ (2 * t + 14) = T ^ 14 * P ^ 2 := by rw [pow_add, pow_mul', ← hP, mul_comm]
  rw [fin]
  have w456038 := mul_le_mul_of_nonneg_right key (by linarith : (0 : ℝ) ≤ X)
  have w475049 := mul_le_mul_of_nonneg_right w747348 (by linarith : (0 : ℝ) ≤ X)
  have e1 : 3 * T ^ 2 * X + 4 * T ^ 2 * X = 7 * T ^ 2 * X := by ring
  have e2 : 2 * (T ^ 12 * P ^ 2) * X = 2 * (T ^ 12 * P ^ 2 * X) := by ring
  linarith

end w411038

open w411038 in
theorem v796865 : v105724 → v462320 → w920012 → w866591 → v269328 := by
  intro hA hC hR hM _ G M L _ z hz M₀ hdvd f D hf hD
  obtain ⟨m, m₀, hm, w081924⟩ := w998045 hA hC z hz (dvd_trans (dvd_mul_right 4 _) hdvd) M₀
  obtain ⟨k, k₀, hk, u₀, l, Φ, heq⟩ := w610788 hC hR hM z hz M₀ hdvd hf hD
  refine ⟨4 ^ G * m ^ 2 * k, mul_ne_zero (mul_ne_zero (pow_ne_zero _ four_ne_zero) (pow_ne_zero _ m₀)) k₀, ?_,
    w317038 w081924 k, u₀, l, Φ, w446614 heq _⟩
  have e : Real.log ((4 ^ G * m ^ 2 * k : ℕ) : ℝ) = G * Real.log 4 + 2 * Real.log m + Real.log k := by
    push_cast
    rw [Real.log_mul (by positivity) (by exact_mod_cast k₀), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  have key := w347564 (δ := w100696 G 4) (by exact_mod_cast hD) (Nat.cast_nonneg _)
    (logHeight_nonneg z.y) hm hk
  rw [e, w470793]
  push_cast at key ⊢
  exact key

end w595962.v274497
