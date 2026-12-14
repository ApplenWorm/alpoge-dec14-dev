import P.M66992

section

noncomputable section
namespace w403962.w820376.w262670
open NumberField IsDedekindDomain

namespace w129381

section w262670
variable {L : Type} [Field L] [NumberField L]

theorem w431697 (w : w759676.w897378 L) (n : ℕ) : w.valuation L (n : L) ≤
    1 := by
  simpa using w.valuation_le_one (K := L) (n : 𝓞 L)

theorem w058162 (w : w759676.w897378 L) (n : ℕ) : w.valuation L (n : L) <
    1 ↔
    (n : 𝓞 L) ∈ w.asIdeal := by
  simpa using w.valuation_lt_one_iff_mem (K := L) (n : 𝓞 L)

theorem w597516 {w : w759676.w897378 L} {q m : ℕ} (hw : w759676.v367619 w q) (hm :
    Nat.Coprime q m) :
    (m : 𝓞 L) ∉ w.asIdeal := by
  intro h
  have hb := Nat.gcd_eq_gcd_ab q m
  rw [hm.gcd_eq_one] at hb
  have h1 : (1 : 𝓞 L) = (q : 𝓞 L) * ((q.gcdA m : ℤ) : 𝓞 L) + (m : 𝓞 L) *
      ((q.gcdB m : ℤ) : 𝓞 L) := by
    have := congrArg (Int.cast : ℤ → 𝓞 L) hb
    push_cast at this
    exact this
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
    (h1 ▸ w.asIdeal.add_mem (w.asIdeal.mul_mem_right _ hw.2) (w.asIdeal.mul_mem_right _ h)))

theorem w141057 {q : ℕ} (hq : q.Prime) : ∃ w : w759676.w897378 L, w759676.v367619 w
    q := by
  have hP : (Ideal.span {(q : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hq.ne_zero)).2 (Nat.prime_iff_prime_int.1 hq)
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := 𝓞 L)
      (Ideal.span {(q : ℤ)}) ⊥
    (by
      intro x hx
      simp only [Ideal.under, Ideal.mem_comap, Ideal.mem_bot] at hx
      have : x = 0 := by exact_mod_cast (FaithfulSMul.algebraMap_injective ℤ (𝓞 L))
                           (by simpa using hx)
      simp [this])
  have hmem : (q : 𝓞 L) ∈ Q := by
    have : (q : ℤ) ∈ Ideal.under ℤ Q := hQP ▸ Ideal.mem_span_singleton_self _
    simpa [Ideal.under, Ideal.mem_comap] using this
  refine ⟨⟨Q, hQ, ?_⟩, hq, hmem⟩
  intro h
  rw [h, Ideal.mem_bot] at hmem
  exact hq.ne_zero (by exact_mod_cast hmem)

theorem v456744 {w : w759676.w897378 L} {q : ℕ} (hw : w759676.v367619 w q) : 0 <
    w759676.w481559 w (q : L) := by
  have h1 : w.valuation L (q : L) < 1 := (w058162 w q).2 hw.2
  have h0 : w.valuation L (q : L) ≠ 0 := by simp [hw.1.ne_zero]
  rw [← WithZero.exp_log h0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h1
  simp only [w759676.w481559]
  linarith

theorem w522516 {w : w759676.w897378 L} {y : L} (h : w.valuation L y = 1) :
    w759676.w481559 w y = 0 := by
  simp [w759676.w481559, h]

theorem w866371 {w : w759676.w897378 L} {y : L} (h : w.valuation L y ≤ 1) : 0 ≤
    w759676.w481559 w y := by
  by_cases h0 : w.valuation L y = 0
  · simp [w759676.w481559, h0]
  rw [← WithZero.exp_log h0, ← WithZero.exp_zero, WithZero.exp_le_exp] at h
  simp only [w759676.w481559]
  linarith

theorem w590708 {w : w759676.w897378 L} {y : L} (h : w759676.w481559 w y < 0) :
    1 < w.valuation L y := by
  by_contra h'
  exact absurd (w866371 (not_lt.1 h')) (not_le.2 h)

theorem w875692 {w : w759676.w897378 L} {q : ℕ} {y : L} (hw : w759676.v367619 w q) (h :
    w.valuation L y ≤ 1) : 0 ≤
    w759676.w397832 w q y :=
  div_nonneg (by exact_mod_cast w866371 h) (by exact_mod_cast (v456744 hw).le)

theorem w892497 {w : w759676.w897378 L} {q : ℕ} {y : L} (h :
    w759676.w397832 w q y ≠ 0) :
    w.valuation L y ≠ 1 := by
  intro h1
  simp [w759676.w397832, w522516 h1] at h

theorem w667974 {a b : WithZero (Multiplicative ℤ)} (hb : b ≤ 1)
    (h : ∀ n : ℕ, a ≤ WithZero.exp (-(n : ℤ)) ↔ b ≤ WithZero.exp (-(n : ℤ))) (hab : a < b) :
        False := by
  have w055743 : b ≠ 0 := ne_bot_of_gt hab
  have w463900 : b.log ≤ 0 := by
    rw [← WithZero.exp_log w055743, ← WithZero.exp_zero, WithZero.exp_le_exp] at hb
    exact hb
  have ha : a ≤ WithZero.exp (b.log - 1) := by
    by_cases ha0 : a = 0
    · simp [ha0]
    rw [← WithZero.exp_log ha0, WithZero.exp_le_exp]
    rw [← WithZero.exp_log ha0, ← WithZero.exp_log w055743, WithZero.exp_lt_exp] at hab
    omega
  have hn := (h (1 - b.log).toNat).1 (by
    convert ha using 2
    omega)
  rw [← WithZero.exp_log w055743, WithZero.exp_le_exp] at hn
  simp only [WithZero.log_exp] at hn
  omega

variable (g : L ≃ₐ[ℚ] L)

def w075542 (w : w759676.w897378 L) : w759676.w897378 L :=
  HeightOneSpectrum.comap (RingOfIntegers.mapRingEquiv g.toRingEquiv : 𝓞 L →+* 𝓞 L)
    (RingOfIntegers.mapRingEquiv g.toRingEquiv).surjective w

theorem w319997 (w : w759676.w897378 L) (r : 𝓞 L) :
    (w075542 g w).intValuation r = w.intValuation
        (RingOfIntegers.mapRingEquiv g.toRingEquiv r) := by
  set e := RingOfIntegers.mapRingEquiv g.toRingEquiv
  have key : ∀ n : ℕ, r ∈ (w075542 g w).asIdeal ^ n ↔ e r ∈ w.asIdeal ^ n := by
    intro n
    have h1 : (w075542 g w).asIdeal = Ideal.map e.symm w.asIdeal := by
      rw [← Ideal.comap_symm, RingEquiv.symm_symm]
      rfl
    rw [h1, ← Ideal.map_pow, ← Ideal.comap_symm, RingEquiv.symm_symm, Ideal.mem_comap]
  have h : ∀ n : ℕ, (w075542 g w).intValuation r ≤ WithZero.exp (-(n : ℤ)) ↔
      w.intValuation (e r) ≤ WithZero.exp (-(n : ℤ)) := fun n => by
    rw [HeightOneSpectrum.intValuation_le_pow_iff_mem,
        HeightOneSpectrum.intValuation_le_pow_iff_mem, key]
  rcases lt_trichotomy ((w075542 g w).intValuation r) (w.intValuation (e r)) with hl | hl | hl
  · exact (w667974 (w.intValuation_le_one _) h hl).elim
  · exact hl
  · exact (w667974 ((w075542 g w).intValuation_le_one _) (fun n => (h n).symm) hl).elim

theorem w951868 (w : w759676.w897378 L) (y : L) : (w075542 g w).valuation L y =
    w.valuation L (g y) := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) y
  have hg : ∀ r : 𝓞 L, g (algebraMap (𝓞 L) L r) =
      algebraMap (𝓞 L) L (RingOfIntegers.mapRingEquiv g.toRingEquiv r) :=
    fun r => by
      change g.toRingEquiv (r : L) = _
      exact (RingOfIntegers.mapRingEquiv_apply _ r).symm
  rw [map_div₀, map_div₀, map_div₀, hg, hg, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, w319997, w319997]

theorem w583922 (w : w759676.w897378 L) (y : L) : w759676.w481559 (w075542 g w) y
    = w759676.w481559 w (g y) := by
  simp [w759676.w481559, w951868]

theorem w797699 (w : w759676.w897378 L) (q : ℕ) (y : L) : w759676.w397832
    (w075542 g w) q y = w759676.w397832 w q (g y) := by
  simp [w759676.w397832, w583922]

theorem w248767 {w : w759676.w897378 L} {q : ℕ} (hw : w759676.v367619 w q) :
    w759676.v367619 (w075542 g w) q := by
  refine ⟨hw.1, ?_⟩
  rw [← w058162, w951868, map_natCast]
  exact (w058162 w q).2 hw.2

section w098372
variable {F : Type} [Field F] [NumberField F]

theorem w171239 (τ : F →ₐ[ℚ] L) {w : w759676.w897378 L} {q : ℕ} (hw : w759676.v367619
    w q) :
    ∃ P : w759676.w897378 F, ∀ y : F, P.valuation F y < 1 ↔ w.valuation L (τ y) < 1 := by
  set f := RingOfIntegers.mapRingHom τ.toRingHom
  have hf : ∀ r : 𝓞 F, τ (algebraMap (𝓞 F) F r) = algebraMap (𝓞 L) L (f r) := fun r => by
    change τ.toRingHom (r : F) = _
    exact (RingOfIntegers.mapRingHom_apply _ r).symm
  have w713276 : w.asIdeal.comap f ≠ ⊥ := by
    intro h
    have hq : (q : 𝓞 F) ∈ w.asIdeal.comap f := by
      rw [Ideal.mem_comap, map_natCast]
      exact hw.2
    rw [h, Ideal.mem_bot] at hq
    exact hw.1.ne_zero (by exact_mod_cast hq)
  let P : w759676.w897378 F := ⟨w.asIdeal.comap f, Ideal.comap_isPrime f w.asIdeal, w713276⟩
  have aux : ∀ y : F, P.valuation F y ≤ 1 → (P.valuation F y < 1 ↔ w.valuation L (τ y) < 1) := by
    intro y hy
    obtain ⟨n, d, hnd⟩ := P.exists_primeCompl_mul_eq_of_integer (K := F) y hy
    have hd : P.valuation F (algebraMap (𝓞 F) F d) = 1 := (P.valuation_eq_one_iff_notMem).2 d.2
    have hd' : w.valuation L (algebraMap (𝓞 L) L (f d)) = 1 := (w.valuation_eq_one_iff_notMem).2 d.2
    have h1 : P.valuation F y = P.valuation F (algebraMap (𝓞 F) F n) := by
      rw [← hnd, map_mul, hd, mul_one]
    have h2 : w.valuation L (τ y) = w.valuation L (algebraMap (𝓞 L) L (f n)) := by
      rw [← hf, ← hnd, map_mul, map_mul, hf, hd', mul_one]
    rw [h1, h2, P.valuation_lt_one_iff_mem, w.valuation_lt_one_iff_mem]
    rfl
  refine ⟨P, fun y => ?_⟩
  by_cases hy : P.valuation F y ≤ 1
  · exact aux y hy
  have hlt : 1 < P.valuation F y := not_le.1 hy
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hlt
  have hi : P.valuation F y⁻¹ < 1 := by
    rw [map_inv₀]
    exact (inv_lt_one₀ (zero_lt_one.trans hlt)).2 hlt
  have hw' := (aux y⁻¹ hi.le).1 hi
  rw [map_inv₀, map_inv₀] at hw'
  have hτ : τ y ≠ 0 := (map_ne_zero_iff τ τ.toRingHom.injective).2 hy0
  have hgt := (inv_lt_one₀ ((Valuation.pos_iff _).2 hτ)).1 hw'
  exact iff_of_false (not_lt.2 hlt.le) (not_lt.2 hgt.le)

theorem v491841 {K : Type} [Field K]
    (v : Valuation K (WithZero (Multiplicative ℤ))) {y : K}
    (hy : y ≠ 0) : v y = 1 ↔ ¬ v y < 1 ∧ ¬ v y⁻¹ < 1 := by
  have hpos : 0 < v y := (Valuation.pos_iff v).2 hy
  rw [map_inv₀, inv_lt_one₀ hpos]
  constructor
  · intro h
    simp [h]
  · rintro ⟨h1, h2⟩
    exact le_antisymm (not_lt.1 h2) (not_lt.1 h1)

theorem w078073 {P : w759676.w897378 F} {w : w759676.w897378 L} {τ
    : F →ₐ[ℚ] L}
    (hP : ∀ y, P.valuation F y < 1 ↔ w.valuation L (τ y) < 1) {y : F} (hy : y ≠ 0) :
    P.valuation F y = 1 ↔ w.valuation L (τ y) = 1 := by
  rw [v491841 _ hy, v491841 _
    ((map_ne_zero_iff τ τ.toRingHom.injective).2 hy), hP, hP, map_inv₀]

theorem w989292 [IsGalois ℚ L] (τ : F →ₐ[ℚ] L) : Module.finrank ℚ F ≤
    Nat.card (L ≃ₐ[ℚ] L) := by
  rw [IsGalois.card_aut_eq_finrank]
  exact LinearMap.finrank_le_finrank_of_injective (f := τ.toLinearMap) τ.toRingHom.injective

def w188615 {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] L)) (γ : L ≃ₐ[ℚ] L) : Equiv.Perm (Fin d) where
  toFun i := σ.symm ((γ : L →ₐ[ℚ] L).comp (σ i))
  invFun i := σ.symm ((γ.symm : L →ₐ[ℚ] L).comp (σ i))
  left_inv i := by
    apply σ.injective
    ext y
    simp
  right_inv i := by
    apply σ.injective
    ext y
    simp

theorem w963470 {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] L)) (γ : L ≃ₐ[ℚ] L) (i : Fin d) (y : F) :
    γ (σ i y) = σ (w188615 σ γ i) y := by
  simp [w188615]

end w098372

theorem w215601 {w : w759676.w897378 L} {u : L} {N : ℕ} (hN : N ≠ 0) (hu : u ^ N = 1) :
    w.valuation L u = 1 := by
  have h := congrArg (w.valuation L) hu
  rw [map_pow, map_one] at h
  exact (pow_eq_one_iff_left hN).1 h

theorem w681213 {w : w759676.w897378 L} {q N : ℕ} {γ : L ≃ₐ[ℚ] L} {ζ : L} (hw :
    w759676.v367619 w q) (hγ : w759676.w073460 w γ)
    (hN : Nat.Coprime q N) (w595136 : N ≠ 0) (hζ : ζ ^ N = 1) : γ ζ = ζ := by
  have w396909 : ζ ≠ 0 := by
    rintro rfl
    simp [w595136] at hζ
  by_contra w713276
  set δ := γ ζ / ζ with hδ
  have w692944 : δ ^ N = 1 := by
    rw [hδ, div_pow, ← map_pow, hζ, map_one, div_one]
  have hδ1 : δ ≠ 1 := fun h => w713276 ((div_eq_one_iff_eq w396909).1 h)
  have w615384 : w.valuation L (1 - δ) < 1 := by
    have h : 1 - δ = -(γ ζ - ζ) / ζ := by
      rw [hδ]
      field_simp
      ring
    rw [h, map_div₀, Valuation.map_neg, w215601 w595136 hζ, div_one]
    exact hγ ζ (w215601 w595136 hζ).le
  have hsum : (N : L) = ∑ j ∈ Finset.range N, (1 - δ ^ j) := by
    rw [Finset.sum_sub_distrib, geom_sum_eq hδ1, w692944]
    simp
  have hlt : w.valuation L (N : L) < 1 := by
    rw [hsum]
    refine Valuation.map_sum_lt _ one_ne_zero fun j _ => ?_
    rw [← mul_neg_geom_sum, map_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_right' (Valuation.map_sum_le _ fun i _ => ?_)) w615384
    rw [w215601 w595136 (u := δ ^ i) (by rw [← pow_mul, mul_comm, pow_mul, w692944, one_pow])]
  exact w597516 hw hN ((w058162 w N).1 hlt)

def w034608 (w : w759676.w897378 L) (q : ℕ) : NNReal := ⟨Real.exp (1 / w759676.w481559 w
    (q : L)), (Real.exp_pos _).le⟩

theorem w479481 {w : w759676.w897378 L} {q : ℕ} (hw : w759676.v367619 w q) : 1 <
    w034608 w q := by
  rw [← NNReal.coe_lt_coe]
  show (1 : ℝ) < Real.exp (1 / w759676.w481559 w (q : L))
  exact lt_of_eq_of_lt Real.exp_zero.symm
      (Real.exp_lt_exp.2 (div_pos one_pos (by exact_mod_cast v456744 hw)))

theorem w007405 {w : w759676.w897378 L} {q : ℕ} (hw : w759676.v367619 w q) {y : L}
    (hy : y ≠ 0) :
    -Real.log (w.adicAbv (w479481 hw) y) = w759676.w397832 w q y := by
  have w573381 : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  show -Real.log ((WithZeroMulInt.toNNReal (ne_zero_of_lt (w479481 hw)) (w.valuation L y) :
      NNReal) : ℝ) = _
  rw [WithZeroMulInt.toNNReal_neg_apply _ w573381, NNReal.coe_zpow]
  have h1 : (WithZero.unzero w573381).toAdd = WithZero.log (w.valuation L y) := by
    conv_rhs => rw [← WithZero.coe_unzero w573381]
    rfl
  rw [h1, Real.log_zpow, show ((w034608 w q : NNReal) : ℝ) = Real.exp (1 / w759676.w481559 w (q
      : L)) from rfl,
      Real.log_exp]
  simp only [w759676.w397832, w759676.w481559]
  push_cast
  ring

theorem w886877 {w : w759676.w897378 L} {q : ℕ} (hw : w759676.v367619 w q) (z : L) :
    max (w759676.w397832 w q z) 0 + w759676.w397832 w q (1 - z) ≤
        w759676.w173320 (w759676.w397832 w q) z := by
  unfold w759676.w173320
  rcases le_or_gt 0 (w759676.w397832 w q z) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith : -w759676.w397832 w q z ≤ 0)]
    linarith [le_max_left (w759676.w397832 w q (1 - z)) 0]
  have w472461 : w759676.w481559 w z < 0 := by
    by_contra hc
    exact absurd h (not_lt.2 (div_nonneg (by exact_mod_cast not_lt.1 hc)
        (by exact_mod_cast (v456744 hw).le)))
  have h1 : w.valuation L (1 - z) = w.valuation L z :=
    Valuation.map_sub_eq_of_lt_right (w.valuation L) (by rw [map_one]; exact w590708 w472461)
  have h2 : w759676.w397832 w q (1 - z) = w759676.w397832 w q z :=
      by simp [w759676.w397832, w759676.w481559, h1]
  rw [h2, max_eq_right h.le, max_eq_left (by linarith : 0 ≤ -w759676.w397832 w q z)]
  linarith

theorem w538752 (φ : L →+* ℂ) (z : L) :
    max (-Real.log ‖φ z‖) 0 + -Real.log ‖φ (1 - z)‖ - Real.log 2 ≤
        w759676.w173320 (fun y => -Real.log ‖φ y‖) z := by
  unfold w759676.w173320
  have hab : ‖φ z‖ ≤ 1 + ‖φ (1 - z)‖ := by
    have := norm_sub_le (1 : ℂ) (φ (1 - z))
    simpa [map_sub] using this
  have w667311 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have key : max (Real.log ‖φ z‖) 0 ≤ max (Real.log ‖φ (1 - z)‖) 0 + Real.log 2 := by
    rcases le_or_gt ‖φ z‖ 1 with ha | ha
    · rw [max_eq_right (Real.log_nonpos (norm_nonneg _) ha)]
      linarith [le_max_right (Real.log ‖φ (1 - z)‖) 0]
    rw [max_eq_left (Real.log_nonneg ha.le)]
    rcases le_or_gt ‖φ (1 - z)‖ 1 with hb | hb
    · have : Real.log ‖φ z‖ ≤ Real.log 2 := Real.log_le_log (by linarith) (by linarith)
      linarith [le_max_right (Real.log ‖φ (1 - z)‖) 0]
    · have : Real.log ‖φ z‖ ≤ Real.log (2 * ‖φ (1 - z)‖) :=
          Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_mul (by norm_num) (by linarith)] at this
      linarith [le_max_left (Real.log ‖φ (1 - z)‖) 0]
  have e1 : max (-Real.log ‖φ (1 - z)‖) 0 =
      max (Real.log ‖φ (1 - z)‖) 0 - Real.log ‖φ (1 - z)‖ := by
    rcases le_total (Real.log ‖φ (1 - z)‖) 0 with hc | hc
    · rw [max_eq_left (by linarith), max_eq_right hc]
      ring
    · rw [max_eq_right (by linarith), max_eq_left hc]
      ring
  rw [e1, neg_neg]
  linarith

def w741050 (y : L) : Set Nat.Primes := {q | ∃ w : w759676.w897378 L, w759676.v367619 w q
    ∧ w.valuation L y ≠ 1}

theorem w406155 {y : L} (hy : y ≠ 0) : (w741050 y).Finite := by
  have hsub : w741050 y ⊆ ⋃ w ∈ HeightOneSpectrum.Support (𝓞 L) y ∪ HeightOneSpectrum.Support
      (𝓞 L) y⁻¹, {q : Nat.Primes | w759676.v367619 w q} := by
    rintro q ⟨w, hw, w573381⟩
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, exists_prop]
    refine ⟨w, ?_, hw⟩
    rcases lt_or_gt_of_ne w573381 with h | h
    · right
      show 1 < w.valuation L y⁻¹
      rw [map_inv₀]
      exact (one_lt_inv₀ ((Valuation.pos_iff _).2 hy)).2 h
    · exact Or.inl h
  refine Set.Finite.subset (Set.Finite.biUnion ((HeightOneSpectrum.Support.finite _ y).union
    (HeightOneSpectrum.Support.finite _ y⁻¹)) fun w _ => Set.Subsingleton.finite ?_) hsub
  intro q hq q' hq'
  by_contra w713276
  have hc : Nat.Coprime q q' := (Nat.coprime_primes q.2 q'.2).2 fun h => w713276 (Subtype.ext h)
  exact w597516 hq hc hq'.2

theorem w336938 {y : L} {w : w759676.w897378 L} {q : Nat.Primes} (hw :
    w759676.v367619 w q)
    (hq : q ∉ w741050 y) :
    w759676.w397832 w q y = 0 := by
  by_contra h
  exact hq ⟨w, hw, w892497 h⟩

def w384636 (w : w759676.w897378 L) (y : L) (e : ℕ) : ℝ :=
  if w.valuation L y = 1 ∧ w.valuation L (1 - y) = 1 then 1 - 1 / (e : ℝ) else 1

theorem w276491 (w : w759676.w897378 L) (y : L) (e : ℕ) : 0 ≤ w384636 w y e := by
  unfold w384636
  split_ifs
  · have : 1 / (e : ℝ) ≤ 1 := by
      rcases Nat.eq_zero_or_pos e with h | h
      · simp [h]
      · exact div_le_one_of_le₀ (by exact_mod_cast h) (by positivity)
    linarith
  · norm_num

theorem w150827 {d s : ℕ} (ζ : L) (x : Fin d → L) (w : w759676.w897378 L) (H : Fin s
    → w759676.v719381 d) :
    w759676.w401505 ζ x w H ≤ 1 := by
  unfold w759676.w401505
  split_ifs <;> norm_num

omit [NumberField L] in
theorem w628912 {d s : ℕ} {ζ : L} {x : Fin d → L} {w779923 : Fin d → Fin s → L}
    {H : Fin s → w759676.v719381 d}
    (w513829 : w759676.v882934 ζ x w779923 H ≠ 0) (a : Fin s) : (H a).v929462 ζ x ≠ 0 := by
  intro h
  apply w513829
  unfold w759676.v882934
  exact Matrix.det_eq_zero_of_row_eq_zero a fun j => by simp [h]

end w262670

theorem w157998 (w806241 : w759676.w520028) (hFI : w364144.w268216)
    (hIP : w759676.w173050) (w420806 : w759676.w736334)
    (w274997 : w759676.w079235) {L F : Type} [Field L] [NumberField L] [IsGalois ℚ L] [Field F]
    [NumberField F] {d s : ℕ}
    (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x₀ : F) (ζ : L) (w779923 : Fin d → Fin s → L) (A : Fin s → Fin d)
    (hgen : w759676.w597018 ζ (fun i => σ i x₀) w779923) (w557112 : (Matrix.of fun a => w779923 (A a)).det ≠ 0)
    (w382075 : d ≤ Nat.card (L ≃ₐ[ℚ] L)) {W : w759676.w897378 L} {q : ℕ} (hW : w759676.v367619
        W q) (P : Fin d → w759676.w897378 F)
    (hP : ∀ i y, (P i).valuation F y < 1 ↔ W.valuation L (σ i y) < 1) :
    ∃ H : Fin s → w759676.v719381 d, (w759676.v882934 ζ
        (fun i => σ i x₀) w779923 H ≠ 0 ∧ (∀ a, (H a).w225876) ∧
      (q ≤ Nat.card (L ≃ₐ[ℚ] L) → ∀ a, (H a).perm = 1) ∧
      (Nat.card (L ≃ₐ[ℚ] L) < q → ∃ γ π, w759676.w081247 W γ ∧ w759676.w140551 ζ
          (fun i => σ i x₀) γ π ∧ ∀ a,
      (H a).perm = π)) ∧ ∑ a, (w759676.w173320 (w759676.w397832 W q) (σ (A a) x₀) -
          w384636 W (σ (A a) x₀)
          (w759676.w481559 (P (A a)) (q : F)).toNat) -
        (if q ≤ Nat.card (L ≃ₐ[ℚ] L) then s * (Real.log 2 + w759676.w397832 W q
            (d.factorial : L)) + 1 else 0) -
        w759676.w397832 W q (Matrix.of fun a => w779923 (A a)).det ≤
      -w759676.w397832 W q (w759676.v882934 ζ
          (fun i => σ i x₀) w779923 H) - w759676.w401505 ζ (fun i => σ i x₀) W H := by
  by_cases hq : q ≤ Nat.card (L ≃ₐ[ℚ] L)
  · obtain ⟨H, hH, w513829, hineq⟩ := w274997 L ζ (fun i => σ i x₀) w779923 A
        (W.adicAbv (w479481 hW)) hgen.ne w557112
    refine ⟨H, ⟨w513829, fun a => (hH a).2, fun _ a => (hH a).1, fun h => absurd h (not_lt.2 hq)⟩, ?_⟩
    simp only [hq, ↓reduceIte]
    have w351557 : ∑ a, w759676.w173320
        (fun y => -Real.log (W.adicAbv (w479481 hW) y)) (σ (A a) x₀) =
        ∑ a, w759676.w173320 (w759676.w397832 W q) (σ (A a) x₀) := Finset.sum_congr
            rfl fun a _ => by
      unfold w759676.w173320
      dsimp only
      rw [w007405 hW (hgen.ne _).1, w007405 hW (sub_ne_zero.2 (hgen.ne _).2.symm)]
    have hfac : Real.log (W.adicAbv (w479481 hW) ((d.factorial : ℕ) : L)) =
        -w759676.w397832 W q (d.factorial : L) := by
      rw [← w007405 hW (Nat.cast_ne_zero.2 d.factorial_ne_zero)]
      ring
    have hD : -Real.log (W.adicAbv (w479481 hW) (Matrix.of fun a => w779923 (A a)).det) =
        w759676.w397832 W q (Matrix.of fun a => w779923 (A a)).det := w007405 hW w557112
    have hJ' : Real.log (W.adicAbv (w479481 hW) (w759676.v882934 ζ
        (fun i => σ i x₀) w779923 H)) =
        -w759676.w397832 W q (w759676.v882934 ζ (fun i => σ i x₀) w779923 H) := by
      rw [← w007405 hW w513829]
      ring
    rw [w351557, hfac, hD, hJ'] at hineq
    have hr : ∑ a, (w759676.w173320 (w759676.w397832 W q) (σ (A a) x₀) - w384636 W (σ
        (A a) x₀)
        (w759676.w481559 (P (A a)) (q : F)).toNat) ≤ ∑ a, w759676.w173320
            (w759676.w397832 W q) (σ (A a) x₀) :=
      Finset.sum_le_sum fun a _ => by linarith [w276491 W (σ (A a) x₀)
                                        (w759676.w481559 (P (A a)) (q : F)).toNat]
    linarith [w150827 ζ (fun i => σ i x₀) W H]
  · have w305340 : Nat.card (L ≃ₐ[ℚ] L) < q := not_le.1 hq
    obtain ⟨γ, hγ⟩ := w806241 L W q hW w305340
    have hcop : Nat.Coprime q d.factorial :=
      (Nat.Prime.coprime_iff_not_dvd hW.1).2 fun h => by
        have := (Nat.Prime.dvd_factorial hW.1).1 h
        omega
    have w893348 : w759676.w140551 ζ (fun i => σ i x₀) γ (w188615 σ γ) :=
      ⟨w681213 hW hγ.1 hcop d.factorial_ne_zero hgen.prim.pow_eq_one, fun i =>
          w963470 σ γ i x₀⟩
    have w158248 : ∀ i, w759676.v367619 (P i) q := fun i =>
        ⟨hW.1, (w058162 (P i) q).1 ((hP i q).2 (by
      rw [map_natCast]
      exact (w058162 W q).2 hW.2))⟩
    have he : ∀ i, 0 < (w759676.w481559 (P i) (q : F)).toNat ∧ (γ ^ (w759676.w481559 (P i)
        (q : F)).toNat) (σ i x₀) =
        σ i x₀ := fun i =>
      ⟨by have := v456744 (w158248 i); omega, hIP L F (σ i) W (P i) q γ hW hγ (hP i) x₀⟩
    obtain ⟨H, hH, w513829, hineq⟩ := w420806 hFI L ζ (fun i => σ i x₀) w779923 A W q γ (w188615 σ γ)
      (fun i => (w759676.w481559 (P i) (q : F)).toNat) hgen hW
          (lt_of_le_of_lt w382075 w305340) hγ w893348 he w557112
    refine ⟨H, ⟨w513829, fun a => (hH a).2, fun h => absurd h hq, fun _ =>
        ⟨γ, w188615 σ γ, hγ, w893348, fun a => (hH a).1⟩⟩, ?_⟩
    simp only [hq, ↓reduceIte, w384636]
    linarith

theorem w332320 (w274997 : w759676.w079235) {L : Type} [Field L] [NumberField L] {d s : ℕ} (ζ :
    L)
    (x : Fin d → L)
    (w779923 : Fin d → Fin s → L) (A : Fin s → Fin d) (hx : ∀ i, x i ≠ 0 ∧ x i ≠ 1)
    (w557112 : (Matrix.of fun a => w779923 (A a)).det ≠ 0) (φ : L →+* ℂ) :
    ∃ H : Fin s → w759676.v719381 d, (w759676.v882934 ζ x w779923 H ≠ 0 ∧ ∀ a, (H a).perm = 1 ∧ (H
        a).w225876) ∧
      ∑ a, w759676.w173320 (fun y => -Real.log ‖φ y‖) (x (A a)) - s *
        (Real.log 2 - Real.log (d.factorial : ℝ)) + Real.log ‖φ (Matrix.of fun a => w779923 (A a)).det‖ ≤
            Real.log ‖φ (w759676.v882934 ζ x w779923 H)‖ := by
  obtain ⟨H, hH, w513829, hineq⟩ := w274997 L ζ x w779923 A (NumberField.place φ) hx w557112
  refine ⟨H, ⟨w513829, hH⟩, ?_⟩
  simp only [NumberField.place_apply, map_natCast, Complex.norm_natCast] at hineq
  linarith

end w129381
end w403962.w820376.w262670
