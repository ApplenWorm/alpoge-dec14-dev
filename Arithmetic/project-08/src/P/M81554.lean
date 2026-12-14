module
public import P.M95243
public import P.M65979

@[expose] public section

namespace w439130.v262029.v131027

open w351061 w387988 IsDedekindDomain NumberField Real Module
open scoped Classical

namespace w644260

private lemma w431697 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (n : ℕ) : v.valuation F (n : F) ≤ 1 := by
  simpa using v.valuation_le_one (K := F) (n : 𝓞 F)

private lemma w232235 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (p : ℕ) (h : v.valuation F ((6 * p : ℕ) : F) = 1) : v.valuation F (p : F) = 1 := by
  have w911673 := w431697 v 6
  have hp := w431697 v p
  rw [Nat.cast_mul, map_mul] at h
  refine le_antisymm hp ?_
  calc (1 : _) = v.valuation F ((6 : ℕ) : F) * v.valuation F (p : F) := h.symm
    _ ≤ 1 * v.valuation F (p : F) := mul_le_mul' w911673 le_rfl
    _ = v.valuation F (p : F) := one_mul _

private lemma w346994 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (p : ℕ) (h : v.valuation F ((6 * p : ℕ) : F) = 1) : v.valuation F (6 : F) = 1 := by
  have w911673 := w431697 v 6
  have hp := w431697 v p
  rw [Nat.cast_mul, map_mul] at h
  refine le_antisymm (by simpa using w911673) ?_
  calc (1 : _) = v.valuation F ((6 : ℕ) : F) * v.valuation F (p : F) := h.symm
    _ ≤ v.valuation F ((6 : ℕ) : F) * 1 := mul_le_mul' le_rfl hp
    _ = v.valuation F (6 : F) := by simp

private lemma w487002 {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L))
    (w573381 : w.asIdeal.under (𝓞 F) = v.asIdeal) (n : ℕ) (hw : w.valuation L (n : L) = 1) :
    v.valuation F (n : F) = 1 := by
  by_contra h
  have hlt : v.valuation F ((n : 𝓞 F) : F) < 1 :=
    lt_of_le_of_ne (v.valuation_le_one _) (by simpa using h)
  rw [v.valuation_lt_one_iff_mem, ← w573381, Ideal.under_def, Ideal.mem_comap, map_natCast] at hlt
  have hw' := (w.valuation_lt_one_iff_mem (K := L) _).2 hlt
  simp [hw] at hw'

private def w008360 (m : ℕ) : ℕ := 2 ^ m

private lemma w908621 (m : ℕ) (h : 5 ≤ m) : 20 ≤ w008360 m :=
  le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

private lemma w950370 {p : ℕ} (hp : w336002 ≤ p) : 20 ≤ p :=
  (w908621 (2 ^ 160) (by norm_num)).trans hp

private lemma w673848 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x : F)
    (h : v.valuation F x = 1) : w698702 v x = 0 := by
  simp [w698702, h]

end w644260

open w644260 in
theorem w083969 : w644260 := by
  intro w984992 w230038 w465796 hAlg w147444 w489504 w433252 hNO F _ _ W p hΔ hp w285666 w795580 hN
  have := Fact.mk hp
  have w739633 : 20 ≤ p := w950370 w285666
  obtain ⟨w937357, w157548⟩ := hNO F W p hΔ hp w739633 hN
  rcases w433252 F W p hΔ hp w285666 w795580 hN with w740289 | w107972
  · exact Or.inl w740289
  right
  have hp3 : p % 3 ≠ 0 := by
    intro h0
    have := (Nat.Prime.eq_one_or_self_of_dvd hp 3 (Nat.dvd_of_mod_eq_zero h0)).resolve_left (by norm_num)
    omega
  set k := if p % 3 = 2 then 2 else 10 with hk
  have w409520 : p % 3 ≠ 2 → k = 10 := fun h => by simp [hk, h]
  have w182318 : k = 2 ∨ k = 10 ∧ ∀ v : HeightOneSpectrum (𝓞 F), v.valuation F ((6 * p : ℕ) : F) = 1 →
      0 ≤ w698702 v (w420111 W) → (3 : ℤ) ∣ w698702 v W.Δ := by
    by_cases h2 : p % 3 = 2
    · exact Or.inl (by simp [hk, h2])
    · refine Or.inr ⟨w409520 h2, fun v w573381 hj => w157548 (by omega) v (by simpa using w573381) hj⟩
  refine w489504 F W p k hΔ (by omega) w182318 w937357 ?_
  obtain ⟨L, _, _, _, y, hcyc, hy, w800715, w974735⟩ := w107972
  set j := algebraMap F L (w420111 W) with w882727
  set φ := y ^ 24 / algebraMap F L W.Δ ^ (2 * k) with w121837
  have w701094 : algebraMap F L W.Δ ≠ 0 := (map_ne_zero _).2 hΔ
  have hφ : φ ≠ 0 := div_ne_zero (pow_ne_zero _ hy) (pow_ne_zero _ w701094)
  have hunr : ∀ (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)), w.asIdeal.under (𝓞 F) = v.asIdeal →
      v.valuation F ((6 * p : ℕ) : F) = 1 → w.asIdeal.ramificationIdx (𝓞 F) = 1 :=
    fun v w w573381 w911673 => w465796 F L p hcyc v w w573381 (w232235 v p w911673)
  have w005394 : j = algebraMap F L W.c₄ ^ 3 / algebraMap F L W.Δ := by
    simp [w882727, w420111, map_div₀, map_pow]
  have hrel : 1728 * algebraMap F L W.Δ = algebraMap F L W.c₄ ^ 3 - algebraMap F L W.c₆ ^ 2 := by
    have := congrArg (algebraMap F L) W.c_relation
    simpa [map_sub, map_mul, map_pow, map_ofNat] using this
  have w472461 : ∀ w, 3 * min 0 (w698702 w j) - 144 * w698702 w (p : L) +
      (w083999 (6 * p) k j w : ℤ) ≤ w698702 w φ := by
    intro w
    by_cases hg : w083999 (6 * p) k j w = 0
    · simpa [hg] using w800715 w
    unfold w083999 at hg ⊢
    split_ifs at hg ⊢ with hc
    · obtain ⟨w258551, hj0⟩ := hc
      have w683248 : w698702 w (p : L) = 0 := w673848 w _ (w232235 w p w258551)
      have w159613 : min 0 (w698702 w j) = 0 := min_eq_left hj0
      have w018247 : 0 ≤ w698702 w φ := by simpa [w159613, w683248] using w800715 w
      have w368782 : k = 2 ∨ k = 10 ∧ (3 : ℤ) ∣ w698702 w (algebraMap F L W.Δ) := by
        by_cases h2 : p % 3 = 2
        · exact Or.inl (by simp [hk, h2])
        refine Or.inr ⟨w409520 h2, ?_⟩
        obtain ⟨v, w573381⟩ := (hAlg F L).1 w
        have w549150 : v.valuation F ((6 * p : ℕ) : F) = 1 := w487002 v w w573381 _ w258551
        have he := hunr v w w573381 w549150
        have w173450 : 0 ≤ w698702 v (w420111 W) := by
          have := (hAlg F L).2 v w (w420111 W) w573381
          rw [he, Nat.cast_one, one_mul] at this
          rw [← this]; exact hj0
        have w695307 := (hAlg F L).2 v w W.Δ w573381
        rw [he, Nat.cast_one, one_mul] at w695307
        rw [w695307]
        exact w157548 (by omega) v (by simpa using w549150) w173450
      have := w230038 L w (algebraMap F L W.c₄) (algebraMap F L W.c₆) (algebraMap F L W.Δ) y k hrel w701094 hy
        (w346994 w p w258551) (w005394 ▸ hj0) w368782 w018247
      rw [w159613, w683248, w005394]
      simpa using this
    · simp at hg
  have w482615 := w984992 L φ j p (w083999 (6 * p) k j) hφ (by omega) w472461 w974735
  have hdesc := w147444 F L (w420111 W) (6 * p) k hunr
  rw [w882727, w428660] at w482615
  exact le_trans hdesc w482615

end w439130.v262029.v131027
