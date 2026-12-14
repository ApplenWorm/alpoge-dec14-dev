module
public import P.M95243
public import Mathlib.NumberTheory.RamificationInertia.Valuation
public import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing

@[expose] public section

noncomputable section

namespace w439130.v262029.v131027

open w351061 w387988 IsDedekindDomain NumberField Real Module
open scoped Classical

private lemma w109389 {F : Type} [Field F] [NumberField F] (z : F) :
    {v : HeightOneSpectrum (𝓞 F) | w698702 v z ≠ 0}.Finite := by
  by_cases hz : z = 0
  · simp [hz, w698702]
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) z).union
    (HeightOneSpectrum.Support.finite (𝓞 F) z⁻¹)).subset fun v w573381 => ?_
  have h1 : v.valuation F z ≠ 1 := fun h1 => w573381 (by simp [w698702, h1])
  have h0 : v.valuation F z ≠ 0 := by simpa using hz
  simp only [HeightOneSpectrum.Support, Set.mem_union, Set.mem_ofPred_eq, map_inv₀]
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  · exact Or.inr (one_lt_inv_iff₀.mpr ⟨zero_lt_iff.mpr h0, hlt⟩)
  · exact Or.inl hgt

private lemma w994868 {F : Type} [Field F] [NumberField F] {m k : ℕ} {x : F}
    {v : HeightOneSpectrum (𝓞 F)} (h : w083999 m k x v ≠ 0) :
    w698702 v x ≠ 0 ∨ w698702 v (x - 1728) ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  unfold w083999 w985259
  simp [hc.1, hc.2]

private lemma w292000 {F : Type} [Field F] [NumberField F] (m k : ℕ) (x : F) :
    (Function.support fun v : HeightOneSpectrum (𝓞 F) =>
      (w083999 m k x v : ℝ) * log (Ideal.absNorm v.asIdeal)).Finite :=
  ((w109389 x).union (w109389 (x - 1728))).subset fun _ w573381 =>
    w994868 (Nat.cast_ne_zero.mp (left_ne_zero_of_mul w573381))

private lemma w138255 {F : Type} [Field F] [NumberField F] {m k : ℕ}
    {x : F} {v : HeightOneSpectrum (𝓞 F)} (h : w083999 m k x v ≠ 0) : v.valuation F (m : F) = 1 := by
  by_contra hc
  exact h (by simp [w083999, hc])

section Extension

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private lemma w985199 (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L))
    (hvw : w.asIdeal.under (𝓞 F) = v.asIdeal) (he : w.asIdeal.ramificationIdx (𝓞 F) = 1) (y : F) :
    w.valuation L (algebraMap F L y) = v.valuation F y := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨hvw.symm⟩
  rw [← HeightOneSpectrum.valuation_liesOver L v w y,
    Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot, he, pow_one]

private lemma w466082 (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L))
    (hvw : w.asIdeal.under (𝓞 F) = v.asIdeal) (he : w.asIdeal.ramificationIdx (𝓞 F) = 1) (m k : ℕ) (x : F) :
    w083999 m k (algebraMap F L x) w = w083999 m k x v := by
  have w573381 := w985199 v w hvw he
  have h1728 : algebraMap F L x - 1728 = algebraMap F L (x - 1728) := by rw [map_sub, map_ofNat]
  have hm : ((m : ℕ) : L) = algebraMap F L (m : F) := by simp
  unfold w083999 w698702
  rw [h1728, hm, w573381, w573381, w573381]

omit [NumberField F] [NumberField L] in
private lemma w975369 (v : HeightOneSpectrum (𝓞 F)) :
    Set.BijOn (fun w : HeightOneSpectrum (𝓞 L) => w.asIdeal)
      {w | w.asIdeal.under (𝓞 F) = v.asIdeal} (v.asIdeal.primesOver (𝓞 L)) := by
  refine ⟨fun w hw => ⟨w.isPrime, ⟨(Set.mem_ofPred_eq ▸ hw).symm⟩⟩,
    fun w₁ _ w₂ _ h => HeightOneSpectrum.ext h, fun P hP => ?_⟩
  obtain ⟨hPp, hPl⟩ := hP
  exact ⟨⟨P, hPp, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩, hPl.over.symm, rfl⟩

private lemma v700045 (v : HeightOneSpectrum (𝓞 F)) : (v.asIdeal.primesOver (𝓞 L)).Finite := by
  rw [← IsDedekindDomain.coe_primesOverFinset v.ne_bot]
  exact Finset.finite_toSet _

private lemma w178913 (v : HeightOneSpectrum (𝓞 F)) :
    {w : HeightOneSpectrum (𝓞 L) | w.asIdeal.under (𝓞 F) = v.asIdeal}.Finite := by
  have h := w975369 (L := L) v
  exact Set.Finite.of_finite_image (h.image_eq ▸ v700045 v) h.injOn

private lemma w795982 (v : HeightOneSpectrum (𝓞 F))
    (he : ∀ w : HeightOneSpectrum (𝓞 L), w.asIdeal.under (𝓞 F) = v.asIdeal →
      w.asIdeal.ramificationIdx (𝓞 F) = 1) :
    ∑ᶠ w ∈ {w : HeightOneSpectrum (𝓞 L) | w.asIdeal.under (𝓞 F) = v.asIdeal},
      (w.asIdeal.inertiaDeg (𝓞 F) : ℝ) = finrank F L := by
  have : Fintype (v.asIdeal.primesOver (𝓞 L)) := (v700045 v).fintype
  have hsum := Ideal.sum_ramification_inertia_eq_finrank v.asIdeal (𝓞 L)
  rw [← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 L) L] at hsum
  have w220495 : ∀ w ∈ {w : HeightOneSpectrum (𝓞 L) | w.asIdeal.under (𝓞 F) = v.asIdeal},
      (w.asIdeal.inertiaDeg (𝓞 F) : ℝ) =
        ((w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F) : ℕ) : ℝ) := by
    intro w hw
    rw [he w hw, one_mul]
  rw [finsum_mem_eq_of_bijOn
      (g := fun P : Ideal (𝓞 L) => ((P.ramificationIdx (𝓞 F) * P.inertiaDeg (𝓞 F) : ℕ) : ℝ))
      _ (w975369 v) w220495, ← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype, ← Nat.cast_sum,
    hsum]

private lemma w214866 (m k : ℕ) (x : F)
    (hunr : ∀ (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)), w.asIdeal.under (𝓞 F) = v.asIdeal →
      v.valuation F (m : F) = 1 → w.asIdeal.ramificationIdx (𝓞 F) = 1)
    (v : HeightOneSpectrum (𝓞 F)) (hg : w083999 m k x v ≠ 0) :
    ∑ᶠ w ∈ {w : HeightOneSpectrum (𝓞 L) | w.asIdeal.under (𝓞 F) = v.asIdeal},
      (w083999 m k (algebraMap F L x) w : ℝ) * log (Ideal.absNorm w.asIdeal) =
        finrank F L * ((w083999 m k x v : ℝ) * log (Ideal.absNorm v.asIdeal)) := by
  have hm := w138255 hg
  have he : ∀ w : HeightOneSpectrum (𝓞 L), w.asIdeal.under (𝓞 F) = v.asIdeal →
      w.asIdeal.ramificationIdx (𝓞 F) = 1 := fun w hw => hunr v w hw hm
  have w220495 : ∀ w ∈ {w : HeightOneSpectrum (𝓞 L) | w.asIdeal.under (𝓞 F) = v.asIdeal},
      (w083999 m k (algebraMap F L x) w : ℝ) * log (Ideal.absNorm w.asIdeal) =
        ((w083999 m k x v : ℝ) * log (Ideal.absNorm v.asIdeal)) * (w.asIdeal.inertiaDeg (𝓞 F) : ℝ) := by
    intro w hw
    have hvw : w.asIdeal.under (𝓞 F) = v.asIdeal := hw
    have : w.asIdeal.LiesOver v.asIdeal := ⟨hvw.symm⟩
    rw [w466082 v w hvw (he w hvw), ← Ideal.absNorm_pow_inertiaDeg v.asIdeal w.asIdeal,
      Nat.cast_pow, Real.log_pow]
    ring
  rw [finsum_mem_congr rfl w220495, ← mul_finsum_mem, w795982 v he]
  ring

end Extension

theorem w165909 : w955617 := by
  intro F L _ _ _ _ _ x m k hunr
  set w118274 : HeightOneSpectrum (𝓞 F) → ℝ :=
    fun v => (w083999 m k x v : ℝ) * log (Ideal.absNorm v.asIdeal) with w184898
  set w609311 : HeightOneSpectrum (𝓞 L) → ℝ :=
    fun w => (w083999 m k (algebraMap F L x) w : ℝ) * log (Ideal.absNorm w.asIdeal) with w318130
  have hsF : (Function.support w118274).Finite := w292000 m k x
  have hsL : (Function.support w609311).Finite := w292000 m k (algebraMap F L x)
  have w956627 : ∀ w, 0 ≤ w609311 w := fun w =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  have hdisj : (Function.support w118274).PairwiseDisjoint
      fun v => {w : HeightOneSpectrum (𝓞 L) | w.asIdeal.under (𝓞 F) = v.asIdeal} := by
    intro v₁ _ v₂ _ w713276
    refine Set.disjoint_left.mpr fun w h₁ h₂ => w713276 (HeightOneSpectrum.ext ?_)
    have e₁ : w.asIdeal.under (𝓞 F) = v₁.asIdeal := h₁
    have e₂ : w.asIdeal.under (𝓞 F) = v₂.asIdeal := h₂
    exact e₁.symm.trans e₂
  have key : (finrank F L : ℝ) * ∑ᶠ v, w118274 v ≤ ∑ᶠ w, w609311 w := by
    calc (finrank F L : ℝ) * ∑ᶠ v, w118274 v = ∑ᶠ v ∈ Function.support w118274, (finrank F L : ℝ) * w118274 v := by
          rw [← finsum_mem_support, mul_finsum_mem]
      _ = ∑ᶠ v ∈ Function.support w118274, ∑ᶠ w ∈ {w : HeightOneSpectrum (𝓞 L) |
            w.asIdeal.under (𝓞 F) = v.asIdeal}, w609311 w := by
          refine finsum_mem_congr rfl fun v w573381 => (w214866 m k x hunr v ?_).symm
          exact fun h => w573381 (by simp [w184898, h])
      _ = ∑ᶠ w ∈ ⋃ v ∈ Function.support w118274, {w : HeightOneSpectrum (𝓞 L) |
            w.asIdeal.under (𝓞 F) = v.asIdeal}, w609311 w :=
          (finsum_mem_biUnion hdisj hsF fun v _ => w178913 v).symm
      _ ≤ ∑ᶠ w, w609311 w := by
          rw [finsum_mem_def]
          exact finsum_le_finsum (hsL.subset fun w hw => (Set.indicator_apply_ne_zero.mp hw).2) hsL
            (Set.indicator_le_self' fun w _ => w956627 w)
  have hd : (finrank ℚ L : ℝ) = finrank ℚ F * finrank F L := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F L).symm
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have w204204 : (0 : ℝ) < finrank F L := by exact_mod_cast Module.finrank_pos
  rw [hd, div_le_div_iff₀ hF (mul_pos hF w204204)]
  calc (∑ᶠ v, w118274 v) * (finrank ℚ F * finrank F L) = (finrank F L * ∑ᶠ v, w118274 v) * finrank ℚ F := by ring
    _ ≤ (∑ᶠ w, w609311 w) * finrank ℚ F := mul_le_mul_of_nonneg_right key hF.le

end w439130.v262029.v131027
