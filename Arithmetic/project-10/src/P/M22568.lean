module
public import P.M44073

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module MeasureTheory

def w526547 {R : Type} [CommRing R] (W : WeierstrassCurve R) (x : R) : R :=
  4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆

noncomputable def w019722 (W : WeierstrassCurve ℂ) : ℝ := 2 * ∫ x : ℂ, ‖w526547 W x‖⁻¹

noncomputable def w822358 (W : WeierstrassCurve ℝ) : ℝ :=
  2 * ∫ x in {x : ℝ | 0 < w526547 W x}, (√(w526547 W x))⁻¹

def w266749 (W : WeierstrassCurve ℂ) (L : PeriodPair) : Prop :=
  L.g₂ = W.c₄ / 12 ∧ L.g₃ = W.c₆ / 216

noncomputable def w584664 (L : PeriodPair) : ℝ := |(L.ω₁ * (starRingEnd ℂ) L.ω₂).im|

noncomputable def w019674 (W : WeierstrassCurve ℂ) : ℝ := max (‖W.c₄‖ ^ 3) (‖W.c₆‖ ^ 2)

noncomputable def w217776 (W : WeierstrassCurve ℤ) : ℝ :=
  -(1 / 2) * log (w019722 (W.map (Int.castRingHom ℂ)))

section NumberField

variable {F : Type} [Field F] [NumberField F]

noncomputable def w462850 (W : WeierstrassCurve F) : ℝ :=
  (w072606 W - (∑ σ : F →+* ℂ, log (‖σ W.Δ‖ * w019722 (W.map σ) ^ 6)) / finrank ℚ F) / 12

noncomputable def w021869 (W : WeierstrassCurve F) : ℝ :=
  w072606 W + (∑ σ : F →+* ℂ, log (max 1 ‖σ (w420111 W)‖)) / finrank ℚ F

end NumberField

def w692505 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → w588313 W →
    w217776 W ≤ (1 / 2 + δ) * log (w445573 W) + C

def w903032 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → w588313 W →
    c * (w445573 W : ℝ) ^ (-(1 / 2 + δ)) ≤ w822358 (W.map (Int.castRingHom ℝ)) ∧
    ∀ L : PeriodPair, w266749 (W.map (Int.castRingHom ℂ)) L → ∀ ω ∈ L.lattice, ω ≠ 0 →
      c * (w445573 W : ℝ) ^ (-(1 / 2 + δ)) ≤ ‖ω‖

def w616340 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → w588313 W →
    ((∏ p ∈ W.Δ.natAbs.primeFactors, (W.Δ.natAbs.factorization p + 1) : ℕ) : ℝ) ≤
      C * (w445573 W : ℝ) ^ δ

def w660473 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ d : ℕ, ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      w021869 W ≤ (6 + δ) * w372971 W + A * (1 + log |(discr F : ℝ)|)

def w610330 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      w021869 W ≤ (6 + δ) * (w372971 W + log |(discr F : ℝ)| / d) + C

def w398633 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ d : ℕ, ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      w462850 W ≤ (1 / 2 + δ) * w372971 W + A * (1 + log |(discr F : ℝ)|)

def w128987 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      w462850 W ≤ (1 / 2 + δ) * (w372971 W + log |(discr F : ℝ)| / d) + C

def w013957 : Prop := w705132 → w692505 ∧ w903032 ∧ w616340

def w059159 : Prop := v419420 → w660473 ∧ w398633

def w183434 : Prop := w162257 → w610330 ∧ w128987

def w835793 : Prop :=
  ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → w481361 ε K →
    ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → w588313 W →
      w217776 W ≤
        log 6 + (log K + (1 + ε) * log (36 * (w445573 W : ℝ))) / (2 * (1 - 5 * ε))

def w297625 : Prop := w692505 → w705132

def w034334 : Prop :=
  ∀ W : WeierstrassCurve ℂ, W.Δ ≠ 0 → Integrable fun x : ℂ => ‖w526547 W x‖⁻¹

def w001507 : Prop :=
  ∀ W : WeierstrassCurve ℂ, W.Δ ≠ 0 → w019674 W ^ (-(1 / 6 : ℝ)) ≤ w019722 W

def w893970 : Prop := w034334 → w001507

def w527907 : Prop :=
  ∃ C : ℝ, ∀ W : WeierstrassCurve ℂ, W.Δ ≠ 0 →
    w019722 W ≤ C * w019674 W ^ (-(1 / 6 : ℝ)) * (1 + log (w019674 W / ‖W.Δ‖))

def w913284 : Prop :=
  ∀ W : WeierstrassCurve ℝ, W.Δ ≠ 0 →
    IntegrableOn (fun x : ℝ => (√(w526547 W x))⁻¹) {x : ℝ | 0 < w526547 W x}

def w516861 : Prop :=
  ∀ W : WeierstrassCurve ℝ, W.Δ ≠ 0 →
    (1 / 3) * max (|W.c₄| ^ 3) (W.c₆ ^ 2) ^ (-(1 / 12 : ℝ)) ≤ w822358 W

def w474982 : Prop := w913284 → w516861

def w390926 : Prop :=
  ∀ (L : PeriodPair) (n : ℕ), 4 ≤ n →
    ((2 * n + 1) * (n - 3) : ℂ) * ((2 * n - 1) * L.G (2 * n)) =
      3 * ∑ m ∈ Finset.Icc 2 (n - 2),
        ((2 * m - 1) * L.G (2 * m)) * ((2 * ((n - m : ℕ) : ℂ) - 1) * L.G (2 * (n - m)))

def w023566 : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair), w266749 W L → ∀ ω ∈ L.lattice, ω ≠ 0 →
    w019674 W ^ (-(1 / 12 : ℝ)) ≤ ‖ω‖

def w236090 : Prop := w390926 → w023566

def w735541 : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair), w266749 W L →
    (1 / 2) * w019674 W ^ (-(1 / 6 : ℝ)) ≤ w584664 L

def w318742 : Prop := w023566 → w735541

def w513139 : Prop :=
  ∀ L : PeriodPair, (∀ x : ℂ, ∃ z ∉ L.lattice, L.weierstrassP z = x) ∧
    ∀ z ∉ L.lattice, ∀ w ∉ L.lattice, L.weierstrassP z = L.weierstrassP w →
      z - w ∈ L.lattice ∨ z + w ∈ L.lattice

def w226467 : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair), w266749 W L → w019722 W = w584664 L

def w522717 : Prop := w513139 → w226467

def w778656 : Prop :=
  ∀ W : WeierstrassCurve ℂ, W.Δ ≠ 0 → ∃ L : PeriodPair, w266749 W L

def w646456 : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (C : WeierstrassCurve.VariableChange ℂ),
    ‖(C • W).Δ‖ * w019722 (C • W) ^ 6 = ‖W.Δ‖ * w019722 W ^ 6

def w735738 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → w588313 W →
    w072606 (W.baseChange ℚ) = log |(W.Δ : ℝ)| ∧
    w372971 (W.baseChange ℚ) = log (w445573 W) ∧
    w462850 (W.baseChange ℚ) = w217776 W

def w567880 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F), W.Δ ≠ 0 →
    12 * w462850 W ≤ w021869 W + log 1729

def w672914 : Prop := w001507 → w567880

def w880913 : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F), W.Δ ≠ 0 →
    w021869 W ≤ 12 * w462850 W + 6 * log (1 + ht (w420111 W)) + C

def w604551 : Prop := w001507 → w527907 → w880913

def w003032 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F), W.Δ ≠ 0 → W.c₄ ≠ 0 → W.c₆ ≠ 0 →
    w021869 W ≤ ht (w420111 W / 1728) + (∑ᶠ v : HeightOneSpectrum (𝓞 F),
      (w291182 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def w103668 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (ε B : ℝ), W.Δ ≠ 0 → 0 < ε →
    ε < 1 / 5 → -(1 + ε) * log 2 ≤ B →
    (W.c₄ ≠ 0 → W.c₆ ≠ 0 → ht (w420111 W / 1728) ≤ (1 + ε) * w647290 (w420111 W / 1728) + B) →
      (1 - 5 * ε) / 6 * w021869 W ≤ (1 + ε) * (w372971 W + 9) + B

def w643207 : Prop :=
  w917284 → w309048 → w716368 → w003032 → w103668

def w605074 : Prop := w103668 → w567880 → w059159 ∧ w183434

def w878810 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ δ

def w545954 : Prop :=
  w001507 → w516861 → w023566 → w878810 → w713410 →
    w692505 ∧ w903032 ∧ w616340

def w328816 : Prop :=
  w001507 → (∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → w481361 ε K → w716492 ε K) → w835793

def w165748 : Prop := w001507 → w527907 → w692505 → w713410

def w805665 : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    ∃ W : WeierstrassCurve ℤ, W.Δ ≠ 0 ∧ w588313 W ∧ (c : ℤ) ^ 2 ≤ 2 * |W.c₄| ∧
      w445573 W ≤ 4 * w856042 (a * b * c)

def w078550 : Prop := w805665 → w713410 → w705132

end w387988
