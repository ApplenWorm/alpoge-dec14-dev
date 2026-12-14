import Mathlib
import P.M62824
import P.M45796
import P.M44476
import P.M77948
import P.M24674

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.X

open MvPolynomial NumberField IsDedekindDomain w733392.G w733392.E

noncomputable section

abbrev w028937 : Type := MvPolynomial (Fin 10) ℤ

def ev {F : Type*} [CommRing F] (x : Fin 10 → F) : w028937 →+* F := (aeval x).toRingHom

def w085355 : w028937 := w827330 0 - w171756 0

def w392162 (b : Y) : w028937 := bind₁ w171756 b

def w543063 (μ c : ℕ) : w028937 :=
  C (μ.factorial : ℤ) * w085355 ^ (μ + 1) +
    ∑ i : Fin 3, C ((c : ℤ) ^ (i.val + 1)) * w022117 μ (w733392.M.w645909 i)

def w220509 (μ T c : ℕ) : Polynomial w028937 :=
  Polynomial.C (C ((μ.factorial * T.factorial : ℕ) : ℤ)) +
    ∑ i : Fin 3, ∑ j ∈ Finset.Ioo μ T,
      Polynomial.C (C ((c ^ (i.val + 1) * μ.factorial * (T.factorial / j.factorial) : ℕ) : ℤ) *
        w392162 ((D ℤ)^[j] (X (w733392.M.w645909 i)))) * Polynomial.X ^ (j - μ - 1)

def w853463 {F : Type*} [CommRing F] (w728383 : Polynomial w028937) (x : Fin 10 → F) (u v : F) : F :=
  ∑ n ∈ Finset.range (w728383.natDegree + 1), ev x (w728383.coeff n) * u ^ n * v ^ (w728383.natDegree - n)

def w896623 (z : ℕ) (f g : w028937) : Prop :=
  ∃ A B : w028937, A.vars ⊆ w515026 z ∧ B.vars ⊆ w515026 z ∧ A * f + B * g ≠ 0 ∧
    (A * f + B * g).vars ⊆ w515026 (z - 1)

def w371478 (lam : Fin 10 → w028937) (μ T' c : ℕ) (N w728383 : Polynomial w028937) (α β' : w028937) :
    Polynomial w028937 :=
  Polynomial.C (C (((T' + μ).factorial ^ w728383.natDegree : ℕ) : ℤ) * α) * N +
    Polynomial.C β' * ∑ i ∈ Finset.range (w728383.natDegree + 1),
      Polynomial.C (w728383.coeff (w728383.natDegree - i) *
          C (((T' + μ).factorial ^ (w728383.natDegree - i) : ℕ) : ℤ)) *
        (Polynomial.X * (w220509 μ (T' + μ) c).map (bind₁ lam)) ^ i

def w948530 {F : Type*} [CommRing F] (j : Fin 10) (c : Fin 10 → ℕ) (ξ : Fin 10 → F) : Fin 10 → F :=
  fun i => aeval ξ (w028712 j c i)

def w663739 (j : Fin 10) (c : Fin 10 → ℕ) (P : Fin 10 → w028937) : Fin 10 → w028937 :=
  fun i => bind₁ (w381272 j c) (P i)

def w525347 (j : Fin 10) (c : Fin 10 → ℕ) (mu : Fin 10 → w028937) : Fin 10 → w028937 :=
  fun i => bind₁ mu (w028712 j c i)

def w581521 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (x : Fin 10 → F) (z δ : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → w028937), 1024 ≤ δ → w960950 x z δ ξ lam mu m →
    (∀ i, w061632 (lam i) ≤ 2 ^ δ ∧ w061632 (mu i) ≤ 2 ^ δ) →
    (∀ j : Fin 10, z ≤ j.val → w061632 (m j) ≤ 2 ^ δ) →
    ∀ (w630743 w367541 : Fin 10) (c1 c2 : Fin 10 → ℕ), w630743.val < z → w367541.val < z →
      (∀ i, c1 i ≤ δ ^ 14 + 1) → (∀ i, c2 i ≤ δ ^ 62 + 1) →
      w960950 x z δ (w948530 w630743 c1 ξ) (w663739 w630743 c1 lam) (w525347 w630743 c1 mu) (w663739 w630743 c1 m) ∧
      w960950 x z δ (w948530 w367541 c2 (w948530 w630743 c1 ξ)) (w663739 w367541 c2 (w663739 w630743 c1 lam))
        (w525347 w367541 c2 (w525347 w630743 c1 mu)) (w663739 w367541 c2 (w663739 w630743 c1 m))

def w094056 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F), q 0 - y 0 ≠ 0 →
    ∀ (z δ : ℕ) (ξ : Fin 10 → F) (lam mu m : Fin 10 → w028937),
    1024 ≤ δ → w960950 (w178212 y q) z δ ξ lam mu m →
    ∀ (w871030 : Type) [Field w871030] [CharZero w871030] (η : Fin 10 → w871030), w802876 z δ ξ m η →
      ∃ N : Polynomial w028937, N.coeff 0 ≠ 0 ∧ N.natDegree ≤ w957363 δ ∧
        (∀ i, (N.coeff i).vars ⊆ w515026 z ∧ (N.coeff i).totalDegree ≤ δ ^ 14 ∧
          w061632 (N.coeff i) ≤ 2 ^ (δ ^ 312)) ∧
        (N.map (ev η)).eval (w312948 lam η) = 0

def w061403 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))
    (ξ : Fin 10 → F) (t : F) (N : Polynomial w028937) (n0 : ℤ), n0 ≠ 0 → N.coeff 0 = C n0 →
    (∀ w ∈ S, (∀ i, w.valuation F (ξ i) ≤ 1) ∧ Core.w034681 w t < 1 ∧
      Core.w034681 w ((N.map (ev ξ)).eval t) ≤ Core.w034681 w t) →
    ∑ w ∈ S, Real.log (Core.w034681 w t)⁻¹ / (Module.finrank ℚ F : ℝ) ≤ Real.log |(n0 : ℝ)|

def w562607 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (z δ : ℕ) (ξ : Fin 10 → F) (m : Fin 10 → w028937)
    (w871030 : Type) [Field w871030] [CharZero w871030] (η : Fin 10 → w871030), w802876 z δ ξ m η →
    ∀ (w : Fin 10), w.val + 1 = z → ∀ (l : w871030) (d : Fin 10 → Derivation ℚ w871030 w871030),
    (∀ i : Fin 10, i.val < z → w101243 z η (d i) i) → (∃ i : Fin 10, i.val < z ∧ d i l ≠ 0) →
    ∀ w314287 : w028937, w314287.vars ⊆ w515026 z → 0 < w314287.totalDegree →
      ∃ c : Fin 10 → ℕ, (∀ i, c i ≤ w314287.totalDegree + 1) ∧ (∀ i, w ≤ i → c i = 0) ∧
        w813283 w (bind₁ (w381272 w c) w314287) ∧
        ∀ d' : Derivation ℚ w871030 w871030, w101243 z (fun i => aeval η (w028712 w c i)) d' w → d' l ≠ 0

def w789793 : Prop :=
  ∀ (w927159 K : Type) [Field w927159] [CharZero w927159] [Field K] [Algebra w927159 K] (σ : K),
    Transcendental w927159 σ → FiniteDimensional (IntermediateField.adjoin w927159 {σ}) K →
    ∀ (N : Polynomial w927159) (ρ w225860 : ℕ), N ≠ 0 → N.natDegree ≤ w225860 →
      Module.finrank (IntermediateField.adjoin w927159 {σ}) K ≤ ρ →
      ∀ (ι : Type) [Fintype ι] (nu : ι → AddValuation K (WithTop ℤ)) (pi : ι → K),
        Function.Injective nu → (∀ j, w932045 (κ := w927159) σ (nu j) (pi j)) →
        (∀ j, 0 < nu j (Polynomial.aeval σ N)) → Fintype.card ι ≤ w225860 * ρ

def w392755 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (ι : Type) [Fintype ι]
    (nu : ι → AddValuation K (WithTop ℤ)), (∀ j (r : ℕ), r ≠ 0 → nu j (r : K) = 0) →
    ∀ (x : Fin 10 → K) (μ : ℕ), aeval x w085355 ≠ 0 →
      (∀ j, 0 < nu j (aeval x w085355) → ∃ i ∈ ({2, 3, 4} : Finset (Fin 5)),
        nu j (aeval x (w022117 μ i)) ≤ ((μ : ℤ) : WithTop ℤ)) →
      ∃ c : ℕ, c ≤ 3 * Fintype.card ι ∧ aeval x (w543063 μ c) ≠ 0 ∧ ∀ j,
        nu j (aeval x (w543063 μ c)) = min (nu j (aeval x w085355 ^ (μ + 1)))
            (({2, 3, 4} : Finset (Fin 5)).inf fun i => nu j (aeval x (w022117 μ i))) ∧
          nu j (aeval x (w543063 μ c)) ≤ nu j (aeval x w085355 ^ μ)

def w778853 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (z δ : ℕ) (ξ : Fin 10 → F) (lam m : Fin 10 → w028937),
    1024 ≤ δ → ∀ (w871030 : Type) [Field w871030] [CharZero w871030] (η : Fin 10 → w871030), w802876 z δ ξ m η →
    ∀ w : Fin 10, w.val + 1 = z → ∀ w314287 : w028937, w813283 w w314287 → w314287.totalDegree ≤ δ ^ 14 →
    w312948 lam η ≠ 0 →
    (∀ (nu : AddValuation w871030 (WithTop ℤ)) (π : w871030), w932045 (κ := w943568 z η) (η w) nu π →
      0 < nu (w312948 lam η) → ∃ i ∈ ({2, 3, 4} : Finset (Fin 5)),
        nu (aeval η (bind₁ lam (w022117 (w543874 δ) i)) / ((w543874 δ).factorial : w871030)) ≤
          (((w543874 δ : ℕ) : ℤ) : WithTop ℤ)) →
    ∃ c : ℕ, c ≤ 3 * δ ^ 24 ∧ aeval η (bind₁ lam (w543063 (w543874 δ) c)) ≠ 0 ∧
      ∀ (nu : AddValuation w871030 (WithTop ℤ)) (π : w871030), w932045 (κ := w943568 z η) (η w) nu π →
        0 < nu (aeval η w314287) →
          nu (aeval η (bind₁ lam (w543063 (w543874 δ) c))) = min (nu (w312948 lam η ^ (w543874 δ + 1)))
              (({2, 3, 4} : Finset (Fin 5)).inf fun i => nu (aeval η (bind₁ lam (w022117 (w543874 δ) i)))) ∧
            nu (aeval η (bind₁ lam (w543063 (w543874 δ) c))) ≤ nu (w312948 lam η ^ w543874 δ)

def w468464 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F) (z δ : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → w028937), 1024 ≤ δ → w960950 (w178212 y q) z δ ξ lam mu m →
    ∀ (w871030 : Type) [Field w871030] [CharZero w871030] (η : Fin 10 → w871030), w802876 z δ ξ m η →
    ∀ w : Fin 10, w.val + 1 = z → ∀ w314287 : w028937, w813283 w w314287 → w314287.totalDegree ≤ δ ^ 14 →
    ∀ c : ℕ, c ≤ 3 * δ ^ 24 → w312948 lam η ≠ 0 → aeval η (bind₁ lam (w543063 (w543874 δ) c)) ≠ 0 →
    (∀ (nu : AddValuation w871030 (WithTop ℤ)) (π : w871030), w932045 (κ := w943568 z η) (η w) nu π →
      0 < nu (aeval η w314287) →
        nu (aeval η (bind₁ lam (w543063 (w543874 δ) c))) ≤ nu (w312948 lam η ^ w543874 δ)) →
    ∃ w728383 : Polynomial w028937,
      (∀ n, (w728383.coeff n).vars ⊆ w515026 z) ∧ (∀ n ≤ w728383.natDegree, (w728383.coeff n).totalDegree + n ≤ δ ^ 43) ∧
      ∑ n ∈ Finset.range (w728383.natDegree + 1), w061632 (w728383.coeff n) ≤ 2 ^ (δ ^ 892) ∧
      w853463 w728383 η (w312948 lam η ^ w543874 δ) (aeval η (bind₁ lam (w543063 (w543874 δ) c))) = 0 ∧
      w896623 z w314287 w728383.leadingCoeff

def w441309 : Prop :=
  ∀ (z δ : ℕ) (w : Fin 10), w.val + 1 = z → 1024 ≤ δ →
    ∀ w314287 w277002 : w028937, w813283 w w314287 → w314287.totalDegree ≤ δ ^ 14 →
    w061632 w314287 ≤ 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14) →
    w277002.vars ⊆ w515026 z → w277002.totalDegree ≤ δ ^ 43 → w061632 w277002 ≤ 2 ^ (δ ^ 892) → w896623 z w314287 w277002 →
      ∃ α β' : w028937, α.vars ⊆ w515026 z ∧ β'.vars ⊆ w515026 z ∧ α * w314287 + β' * w277002 ≠ 0 ∧
        (α * w314287 + β' * w277002).vars ⊆ w515026 (z - 1) ∧
        α.totalDegree ≤ δ ^ 62 ∧ β'.totalDegree ≤ δ ^ 62 ∧
        (α * w314287 + β' * w277002).totalDegree ≤ δ ^ 62 ∧
        w061632 α ≤ 2 ^ (δ ^ 1530) ∧ w061632 β' ≤ 2 ^ (δ ^ 1530) ∧
        w061632 (α * w314287 + β' * w277002) ≤ 2 ^ (δ ^ 1530)

def w000689 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (y q : Fin 5 → F)
    (μ T' c : ℕ), 1 ≤ T' → q 0 - y 0 ≠ 0 → Core.v621234 w y q (T' + μ) →
      Core.w034681 w (((T' + μ).factorial : F) * aeval (w178212 y q) (w543063 μ c) / (q 0 - y 0) ^ μ -
          (q 0 - y 0) * (w220509 μ (T' + μ) c).eval₂ (ev (w178212 y q)) (q 0 - y 0)) ≤
        Core.w034681 w (q 0 - y 0) ^ T'

def w575491 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (y q : Fin 5 → F)
    (ξ : Fin 10 → F) (lam : Fin 10 → w028937), (∀ i, aeval ξ (lam i) = w178212 y q i) →
    (∀ i, w.valuation F (ξ i) ≤ 1) →
    ∀ (μ T' c : ℕ) (N w728383 : Polynomial w028937) (α β' : w028937), q 0 - y 0 ≠ 0 →
      (N.map (ev ξ)).eval (q 0 - y 0) = 0 →
      w853463 w728383 ξ ((q 0 - y 0) ^ μ) (aeval (w178212 y q) (w543063 μ c)) = 0 →
      Core.w034681 w (((T' + μ).factorial : F) * aeval (w178212 y q) (w543063 μ c) / (q 0 - y 0) ^ μ -
          (q 0 - y 0) * (w220509 μ (T' + μ) c).eval₂ (ev (w178212 y q)) (q 0 - y 0)) ≤
        Core.w034681 w (q 0 - y 0) ^ T' →
      Core.w034681 w (((w371478 lam μ T' c N w728383 α β').map (ev ξ)).eval (q 0 - y 0)) ≤
        Core.w034681 w (q 0 - y 0) ^ T'

def w900958 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F) (z δ K : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → w028937), 1024 ≤ K → K ≤ δ → w960950 (w178212 y q) z δ ξ lam mu m →
    ∀ w : Fin 10, w.val + 1 = z → ∀ c1 : Fin 10 → ℕ, (∀ i, c1 i ≤ δ ^ 14 + 1) →
    ∀ (c : ℕ) (N w728383 : Polynomial w028937) (α β' : w028937), c ≤ 3 * δ ^ 24 →
      w813283 w (N.coeff 0) → N.natDegree ≤ w957363 δ →
      (∀ i, (N.coeff i).vars ⊆ w515026 z ∧ (N.coeff i).totalDegree ≤ δ ^ 14 ∧
        w061632 (N.coeff i) ≤ 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14)) →
      (∀ n, (w728383.coeff n).vars ⊆ w515026 z) → (∀ n ≤ w728383.natDegree, (w728383.coeff n).totalDegree + n ≤ δ ^ 43) →
      ∑ n ∈ Finset.range (w728383.natDegree + 1), w061632 (w728383.coeff n) ≤ 2 ^ (δ ^ 892) →
      α.vars ⊆ w515026 z → β'.vars ⊆ w515026 z → α.totalDegree ≤ δ ^ 62 → β'.totalDegree ≤ δ ^ 62 →
      w061632 α ≤ 2 ^ (δ ^ 1530) → w061632 β' ≤ 2 ^ (δ ^ 1530) →
      (α * N.coeff 0 + β' * w728383.leadingCoeff).vars ⊆ w515026 (z - 1) →
      0 < (α * N.coeff 0 + β' * w728383.leadingCoeff).totalDegree →
      (α * N.coeff 0 + β' * w728383.leadingCoeff).totalDegree ≤ δ ^ 62 →
      (N.map (ev ξ)).eval (q 0 - y 0) = 0 →
      ∃ T' w109557 : ℕ, 1 ≤ w109557 ∧ T' = K * w109557 ∧ T' ≤ δ ^ 673 ∧
        ∃ w409063 : w028937, w409063 ≠ 0 ∧ w409063.vars ⊆ w515026 z ∧ w409063.totalDegree ≤ w109557 ∧
          w632472 (bind₁ (w028712 w c1) w409063) (v821188 δ) ∧
          ∀ p : HeightOneSpectrum (𝓞 F), (∀ i, p.valuation F (ξ i) ≤ 1) →
            Core.w034681 p (((w371478 lam (w543874 δ) T' c N w728383 α β').map (ev ξ)).eval (q 0 - y 0)) ≤
              Core.w034681 p (q 0 - y 0) ^ T' →
            Core.w034681 p (aeval ξ w409063) ≤ Core.w034681 p (q 0 - y 0) ^ T'

def w558764 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F) (ξ : Fin 10 → F) (δ : ℕ)
    (lam mu : Fin 10 → w028937), w568816 δ lam mu → (∀ i, aeval ξ (lam i) = w178212 y q i) →
    ∀ (K w109557 T' : ℕ) (w409063 : w028937) (S : Finset (HeightOneSpectrum (𝓞 F))),
      1 ≤ K → K ≤ δ → 1 ≤ w109557 → T' = K * w109557 → w409063.totalDegree ≤ w109557 → w632472 w409063 (v821188 δ) →
      aeval ξ w409063 ≠ 0 → (∀ w ∈ S, Core.w034681 w (aeval ξ w409063) ≤ Core.w034681 w (q 0 - y 0) ^ T') →
      ∑ w ∈ S, Real.log (Core.w034681 w (q 0 - y 0))⁻¹ / (Module.finrank ℚ F : ℝ) ≤
        Height.logHeight (Core.w291968 y q) / (Module.finrank ℚ F : ℝ) / (K : ℝ) +
          2 * (v821188 δ : ℝ)

def w544509 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F), w767388 y → w767388 q → q 0 - y 0 ≠ 0 →
    ∀ K : ℕ, 1024 ≤ K → ∀ (z δ : ℕ) (ξ : Fin 10 → F) (lam mu m : Fin 10 → w028937),
      K ≤ δ → δ ≤ K ^ (50000 ^ 10) → w960950 (w178212 y q) z δ ξ lam mu m → w597018 z δ ξ →
      (∀ i, w061632 (lam i) ≤ 2 ^ δ ∧ w061632 (mu i) ≤ 2 ^ δ) →
      (∀ j : Fin 10, z ≤ j.val → w061632 (m j) ≤ 2 ^ δ) →
        v818239 (y 0) ≤ (Core.w229605 K : ℝ) ∨ Core.w426908 y (Core.w229605 K) ∨
          ∀ S : Finset (HeightOneSpectrum (𝓞 F)), (∀ w ∈ S, ∀ T ≤ Core.w229605 K, Core.v621234 w y q T) →
            ∑ w ∈ S, Real.log (Core.w034681 w (q 0 - y 0))⁻¹ / (Module.finrank ℚ F : ℝ) ≤
              Height.logHeight (Core.w291968 y q) / (Module.finrank ℚ F : ℝ) / (K : ℝ) +
                (Core.w229605 K : ℝ)

theorem w971047 (h2 : v297605) (h5 : w544509) : Core.Core := by
  intro F _ _ y q hy hq ht K hK
  obtain ⟨z, δ, w750954, w790760, ξ, lam, mu, m, hS, hG, hm, hlm⟩ := h2 F (w178212 y q) K hK
  exact h5 F y q hy hq ht K hK z δ ξ lam mu m w750954 w790760 hS hG hlm hm

end

end w733392.X
