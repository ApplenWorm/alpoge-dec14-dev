module
public import P.M24128
public import P.M92227

@[expose] public section

noncomputable section

namespace w439130.w611278

open NumberField Module IsDedekindDomain MvPolynomial

variable {g M : ℕ}

section w874488

variable {L F : Type} [Field L] [Field F] [Algebra L F]

def w837537 (hM : 0 < M) (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F)
    (b : w935068 g M) : Subalgebra L (w508860 hM ρ) :=
  Algebra.adjoin L ({k | IsAlgebraic L k} ∪
    Set.range fun c => w944897 hM ρ c / w944897 hM ρ b)

def w353274 [NumberField L] (hM : 0 < M)
    (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F) (b : w935068 g M) :
    Subring (w508860 hM ρ) :=
  Subring.closure ({k | ((algebraMap L (w508860 hM ρ)).comp
      (algebraMap (𝓞 L) L)).IsIntegralElem k} ∪
    Set.range fun c => w944897 hM ρ c / w944897 hM ρ b)

def w325040 (hM : 0 < M) (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F)
    (b : w935068 g M) (I : Fin g → w935068 g M) :
    ⋀[w508860 hM ρ]^g Ω[w508860 hM ρ⁄L] :=
  exteriorPower.ιMulti _ g fun j =>
    KaehlerDifferential.D L _ (w944897 hM ρ (I j) / w944897 hM ρ b)

end w874488

def w387986 {L K : Type} [Field L] [Field K] [Algebra L K] (S : Subring K) (c : K)
    (ω : ⋀[K]^g Ω[K⁄L]) : Prop :=
  ∃ (n : ℕ) (a : Fin n → K) (u : Fin n → Fin g → Kˣ), (∀ j, a j ∈ S) ∧
    ω = c • ∑ j, a j • exteriorPower.ιMulti K g
      (fun i => ((u j i : K)⁻¹) • KaehlerDifferential.D L K (u j i))

namespace w219925

variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] (m : w219925 L K g)

def w811689 : Prop :=
  ∃ c : L, c ≠ 0 ∧ ∀ (L' : Type) [Field L'] [NumberField L'] [Algebra L L'] (K' : Type) [Field K']
    [Algebra L K'] [Algebra L' K'] [Algebra K K'] [IsScalarTower L L' K'] [IsScalarTower L K K']
    (w' : HeightOneSpectrum (𝓞 L')) (O : ValuationSubring K'),
    (∀ c' : L', w'.valuation L' c' ≤ 1 → algebraMap L' K' c' ∈ O) →
      w052957 O (algebraMap L K' c) (m.w876779 L' K')

def w113566 : Prop :=
  ∃ (c : L) (n : ℕ) (S : Fin n → Subring K), c ≠ 0 ∧
    (∀ O : ValuationSubring K, (∀ a : 𝓞 L, algebraMap L K a ∈ O) → ∃ k, S k ≤ O.toSubring) ∧
    ∀ k, w387986 (S k) (algebraMap L K c) (m.w876779 L K)

end w219925

def w487393 : Prop :=
  ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    (w : HeightOneSpectrum (𝓞 L)) (w' : HeightOneSpectrum (𝓞 L')), w886516 w w' →
    ∀ c : L, w823236 w w' (algebraMap L L' c) = w823236 w w c

def w277865 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), w137641 τ →
    ∀ c : w935068 g M, ∃ z : Fin g → ℂ, w304546 M τ z c ≠ 0

def w852045 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ), w137641 τ →
    ∀ (L : Type) [Field L] (i : L →+* ℂ) (F : Type) [Field F] [Algebra L F]
      (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F), w099430 L i τ M F ρ →
        ∀ c, w944897 hM ρ c ≠ 0

def w056412 : Prop := w277865 → w852045

def w813155 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ), w137641 τ →
    ∀ (L : Type) [Field L] (i : L →+* ℂ) (F : Type) [Field F] [Algebra L F]
      (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F), w099430 L i τ M F ρ →
        ∀ O : ValuationSubring (w508860 hM ρ), ∃ b, ∀ c,
          w944897 hM ρ c / w944897 hM ρ b ∈ O

def w642871 : Prop := w852045 → w813155

def w917187 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : w935068 g M → L),
      w046480 i (w667951 M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F),
        w099430 L i τ M F ρ → ∀ m : w219925 L (w508860 hM ρ) g, m.v703907 →
          ∀ b, ∃ (n : ℕ) (a : Fin n → w508860 hM ρ)
            (I : Fin n → Fin g → w935068 g M), (∀ j, a j ∈ w837537 hM ρ b) ∧
              m.w876779 L (w508860 hM ρ) = ∑ j, a j • w325040 hM ρ b (I j)

def w120137 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : w935068 g M → L),
      w046480 i (w667951 M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F),
        w099430 L i τ M F ρ → ∀ m : w219925 L (w508860 hM ρ) g, m.v703907 →
          ∃ c : L, c ≠ 0 ∧ ∀ b, w387986 (w353274 hM ρ b)
            (algebraMap L (w508860 hM ρ) c) (m.w876779 L (w508860 hM ρ))

def w991173 : Prop := w852045 → w917187 → w120137

def w403453 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : w935068 g M → L),
      w046480 i (w667951 M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F),
        w099430 L i τ M F ρ → ∀ m : w219925 L (w508860 hM ρ) g, m.v703907 →
          m.w113566

def w885533 : Prop := w813155 → w120137 → w403453

def w991204 : Prop :=
  ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : w219925 L K g),
    m.w113566 → m.w811689

def w109744 : Prop :=
  ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : w219925 L K g),
    m.w811689 → ∃ c : L, c ≠ 0 ∧
      ∀ w : HeightOneSpectrum (𝓞 L), m.w229363 w ≤ (w823236 w w c : EReal)

def w149253 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : w935068 g M → L),
      w046480 i (w667951 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      w211016 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F),
        w099430 L i τ M F ρ → ∀ m : w219925 L (w508860 hM ρ) g, m.v703907 →
          ∀ᶠ w in Filter.cofinite, 0 ≤ m.w229363 w

def w286548 : Prop :=
  ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : w219925 L K g),
    (∃ c : L, c ≠ 0 ∧ ∀ w, m.w229363 w ≤ (w823236 w w c : EReal)) →
    (∀ᶠ w in Filter.cofinite, 0 ≤ m.w229363 w) → (Function.support m.w229363).Finite

def w667731 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : w935068 g M → L),
      w046480 i (w667951 M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F),
        w099430 L i τ M F ρ → ∀ m : w219925 L (w508860 hM ρ) g, m.v703907 →
          ∃ c : L, c ≠ 0 ∧ ∀ w, m.w229363 w ≤ (w823236 w w c : EReal)

def w882261 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : w935068 g M → L),
      w046480 i (w667951 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      w211016 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F),
        w099430 L i τ M F ρ → ∀ m : w219925 L (w508860 hM ρ) g, m.v703907 →
          (∃ c : L, c ≠ 0 ∧ ∀ w, m.w229363 w ≤ (w823236 w w c : EReal)) ∧
          (Function.support m.w229363).Finite

end w439130.w611278
