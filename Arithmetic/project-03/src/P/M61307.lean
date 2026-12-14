module
public import P.M40813

@[expose] public section

noncomputable section
namespace w439130.w611278.w681870.w217716
open NumberField IsDedekindDomain Module
open scoped Nat

def w612347 {g M : ℕ} {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F) (δ : ℕ) {L' : Type} [Field L']
    [NumberField L'] (K' : Type) [Field K'] [Algebra L' K'] [Algebra (w508860 hM ρ) K']
    (w' : HeightOneSpectrum (𝓞 L')) : Prop :=
  ∃ (a : Fin (g + 1) → w935068 g M → L') (u₀ : Fin g → L') (r : ℕ)
    (O : Subalgebra (𝓞 L') K'),
    r ^ g ∣ δ ! ^ (6 * g) ∧ (∀ j c, w'.valuation L' (a j c) ≤ 1) ∧
    w587932 hM ρ (a 0) ≠ (0 : K') ∧
    (∀ c, algebraMap (w508860 hM ρ) K' (w944897 hM ρ c) /
      w587932 hM ρ (a 0) ∈ O) ∧
    w449565 w' O fun i => (w587932 hM ρ (a i.succ) / w587932 hM ρ (a 0) -
      algebraMap L' K' (u₀ i)) / r

def w115538 : Prop := w265787 →
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (y : w935068 g M → L)
    (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F)
    (m m₀ : w219925 L (w508860 hM ρ) g) (a : L) (N₁ δ : ℕ),
    y ≠ 0 → w929921 hM ρ y m₀ N₁ →
    m.v489398 = algebraMap L (w508860 hM ρ) a • m₀.v489398 →
    (∀ x : w508860 hM ρ, IsAlgebraic L x → x ∈ Set.range (algebraMap L _)) →
    ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K']
      [Algebra (w508860 hM ρ) K'] (j : L →+* L'),
      w765773 j (algebraMap L (w508860 hM ρ)) (algebraMap L' K')
        (algebraMap (w508860 hM ρ) K') →
      ∀ w' : HeightOneSpectrum (𝓞 L'), w612347 hM ρ δ K' w' →
      ∀ c ∈ w170831 L' (𝓞 L') (m.w876779 L' K'), ∃ b,
        w'.valuation L' (c * j (a * (N₁ * δ ! ^ (6 * g) : ℕ))) ≤ w'.valuation L' (j (y b)) ^ 2

def w039529 : Prop := w158056 → w299788 → w654008 →
  w398652 → ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (F : Type) [Field F]
    [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F) (δ : ℕ),
    ρ (.X (w450659 hM)) ≠ 0 → w035057 hM ρ δ →
    (∀ x : w508860 hM ρ, IsAlgebraic L x → x ∈ Set.range (algebraMap L _)) →
    (∃ x : Fin g → w508860 hM ρ, IsTranscendenceBasis L x) →
    ∃ S : Finset (HeightOneSpectrum (𝓞 L)),
      v133500 L (w508860 hM ρ) fun L' K' _ _ _ _ _ => ∀ j : L →+* L',
        (algebraMap L' K').comp j =
          (algebraMap (w508860 hM ρ) K').comp (algebraMap L (w508860 hM ρ)) →
        ∀ w' : HeightOneSpectrum (𝓞 L'), (∀ w ∈ S, ¬@w886516 L L' _ _ _ _ j.toAlgebra w w') →
          w612347 hM ρ δ K' w'

def w796349 : Prop := w299788 → w398652 → w871206 → w925623 → ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (F : Type) [Field F]
    [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F) (δ : ℕ),
    ρ (.X (w450659 hM)) ≠ 0 → w035057 hM ρ δ →
    (∀ x : w508860 hM ρ, IsAlgebraic L x → x ∈ Set.range (algebraMap L _)) →
    (∃ x : Fin g → w508860 hM ρ, IsTranscendenceBasis L x) →
    ∀ w : HeightOneSpectrum (𝓞 L),
      v133500 L (w508860 hM ρ) fun L' K' _ _ _ _ _ => ∀ j : L →+* L',
        (algebraMap L' K').comp j =
          (algebraMap (w508860 hM ρ) K').comp (algebraMap L (w508860 hM ρ)) →
        ∀ w' : HeightOneSpectrum (𝓞 L'), @w886516 L L' _ _ _ _ j.toAlgebra w w' →
          w612347 hM ρ δ K' w'

def w706296 : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (P : ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] [Algebra K K'],
    (L →+* L') → HeightOneSpectrum (𝓞 L') → Prop) (S : Finset (HeightOneSpectrum (𝓞 L))),
  v133500 L K (fun L' K' _ _ _ _ _ => ∀ j : L →+* L',
    (algebraMap L' K').comp j = (algebraMap K K').comp (algebraMap L K) →
    ∀ w' : HeightOneSpectrum (𝓞 L'), (∀ w ∈ S, ¬@w886516 L L' _ _ _ _ j.toAlgebra w w') →
      P L' K' j w') →
  (∀ w ∈ S, v133500 L K fun L' K' _ _ _ _ _ => ∀ j : L →+* L',
    (algebraMap L' K').comp j = (algebraMap K K').comp (algebraMap L K) →
    ∀ w' : HeightOneSpectrum (𝓞 L'), @w886516 L L' _ _ _ _ j.toAlgebra w w' → P L' K' j w') →
  v133500 L K fun L' K' _ _ _ _ _ => ∀ j : L →+* L',
    (algebraMap L' K').comp j = (algebraMap K K').comp (algebraMap L K) →
    ∀ w' : HeightOneSpectrum (𝓞 L'), P L' K' j w'

end w439130.w611278.w681870.w217716
