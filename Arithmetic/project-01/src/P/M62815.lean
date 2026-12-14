import P.M78502

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module

namespace w341306.w618655

def w726491 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (n d : ℕ), 3 ≤ d → ∀ (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))),
  ∃ T : Finset (MvPolynomial (Fin n) ((S : Set (HeightOneSpectrum (𝓞 K))).integer K)),
    (T.card : ℝ) ≤ Real.exp ((2 * finrank ℚ K) ^ G (n + d) * v966035 S) ∧ ∀ F, F.IsHomogeneous d → w209013 F →
      ∃ F₀ ∈ T, ∃ g : GL (Fin n) ((S : Set (HeightOneSpectrum (𝓞 K))).integer K), F = subst g.val F₀

def w486896 : Prop := ∀ (n d : ℕ), 3 ≤ d → ∀ (K : Type) [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K))),
  S.Finite → ∀ D : S.integer K, D ≠ 0 → ∃ T : Set (MvPolynomial (Fin n) (S.integer K)), T.Finite ∧
    ∀ F : MvPolynomial (Fin n) (S.integer K), F.IsHomogeneous d →
      (∀ i, ∃ N : ℕ, D • (X i : MvPolynomial (Fin n) (S.integer K)) ^ N ∈
        Ideal.span (insert F (Set.range fun j => pderiv j F))) →
      ∃ F₀ ∈ T, ∃ g : GL (Fin n) (S.integer K), F = subst g.val F₀

end w341306.w618655
