import P.M92955

noncomputable section

namespace w439130.w893729.w657597

open Module w902588 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

def w524132 : Prop := w505218 fun L Ω K _ _ _ _ _ t _ B => ∀ P, 0 < B P P → 0 < B (v892529 K t) P → w618655 L Ω P

def w303889 : Prop := w505218 fun _ _ K _ _ _ _ _ t _ B => ∀ D, B (v892529 K t) D = 0 → B D D ≤ 0

def v945916 : Prop := w429653 fun L Ω K _ _ _ _ _ _ _ => ∀ (W W' : Type) [AddCommGroup W] [Module K W]
  [Module.Finite K W] [AddCommGroup W'] [Module K W'] (G : Finset W) (A' : Submodule K W) (π : W →ₗ[K] W'),
  ∃ (G' : Finset W') (E : v445937 K), (Submodule.span K (G : Set W) = ⊤ → Submodule.span K (G' : Set W') = A'.map π) ∧
    ∀ A, ∀ w ∈ A', ∀ M, A' ⊓ LinearMap.ker π ≤ A → A ≤ A' →
      (v155653 L Ω G A w M ↔ v155653 L Ω G' (A.map π) (π w) (M + E))

def w560578 : Prop := w505218 fun L Ω K _ _ _ _ _ _ _ B => ∀ (W : Type) [AddCommGroup W] [Module K W]
  [Module.Finite K W] (G : Finset W) (A : Submodule K W) (w w' : W) (M₁ M₂ N₁ N₂ : v445937 K), v155653 L Ω G A w M₁ →
  v155653 L Ω G (A ⊔ K ∙ w) w' M₂ → v155653 L Ω G A w' N₁ → v155653 L Ω G (A ⊔ K ∙ w') w N₂ →
    w694117 L Ω (M₁ + M₂) (N₁ + N₂) ∧ B M₁ M₁ + B M₂ M₂ = B N₁ N₁ + B N₂ N₂

def w065119 : Prop := w505218 fun L Ω K _ _ _ _ _ _ _ B => ∀ (W : Type) [AddCommGroup W] [Module K W]
  [Module.Finite K W] (G : Finset W) (D : v445937 K), Submodule.span K (G : Set W) = ⊤ → ∃ c ch, w056596 L Ω B G D c ch

def w873205 (p : ∀ (L Ω K W : Type) [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] [AddCommGroup W]
    [Module K W], Ω → K → (v445937 K →ₗ[ℚ] v445937 K →ₗ[ℚ] ℝ) → Finset W → v445937 K → (Submodule K W → v445937 K) →
    (Submodule K W → ℝ) → Prop) : Prop := w505218 fun L Ω K _ _ _ _ _ t x B => ∀ (W : Type) [AddCommGroup W]
  [Module K W] [Module.Finite K W] (G : Finset W) D c ch, w056596 L Ω B G D c ch → p L Ω K W t x B G D c ch

def v476997 : Prop := w873205 fun L Ω K W _ _ _ _ _ _ _ _ _ B _ _ c ch => ∀ A A' : Submodule K W, A ≤ A' →
  ∃ (r : ℕ) (G' : Finset (Fin r → K)) (D' : v445937 K) (j : Submodule K (Fin r → K) → Submodule K W),
    w056596 L Ω B G' D' (fun C => c (j C) - c A) (fun C => ch (j C) - ch A) ∧ j ⊤ = A' ∧
    ∀ C, A ≤ j C ∧ j C ≤ A' ∧ finrank K (j C) = finrank K A + finrank K C

def w469187 : Prop := w873205 fun L Ω K W _ _ _ _ _ _ _ _ _ B G D c ch => ∀ (ρ : ℕ) (o : w078915 (Fin ρ))
  (e : Basis (Fin ρ) K W) M, (∀ i j, w790937 o i j ↔ i < j) → v887503 L Ω o G e M →
    w900565 L Ω (c ⊤) (∑ i, (M i - D)) ∧ ch ⊤ = ∑ i, B (M i - D) (M i - D)

def v173046 : Prop := ∀ (K W : Type) [Field K] [AddCommGroup W] [Module K W] [Module.Finite K W]
  (p : Submodule K W → W → Prop), (∀ A, A ≠ ⊤ → ∃ w, w ∉ A ∧ p A w) → ∀ ρ, finrank K W = ρ →
    ∃ e : Basis (Fin ρ) K W, ∀ i, p (.span K (e '' {j | j < i})) (e i)

def w166036 : Prop := w505218 fun _ Ω K _ _ _ _ _ t x B => ∀ (D : v445937 K) (l : w267866 Ω x → ℝ≥0),
  (∀ (p : w267866 Ω x) u, p.1.valuationSubring.valuation u = v115716 D p.1.valuationSubring → p.1 u = l p) →
    B (v892529 K t) D = -v463997 fun p => w553964 (l p)

def w597018 : Prop := w873205 fun _ Ω K W _ _ _ _ _ _ _ t x B G D c _ => ∀ A : Submodule K W,
  B (v892529 K t) (c A) + finrank K A * B (v892529 K t) D = w180682 (fun p : w267866 Ω x => v386819 p.1 (G : Set W)) A

def v721114 : Prop := w873205 fun _ _ K W _ _ _ _ _ _ _ t _ B _ _ c _ => (∃ C : ℝ, ∀ A, B (v892529 K t) (c A) ≤ C) ∧
  ∀ A : Submodule K W, A ≠ ⊤ → ∀ ε : ℝ, 0 < ε → ∃ w, w ∉ A ∧
    B (v892529 K t) (c ⊤ - c A) ≤ v857391 A ⊤ * (B (v892529 K t) (c (A ⊔ K ∙ w) - c A) + ε)

def w816985 : Prop := w505218 fun L Ω K _ _ _ _ _ t x B => w234578 L Ω K fun _ σ _ _ _ _ G e M => ∀ (μ : v445937 K)
  (δ T : ℚ), ∑ i, M i = (Fintype.card σ : ℚ) • μ → (∀ i, 0 < B (v892529 K t) (M i - μ) + δ) → 0 ≤ δ → 0 ≤ T →
    2 * Fintype.card σ * (Fintype.card σ + 1) * δ * T < ∑ i, B (M i - μ) (M i - μ) → ∃ m : ℕ, 0 < m ∧ ∃ φ, φ ≠ 0 ∧
      ∀ V, Over L Ω V → v735472 G e m ((m : ℚ) • (δ • v510590 K ({1, x} : Finset K) - T • v892529 K t - μ)) V φ

def w527306 : Prop := w873205 fun _ _ K W _ _ _ _ _ _ _ t _ B _ _ c ch => (∀ A : Submodule K W,
  finrank K W * B (v892529 K t) (c A) ≤ finrank K A * B (v892529 K t) (c ⊤)) → finrank K W * ch ⊤ ≤ B (c ⊤) (c ⊤)

def v028199 : Prop := ∀ a b c u v C : ℝ, 0 < 3 * a + c → 0 < u → v < u → ∃ m k : ℕ, 0 < m ∧ k ≤ m ∧ ∃ s : ℝ,
  (s = 1 ∨ s = -1) ∧ (∀ j : ℕ, j ≤ k → C ≤ s * m * u + (2 * j - m) * v) ∧ C * (m + 1) * (k + 1) <
    ∑ j ∈ Finset.range (k + 1), (m ^ 2 * a + 2 * s * m * (2 * j - m) * b + (2 * j - m) ^ 2 * c)

def w727458 : Prop := w505218 fun L Ω K _ _ _ _ _ t _ B => ∀ (W : Type) [AddCommGroup W] [Module K W]
  (o : w078915 (Fin 2)) (G : Finset W) (e : Basis (Fin 2) K W) M, w790937 o 0 1 → v887503 L Ω o G e M → ∀ X,
  0 < B (v892529 K t) X → B (v892529 K t) (M 1 - M 0) < 2 * B (v892529 K t) X → 0 < 12 * B X X + B (M 1 - M 0) (M 1 - M 0) →
    ∃ m : ℕ, 0 < m ∧ ∃ X', (X' = X ∨ X' = -X) ∧ ∃ φ, φ ≠ 0 ∧
      ∀ V, Over L Ω V → v735472 G e m ((m : ℚ) • (X' - (1 / 2 : ℚ) • (M 0 + M 1))) V φ

def w966068 : Prop := w873205 fun L Ω K W _ _ _ _ _ _ _ t _ B _ _ c ch => ∀ X, finrank K W = 2 → 0 < B (v892529 K t) X →
  B (c ⊤) (c ⊤) - 2 * ch ⊤ < 12 * B X X → ∃ m : ℕ, 0 < m ∧ ∃ l : Fin m → Submodule K W, (∀ i, finrank K (l i) = 1) ∧
    (w618655 L Ω (∑ i, c (l i) - (m : ℚ) • ((1 / 2 : ℚ) • c ⊤ - X)) ∨
      w618655 L Ω (∑ i, c (l i) - (m : ℚ) • ((1 / 2 : ℚ) • c ⊤ + X)))

def w227540 : Prop := w873205 fun L Ω K W _ _ _ _ _ _ _ t x B G D c _ => v820467 L t x G D → ∀ (l : Submodule K W) P,
  finrank K l = 1 → w618655 L Ω (c l - P) → 0 < B (v892529 K t) P → B P P ≤ 0

def w613693 : Prop := w873205 fun L Ω K W _ _ _ _ _ _ _ _ _ B G D c _ => ∀ (ρ : ℕ) (e : Basis (Fin ρ) K W) M H,
  w652623 L Ω G e M → (∀ i, 0 ≤ B H (M i - D)) → (∀ E, w618655 L Ω E → 0 ≤ B H E) → ∀ A, B H (c A) ≤ B H (c ⊤)

def w860663 : Prop := w429653 fun L Ω K _ _ _ _ _ _ _ => ∀ (W : Type) [AddCommGroup W] [Module K W] (ρ : ℕ)
  (G : Finset W) (e : Basis (Fin ρ) K W) (o : w078915 (Fin ρ)) M, (∀ i j, w790937 o i j ↔ i < j) →
    (w175802 L Ω G e M ↔ v887503 L Ω o G e M) ∧ (v887503 L Ω o G e M → Submodule.span K (G : Set W) = ⊤)

def w987206 : Prop := w930170 → v768034 → w524132
def w186577 : Prop := w042895 → w524132 → w303889
def w038364 : Prop := Sub → v945916
def w775438 : Prop := w930170 → v945916 → w725573 → v905648 → w560578
def w847242 : Prop := w436811 → w560578 → w065119
def w525086 : Prop := v945916 → v476997
def w623912 : Prop := w469187
def w525265 : Prop := v173046
def w023335 : Prop := Base → w533583 → v265048 → w166036
def w045873 : Prop := Base → v100803 → w436811 → w166036 → w597018
def w848932 : Prop := Base → v100803 → w597018 → v721114
def w986129 : Prop := w042895 → v778745 → v768034 → w816985
def w165055 : Prop := w042895 → w930170 → w436811 → v173046 → w469187 → v721114 → w099890 → w816985 → w527306
def w625959 : Prop := v028199
def w840550 : Prop := v028199 → v768034 → w727458
def w889274 : Prop := w930170 → w436811 → v173046 → w469187 → v721114 → w272108 → w727458 → w966068
def w436924 : Prop := w436811 → w524132 → w227540
def w335795 : Prop := w436811 → w613693
def w670263 : Prop := w860663
def w117898 : Prop := w930170 → w436811 → w860663 → w324180
def w505620 : Prop := w803167 → w042895 → w303889 → w930170 → w436811 → w860663 → w065119 → v476997 → w469187 → v721114 →
  w527306 → w966068 → w227540 → w613693 → w904736

end w439130.w893729.w657597
