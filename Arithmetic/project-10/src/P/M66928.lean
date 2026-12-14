module
public import P.M53050
public import P.M91306
public import P.M92196
public import P.M27679

@[expose] public section

namespace w387988

open w351061 w439130.w759970 Real Module NumberField Height UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

noncomputable def w707298 (ε K : ℝ) (N : ℕ) : ℝ :=
  6 * (K * (36 * (N : ℝ)) ^ (1 + ε)) ^ (1 / (2 * (1 - 5 * ε)))

def w389280 : Prop :=
  ∀ (M : ℕ) (w : ℍ → ℂ), 1 ≤ M → w292935 w → (∀ τ : ℍ, w (w851535 M • τ) = w τ) →
    ∀ (m : ℕ) (γ : Fin m → SL(2, ℤ)), ¬ {τ : ℍ | Function.Injective fun i => w (γ i • τ)}.Countable →
      (m : ℝ) ≤ 200 * (M : ℝ) ^ 2 * log (2 * M)

def w339757 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ),
    W.Δ ≠ 0 → w266749 (W.map (Int.castRingHom ℂ)) L → 1 ≤ M → w352087 W a →
    w669086 f a → ∃ c : ℕ, 1 ≤ c ∧ (c : ℝ) ≤ 200000 * log (2 * M) ∧ w486777 (Gamma0 M) a c L

def w076697 : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → w669086 f a → w041862 a →
    w105180 f ≤ 10 * M * (1 + log M) ^ 4

def w106359 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2),
    w868674 W L f → ∃ c D : ℕ, 1 ≤ c ∧ w486777 (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
      w822249 (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧
      (D : ℝ) ≤ 10 ^ 14 * M * (1 + log M) ^ 6 * w019674 (W.map (Int.castRingHom ℂ)) ^ (1 / 6 : ℝ)

def w961907 : Prop :=
  ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → w481361 ε K → ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
    w588313 W →
      w019674 (W.map (Int.castRingHom ℂ)) ^ (1 / 12 : ℝ) ≤ w707298 ε K (w445573 W)

def w501610 : Prop :=
  w326980 → ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → w481361 ε K →
    ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → w588313 W →
      ∃ (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (c D : ℕ), w868674 W L f ∧
        M ∣ 1728 * w445573 W ∧ 1 ≤ c ∧ w486777 (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
        w822249 (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧
        (D : ℝ) ≤ 10 ^ 18 * w445573 W * (9 + log (w445573 W)) ^ 6 *
          w707298 ε K (w445573 W) ^ 2

def w082114 : Prop :=
  ∀ (r M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ), 1 ≤ M → w669086 f a →
    w041862 a → w682200 a G → w917580 f → ‖iteratedDeriv r G 1‖ ≤
      r.factorial * 10 ^ 4 * 4 ^ r * (M : ℝ) ^ (1 / 4 : ℝ) * (1 + log M) ^ (r + 1)

def w543216 : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ), 1 ≤ M → w669086 f a →
    w041862 a → w682200 a G → ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 →
      ‖G s‖ ≤ exp (100 * (1 + |s.im| + log M))

def w482400 (r n : ℕ) : ℕ :=
  r.factorial * (1000 * (n + 1)) ^ r * 3 ^ ((10 ^ 20 * (n + 1) ^ 2) ^ (2000 * (n + 1)))

def w289579 : Prop :=
  ∀ (r n : ℕ) (G : ℂ → ℂ) (m : ℝ), 0 ≤ m → Differentiable ℂ G → (∀ s : ℂ, 1 < s.re → G s ≠ 0) →
    (∀ s : ℂ, 4 ≤ s.re → ‖G s - 1‖ ≤ 1 / 2) →
    (∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 → ‖G s‖ ≤ exp (100 * (1 + |s.im| + m))) →
      ‖iteratedDeriv r G 1‖ ≤ w482400 r n * exp (m / (n + 1))

def w401524 {M : ℕ} (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (r : ℕ) (B : ℝ) : Prop :=
  (w917580 f ∧ B = r.factorial * 10 ^ 4 * 4 ^ r * (M : ℝ) ^ (1 / 4 : ℝ) * (1 + log M) ^ (r + 1)) ∨
    ((∀ s : ℂ, 1 < s.re → G s ≠ 0) ∧ ∃ n : ℕ, B = w482400 r n * (M : ℝ) ^ (1 / (n + 1) : ℝ))

def w848177 : Prop :=
  ∀ (ε K c : ℝ) (t : ℕ), 0 < ε → ε < 1 / 5 → 1 ≤ K → w481361 ε K → 0 < c →
    (∀ A B : ℤ, w160820 A B ≠ 0 → w102580 A B → ∀ P : w131508 A B, ¬ IsOfFinAddOrder P →
      c * w444119 A B ≤ w633609 P) →
    (∀ A B : ℤ, w160820 A B ≠ 0 → ∀ s : Finset (w131508 A B), (∀ P ∈ s, IsOfFinAddOrder P) →
      s.card ≤ t) →
    ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ)
      (r k : ℕ) (B : ℝ), w868674 W L f → w682200 (W.baseChange ℚ).LFunction G →
      w401524 f G r B → ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
        ‖iteratedDeriv r G 1‖ * (w263570 (W.baseChange ℚ) : ℝ) ^ 2 ≤
          3 * (t : ℝ) ^ 2 * (4 / 3) ^ (k * k) * (2 / c) ^ k * B * w707298 ε K (w445573 W) *
            w822358 (W.map (Int.castRingHom ℝ)) * v292456 (W.baseChange ℚ) P ∧
        ∃ Q : Fin k → (W.baseChange ℚ).toAffine.Point,
          Submodule.span ℤ (Set.range Q) = Submodule.span ℤ (Set.range P) ∧ ∀ i,
            w663271 (W.baseChange ℚ) (Q i) ≤
              (4 / 3) ^ (k * k) * (2 / c) ^ (k - 1) * v292456 (W.baseChange ℚ) P

def w913321 : Prop :=
  ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → w481361 ε K →
    ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (B : ℝ),
      w868674 W L f → w682200 (W.baseChange ℚ).LFunction G → w401524 f G 0 B →
      ∀ Ω : ℝ, (∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ n : ℤ, x = n * Ω) → ∀ s : ℚ, G 1 = s * Ω → G 1 ≠ 0 →
        |(s.num : ℝ)| ≤ 10 ^ 9 * (1 + log M) ^ 3 * B * w707298 ε K (w445573 W)

def w896683 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    ¬ w763110 W p → w280357 (w420111 W) ≤ 2 / (p + 1) * ht (w420111 W) + 40

def w544385 : Prop :=
  (∀ (d : ℕ) (A : ℝ), w588642 d (1 / 500) A → ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime → 13 ≤ p → ¬ w763110 W p →
      ht (w420111 W) ≤ 100 * w824604 W + 50 * |A| * (1 + log |(discr F : ℝ)|) + 3000) ∧
  ∀ K : ℕ, 1 ≤ K → w481361 (1 / 500) K → ∀ (W : WeierstrassCurve ℤ) (p : ℕ), W.Δ ≠ 0 →
    IsCoprime W.Δ W.c₄ → 3 ^ 350 * K ^ 7 ≤ w445573 W → p.Prime → 13 ≤ p →
      w763110 (W.baseChange ℚ) p

def w698368 (d : ℕ) (ε : ℝ) (e H : ℕ) (C : ℝ) : Prop :=
  ∃ (G : MvPolynomial (Fin 5 × Fin 2) ℤ) (e' : ℕ), e' ≤ e ∧ w113220 G e' ∧
    ∑ m ∈ G.support, (G.coeff m).natAbs ≤ H ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin 5 → Fin 2 → F, w693082 x →
      MvPolynomial.aeval (fun p => x p.1 p.2) G ≠ 0 →
        logHeight (w315635 x) ≤ w809933 x + ε * w287236 x + log |(discr F : ℝ)| + C

def w353168 : Prop :=
  ∀ (ε C : ℝ) (e H : ℕ), 0 < ε → ε ≤ 1 / 10 ^ 4 → (∀ d ≤ 24, w698368 d ε e H C) →
    ∃ (G : MvPolynomial (Fin 3) ℤ) (w : ℕ), G ≠ 0 ∧ G.IsWeightedHomogeneous ![2, 3, 4] w ∧
      w ≤ 2400 * e ∧ ∑ m ∈ G.support, (G.coeff m).natAbs ≤ (H + 2) ^ 600 * (e + 2) ^ (10 ^ 5 * (e + 1)) ∧
      ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + a * x + b →
        MvPolynomial.eval ![x, y, a] G ≠ 0 →
          (1 - 6000 * ε) * ((1 / 2) * log (max |(x : ℝ)| 1) +
            (1 / 6) * log (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2))) ≤
            log |((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : ℝ)| + |C| + 200

end w387988
