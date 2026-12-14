import P.M99736

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace w018216.v568754
open Polynomial NumberField Height Module Finset
open Polynomial.Bivariate (swap)
open scoped Classical

def w047994 : Prop := ∀ (L : Type) [Field L] [NumberField L] (w : FinitePlace L) (p : ℕ), p.Prime → w (p : L) < 1 →
  (∀ n : ℕ, 1 ≤ n → n < p → w (n : L) = 1) ∧
  ∀ (D : ℕ) (u : L), (minpoly ℚ u).natDegree ≤ D → w u < 1 → w u ^ D ≤ w (p : L)

def w260135 : Prop := ∀ (L : Type) [Field L] [NumberField L] (w : FinitePlace L) (p : ℕ), p.Prime → w (p : L) < 1 →
  ∀ (ι : Type) [Fintype ι] (a b : ι → L), Fintype.card ι + 1 < p →
    ∃ c : L, ∀ i, w (a i + c * b i) = max (w (a i)) (w (b i))

def w645496 : Prop := ∀ (L : Type) [Field L] [NumberField L] (w : FinitePlace L) (a b c : L),
  v157470 w ![a, 1] ![b, 1] = w (a - b) / (max (w a) 1 * max (w b) 1) ∧ v157470 w ![a, 1] ![b, 1] ≤ 1 ∧
  v157470 w ![a, 1] ![b, 1] = v157470 w ![b, 1] ![a, 1] ∧
  v157470 w ![a, 1] ![c, 1] ≤ max (v157470 w ![a, 1] ![b, 1]) (v157470 w ![b, 1] ![c, 1]) ∧
  (w a ≤ 1 → (v157470 w ![a, 1] ![b, 1] < 1 ↔ w (a - b) < 1))

def w844380 : Prop := ∀ (K L : Type) [Field K] [Field L] [NumberField L] (s s' : K →+* L) (p₀ D : ℕ) (Λ : w502244 s s' p₀)
  (a b c : FinitePlace L → L), (∀ w ∈ Λ.S, 0 < Λ.v153197 w) ∧ Λ.v851367 D a b = Λ.v851367 D b a ∧
    Λ.v851367 D a c ≤ Λ.v851367 D a b + Λ.v851367 D b c ∧ (1 ≤ D → Λ.v851367 D a a = 0) ∧
    ∑ w ∈ Λ.S.filter (fun w => ¬ v157470 w ![a w, 1] ![b w, 1] < 1), Λ.v153197 w ≤ Λ.v851367 D a b

def w420963 : Prop := ∀ (K L : Type) [Field K] [Field L] [NumberField L] (s s' : K →+* L) (p₀ : ℕ) (Λ : w502244 s s' p₀),
  ∃ Λ' : w502244 s' s p₀, Λ'.wt = Λ.wt

def w625609 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : v232698 K L) (τ : w370243 K L)
  (x : K), S.v641011 τ (S.v201174 x) = 0

def w210908 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (j : L →+* w340002),
  (∀ σ : K →+* w340002, ∃ s : K →+* L, j.comp s = σ) → ∀ (w : FinitePlace L) (p : ℕ), (p : ℤ) ∣ discr K → w (p : L) < 1 →
    ∃ s s' : K →+* L, s ≠ s' ∧ ∀ a : K, w (s a) ≤ 1 → w (s' a - s a) < 1

def w413376 : Prop := ∀ (K : Type) [Field K] [NumberField K],
  Real.log |(discr K : ℝ)| ≤ (finrank ℚ K : ℝ) ^ 2 * ∑ p ∈ (discr K).natAbs.primeFactors, Real.log p

def w921354 : Prop := ∀ (K : Type) [Field K] [NumberField K] (p₀ : ℕ) (θ : ℝ), 0 ≤ θ →
  (∀ σ σ' : K →+* w340002, σ ≠ σ' → ¬ w739545 σ σ' p₀ θ) →
    Real.log |(discr K : ℝ)| ≤ (finrank ℚ K : ℝ) ^ 2 * ((finrank ℚ K : ℝ) ^ 2 * θ + 2 * p₀)

def w630835 {L : Type} [Field L] (v : AbsoluteValue L ℝ) (r : ℕ) : ℝ :=
  if IsNonarchimedean v then 0 else 2 * r * Real.log r

def w778853 : Prop := ∀ (L : Type) [Field L] (v : AbsoluteValue L ℝ) (r r' : ℕ) (S : Matrix (Fin r) (Fin r') L),
  (∀ c, S.mulVec c = 0 → c = 0) → ∃ g : Fin r' ↪ Fin r, (S.submatrix g id).det ≠ 0 ∧
    ∀ l a, v ((S * (S.submatrix g id)⁻¹) l a) ≤ 1

def w468464 : Prop := ∀ (L : Type) [Field L] (v : AbsoluteValue L ℝ) (r r' : ℕ) (M M' : Matrix (Fin r) (Fin r) L)
  (S T : Matrix (Fin r) (Fin r') L) (la la' : Fin r → L) (a a' : ℝ), M.det ≠ 0 → M'.det ≠ 0 →
  (∀ c, T.mulVec c = 0 → c = 0) → M * S = Matrix.diagonal la * (M * T) → M' * S = Matrix.diagonal la' * (M' * T) →
  0 < a → (∀ I : Finset (Fin r), I.card = r' → a ≤ ∏ i ∈ I, v (la i)) →
  (∀ I : Finset (Fin r), I.card = r' → ∏ i ∈ I, v (la' i) ≤ a') →
    Real.log a - Real.log a' ≤ w316019 v M + w316019 v M' + 2 * w630835 v r

def w441309 : Prop := ∀ (L : Type) [Field L] [NumberField L] (r : ℕ) (M : Matrix (Fin r) (Fin r) L), M.det ≠ 0 →
  (∀ S : Finset (FinitePlace L), ∑ w ∈ S, w316019 w.1 M ≤ ∑ i, logHeight (M i) + finrank ℚ L * (r * Real.log r)) ∧
  ∀ v : InfinitePlace L, w316019 v.1 M ≤ ∑ i, logHeight (M i) + finrank ℚ L * (r * Real.log r)

def w803503 : Prop := ∀ (L w300491 ι : Type) [Field L] [Fintype ι] (V V' : Submodule L (w300491 → L)) (g : ι → w300491 → L)
  (Z Z' : Finset w300491), V' ≤ V → Submodule.span L (Set.range g) = V →
  (∀ φ ∈ V, (∀ z ∈ Z, φ z = 0) ↔ ∀ z ∈ Z', φ z = 0) →
  ∃ (z z' : Fin (v857391 V Z) ↪ w300491) (c : Fin (v857391 V Z) → ι), (∀ i, z i ∈ Z) ∧ (∀ i, z' i ∈ Z') ∧
    (Matrix.of fun i l => g (c l) (z i)).det ≠ 0 ∧ (Matrix.of fun i l => g (c l) (z' i)).det ≠ 0 ∧
    ∀ (v : AbsoluteValue L ℝ) (s t : w300491 → L) (a a' : ℝ), (∀ φ ∈ V', s * φ ∈ V ∧ t * φ ∈ V) →
      (∀ i, t (z i) ≠ 0 ∧ t (z' i) ≠ 0) → 0 < a →
      (∀ I : Finset (Fin (v857391 V Z)), I.card = v857391 V' Z → a ≤ ∏ i ∈ I, v (s (z i) / t (z i))) →
      (∀ I : Finset (Fin (v857391 V Z)), I.card = v857391 V' Z → ∏ i ∈ I, v (s (z' i) / t (z' i)) ≤ a') →
        Real.log a - Real.log a' ≤ w316019 v (Matrix.of fun i l => g (c l) (z i)) +
          w316019 v (Matrix.of fun i l => g (c l) (z' i)) + 2 * w630835 v (v857391 V Z)

def w544509 : Prop := ∀ (K L : Type) [Field K] [Field L] [NumberField L] (s s' : K →+* L) (p₀ D n k j : ℕ)
  (Λ : w502244 s s' p₀) (U : ℝ) (A A' : Set L) (Z Z' : Finset (L × L)) (α β α' β' : FinitePlace L → L),
  (finrank ℚ L : ℝ) ≤ U → w775258 U n A → w775258 U n A' → n ^ 2 = k + 1 → j * D ≤ k →
  (∀ z, z ∈ Z ∨ z ∈ Z' → z.1 ∈ A ∧ z.2 ∈ A') →
  (∀ G ∈ box k k, (∀ z ∈ Z, ev G z = 0) ↔ ∀ z ∈ Z', ev G z = 0) → 2 * v857391 (w225583 L k k) Z + 1 ≤ p₀ →
  ∃ T ⊆ Z, ∃ T' ⊆ Z', T.card = v857391 (w225583 L k k) Z ∧ T'.card = v857391 (w225583 L k k) Z ∧
    j * (∑ z ∈ T, Λ.v851367 D (fun w => α w * z.1 + β w) (fun w => α' w * z.2 + β' w) -
      ∑ z ∈ T', Λ.v851367 D (fun w => α w * z.1 + β w) (fun w => α' w * z.2 + β' w) -
      ((v857391 (w225583 L k k) Z : ℝ) - v857391 (w225583 L (k - j * D) (k - j * D)) Z) * Λ.wt) ≤
        16 * v857391 (w225583 L k k) Z * n * U

def w050044 : Prop := ∀ (L : Type) [Field L] (p q p' q' : ℕ) (G H : L[X][X]),
  (G ∈ box p q → H ∈ box p' q' → G * H ∈ box (p + p') (q + q')) ∧ (G ∈ box p q → H ∈ box p q → G + H ∈ box p q) ∧
  (∀ c : L, G ∈ box p q → c • G ∈ box p q) ∧ (G ∈ box p q ↔ swap G ∈ box q p) ∧
  (G ≠ 0 → H ≠ 0 → w166291 (G * H) = w166291 G + w166291 H ∧ w901615 (G * H) = w901615 G + w901615 H) ∧
  (G ∈ box p q ↔ G.natDegree ≤ q ∧ ∀ l, (G.coeff l).natDegree ≤ p) ∧
  (∀ z : L × L, ev (swap G) z.swap = ev G z) ∧ w166291 (swap G) = w901615 G ∧ w901615 (swap G) = w166291 G ∧
  (∀ m, w030724 m G → w030724 m (swap G)) ∧
  finrank L (Submodule.span L (box p q : Set L[X][X])) = (p + 1) * (q + 1) ∧
  ∀ φ, φ ∈ w225583 L p q ↔ ∃ G ∈ box p q, ev G = φ

def w684856 : Prop := ∀ (L : Type) [Field L] (m : ℕ) (w131897 : L[X][X]) (x : L), w030724 m w131897 →
  v892529 w131897 x ≠ 0 ∧ (w715738 w131897 x).card ≤ w901615 w131897 ∧ ∀ y, y ∈ w715738 w131897 x ↔ ev w131897 (x, y) = 0

def w389766 : Prop := ∀ (L : Type) [Field L] (p q : ℕ) (A B : Finset L), p < A.card →
  (q < B.card → (∀ G ∈ box p q, (∀ z ∈ A ×ˢ B, ev G z = 0) → G = 0) ∧ v857391 (w225583 L p q) (A ×ˢ B) = (p + 1) * (q + 1)) ∧
  ∀ y : L, v857391 (w225583 L p q) (A ×ˢ {y}) = p + 1 ∧ ∀ G ∈ box p q, (∀ x ∈ A, ev G (x, y) = 0) → ∀ x, ev G (x, y) = 0

def w090717 : Prop := ∀ (L ι : Type) [Field L] (k : ℕ) (g g' : ι → L[X]), Submodule.span L (Set.range g) = degreeLT L (k + 1) →
  Submodule.span L (Set.range g') = degreeLT L (k + 1) →
    Submodule.span L (Set.range fun (a : ι × ι) (z : L × L) => (g a.1).eval z.1 * (g' a.2).eval z.2) = w225583 L k k

def v739701 : Prop := ∀ (L W : Type) [Field L] [AddCommGroup W] [Module L W] [FiniteDimensional L W] (w131897 : L[X][X]) (p q : ℕ)
  (ψ : W →ₗ[L] L[X][X]), w131897 ≠ 0 → w166291 w131897 ≤ p → w901615 w131897 ≤ q → (∀ c, ψ c ∈ box p q) →
  (p + 1) * (q + 1) < finrank L W + (p + 1 - w166291 w131897) * (q + 1 - w901615 w131897) → ∃ c, c ≠ 0 ∧ w131897 ∣ ψ c

def w171972 : Prop := ∀ (L : Type) [Field L] (m p q : ℕ) (w131897 G : L[X][X]) (Z : Finset (L × L)), w030724 m w131897 → G ∈ box p q →
  ¬ w131897 ∣ G → (∀ z ∈ Z, ev w131897 z = 0 ∧ ev G z = 0) → Z.card ≤ m ^ 2 * (p + q)

def w534748 : Prop := ∀ (L : Type) [Field L] (m k : ℕ) (w131897 : L[X][X]) (Z : Finset (L × L)), w030724 m w131897 → m ≤ k →
  (∀ z ∈ Z, ev w131897 z = 0) → 2 * m ^ 2 * k < Z.card →
    v857391 (w225583 L k k) Z + w166291 w131897 * w901615 w131897 = (w166291 w131897 + w901615 w131897) * (k + 1)

def w790561 : Prop := ∀ (L ι κ : Type) [Field L] [NumberField L] [Fintype κ] (row : ι → κ → L) (J : ℝ) (c : κ → L), 0 ≤ J →
  (∀ i, logHeight (row i) ≤ J) → c ≠ 0 → (∀ i, row i ⬝ᵥ c = 0) → ∃ c' : κ → L, c' ≠ 0 ∧ (∀ i, row i ⬝ᵥ c' = 0) ∧
    logHeight c' ≤ Fintype.card κ * J + finrank ℚ L * (Fintype.card κ : ℝ) ^ 2

def w998768 : Prop := ∀ (L : Type) [Field L] [NumberField L] (m M : ℕ) (U : ℝ) (w131897 : L[X][X]) (Z : Finset (L × L)),
  w030724 m w131897 → 2 ≤ M → (finrank ℚ L : ℝ) ≤ U →
  (∀ z ∈ Z, ev w131897 z = 0 ∧ logHeight₁ z.1 ≤ 2 * U ∧ logHeight₁ z.2 ≤ 2 * U) → 3 * m ^ 3 * M < Z.card →
  ∃ w213904 : Finset (L × L), w213904.card ≤ 3 * m ^ 3 * M ∧ ∀ z, ev w131897 z = 0 → z ∉ w213904 →
    w901615 w131897 * (M - 1 : ℝ) * logHeight₁ z.2 ≤ w166291 w131897 * M * logHeight₁ z.1 + 44 * m ^ 4 * M ^ 2 * U

def w930921 : Prop := ∀ (L : Type) [Field L] (m E : ℕ) (G : L[X][X]) (B₀ B₁ w949510 B₁' : L[X]), G ∈ box m m →
  B₀.natDegree ≤ E → B₁.natDegree ≤ E → w949510.natDegree ≤ E → B₁'.natDegree ≤ E →
  ∃ H ∈ box (m * E) (m * E), ∀ x y : L, B₁.eval x ≠ 0 → B₁'.eval y ≠ 0 →
    (ev H (x, y) = 0 ↔ ev G (B₀.eval x / B₁.eval x, w949510.eval y / B₁'.eval y) = 0)

def w570065 : Prop := ∀ (L : Type) [Field L] (m : ℕ) (w385834 : L[X][X]), w385834 ≠ 0 → w385834 ∈ box m m →
  (∃ F : Finset L[X][X], F.card ≤ 2 * m ∧ (∀ z, ev w385834 z = 0 → ∃ w131897 ∈ F, ev w131897 z = 0) ∧ ∀ w131897 ∈ F, w131897 ∣ w385834 ∧
    ∀ Z : Finset (L × L), (∀ z ∈ Z, ev w131897 z = 0) → Set.InjOn Prod.fst (Z : Set (L × L)) →
      Set.InjOn Prod.snd (Z : Set (L × L)) → m < Z.card → w030724 m w131897) ∧
  ∃ B : Finset L, B.card ≤ m ∧ ∀ x, x ∉ B → v892529 w385834 x ≠ 0

def w182288 : Prop := ∀ (L : Type) [Field L] [CharZero L] (m : ℕ) (w131897 : L[X][X]), w030724 m w131897 →
  ∃ B : Finset L, B.card ≤ 2 * m ^ 3 + m ∧ ∀ x, x ∉ B → (v892529 w131897 x).Splits → (w715738 w131897 x).card = w901615 w131897

def w978397 : Prop := ∀ (L : Type) [Field L] (m : ℕ) (O₁ O₂ : L[X][X]), w030724 m O₁ → w030724 m O₂ →
  ∃ P Q : L[X], P.natDegree ≤ 3 * m ^ 2 ∧ Q.natDegree ≤ 3 * m ^ 2 ∧
    ∀ x, v359527 O₁ O₂ x → Q.eval x ≠ 0 ∧ P.eval x = Q.eval x * w353116 O₁ O₂ x

end w018216.v568754
