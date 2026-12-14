import P.M35682

noncomputable section

namespace w439130.w902588.w526801

open Module Finset
open scoped NNReal Classical

set_option linter.unusedVariables false

def w462757 : Prop := ∀ (L V : Type) [Field L] [AddCommGroup V] [Module L V] (e : ℕ) (ζ : L) (T : End L V)
  (W : Submodule L V), w710721 e ζ T W → ∑ j ∈ range e, v490912 ζ T W j = finrank L W ∧
  ⨆ j ∈ range e, W ⊓ T.eigenspace (ζ ^ j) = W ∧
  ∀ (ι : Type) [Fintype ι] (v : ι → V) (k : ι → ℕ), LinearIndependent L v → (∀ i, v i ∈ W) →
    (∀ i, T (v i) = ζ ^ k i • v i) → ∑ i, ((k i % e : ℕ) : ℝ) / e ≤ v662275 e ζ T W ∧
      (Submodule.span L (Set.range v) = W → v662275 e ζ T W = ∑ i, ((k i % e : ℕ) : ℝ) / e ∧
        w754151 e ζ T W = (univ.filter fun i => k i % e ≠ 0).card)

def w927023 : Prop := ∀ (L V V' : Type) [Field L] [AddCommGroup V] [Module L V] [AddCommGroup V'] [Module L V']
  (e : ℕ) (ζ : L) (T : End L V) (T' : End L V') (W : Submodule L V) (f : V →ₗ[L] V'), w710721 e ζ T W →
  (∀ v ∈ W, f (T v) = T' (f v)) → w710721 e ζ T (W ⊓ LinearMap.ker f) ∧ w710721 e ζ T' (W.map f) ∧
    ∀ j, v490912 ζ T W j = v490912 ζ T (W ⊓ LinearMap.ker f) j + v490912 ζ T' (W.map f) j

def w258946 : Prop := ∀ (L V ι : Type) [Field L] [AddCommGroup V] [Module L V] [Fintype ι] (ζ : L) (T : End L V)
  (W : ι → Submodule L V), iSupIndep W → (∀ i, Module.Finite L (W i)) → (∀ i, ∀ v ∈ W i, T v ∈ W i) →
    ∀ j, v490912 ζ T (⨆ i, W i) j = ∑ i, v490912 ζ T (W i) j

def w637064 : Prop := ∀ (L V : Type) [Field L] [AddCommGroup V] [Module L V] (e : ℕ) (ζ : L) (T : End L V) (o : ℕ)
  (W : ZMod (o + 2) → Submodule L V), w710721 e ζ T (⨆ i, W i) → o + 2 ∣ e → iSupIndep W →
  (∀ i, ∀ v ∈ W i, T v ∈ W (i + 1)) → (finrank L ↥(⨆ i, W i) : ℝ) ≤ 4 * v662275 e ζ T (⨆ i, W i)

def v741353 : Prop := ∀ (L V ι : Type) [Field L] [AddCommGroup V] [Module L V] [Fintype ι] (e : ℕ) (ζ : L)
  (T : End L V) (W : ι → Submodule L V) (σ : Equiv.Perm ι), w710721 e ζ T (⨆ i, W i) → σ ^ e = 1 → iSupIndep W →
  (∀ i, ∀ v ∈ W i, T v ∈ W (σ i)) → ∃ B : ℝ, v662275 e ζ T (⨆ i, W i) = ∑ i with σ i = i, v662275 e ζ T (W i) + B ∧
    w754151 e ζ T (⨆ i, W i) ≤ ∑ i with σ i = i, w754151 e ζ T (W i) + 4 * B ∧
    ∑ i with σ i ≠ i, (finrank L (W i) : ℝ) ≤ 4 * B

def w206550 : Prop := ∀ (L α : Type) [Field L] (e : ℕ) (ζ : L) (E : Finset α) (w278090 : α → α) (π : Equiv.Perm α),
  0 < e → IsPrimitiveRoot ζ e → π ^ e = 1 →
  (∀ β ∈ E, π β ∈ E ∧ w278090 β ∈ E ∧ w278090 β ≠ β ∧ w278090 (w278090 β) = β ∧ w278090 (π β) = π (w278090 β)) →
    w754151 e ζ (LinearMap.funLeft L L π.symm) (w140197 L E w278090) ≤
      4 * v662275 e ζ (LinearMap.funLeft L L π.symm) (w140197 L E w278090) ∧
    ((E.filter fun β => π β ≠ β ∧ π β ≠ w278090 β).card : ℝ) ≤ 8 * v662275 e ζ (LinearMap.funLeft L L π.symm) (w140197 L E w278090)

def v234420 : Prop := ∀ (n D : ℕ) (m : ℕ → ℕ), 2 ≤ n → n ≤ 16 * (D + 1) → ∑ i ∈ range n, m i = D →
  (∀ i, 3 * n * m i ≤ 3 * n + 4 * D) → n * ∑ i ∈ Ico 1 n, m i ≤ 2000 * ∑ i ∈ range n, m i * i ∧
    (4000 ≤ D → 2 * n ≤ ∑ i ∈ range n, m i * i)

def w985989 : Prop := ∀ (n r d g s : ℕ) (O : Finset ℕ), 0 < r → r < n → 0 < d → d + 2 = 2 * g + s →
  O.card + 1 = d + g → (∀ j ∈ O, 1 ≤ j ∧ j + s ≤ 2 * d + 1) → (∀ j, 1 ≤ j → j < d → j ∈ O) → (g = 1 → 2 ∈ O) →
  (n ≤ d ∨ (∃ o, o ∣ n ∧ n = d + o ∧ 2 ≤ s ∧ s - 1 ∣ n) ∨ (s = 1 ∧ (n ≤ 3 * d ∨ n ≤ 2 * d + 4))) →
    n ≤ r + ∑ j ∈ O, j * r % n ∨ (g = 1 ∧ d = 1 ∧ n ≤ 4 * r + ∑ j ∈ O, j * r % n) ∨
      (n = 3 ∧ s = 4 ∧ d = 2) ∨ (n = 2 ∧ s = 3 ∧ d = 1)

def v743419 : Prop := ∀ (L K K' : Type) [Field L] [Field K] [Field K'] [Algebra L K] [Algebra L K'] [w030724 L K]
  [w030724 L K'] (X : Frame L K) (X' : Frame L K') (φ : K ≃ₐ[L] K'), X'.D (φ X.x) ≠ 0 ∧
  (∀ f, X'.D (φ f) = φ (X.D f) * X'.D (φ X.x)) ∧
  ∀ (P : w877358 L K) (P' : w877358 L K'), P' = P.v412612 ⟨φ.toRingEquiv, .refl L, φ.commutes⟩ →
    (∀ q, q ≠ 0 → P'.v121985 (φ q * X'.D (φ X.x) ^ 2) + 2 * X'.K P' = P.v121985 q + 2 * X.K P) ∧
    ∀ q, P.v494659 (-(2 * X.K P + 2)) q →
      P'.val (φ q * X'.D (φ X.x) ^ 2 * (P'.v901826 / X'.D P'.v901826) ^ 2) = P.val (q * (P.v901826 / X.D P.v901826) ^ 2)

def w696799 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [w030724 L K] (X : Frame L K),
  (∀ P : w877358 L K, v089970 1 P = P ∧ w645499 1 P = 1) ∧ pull X 1 = 1 ∧ ∀ φ ψ : K ≃ₐ[L] K,
    (∀ P, v089970 (φ * ψ) P = v089970 φ (v089970 ψ P)) ∧ pull X (φ * ψ) = pull X φ * pull X ψ ∧
    (∀ n : ℕ, v089970 (φ ^ n) = (v089970 φ)^[n] ∧ pull X (φ ^ n) = pull X φ ^ n) ∧ Function.Bijective (v089970 φ) ∧
    (∀ P f, (v089970 φ P).v121985 (φ f) = P.v121985 f ∧ (v089970 φ P).val (φ f) = P.val f) ∧
    (IsOfFinOrder φ → ∀ P, 0 < w443008 φ P ∧ w443008 φ P ∣ orderOf φ) ∧
    ∀ P, v089970 φ P = P → (∀ f, f ≠ 0 → P.v121985 (φ f / f) = 0 ∧ P.val (φ f / f) = w645499 φ P ^ P.v121985 f) ∧
      (∀ q, q ≠ 0 → P.v121985 (pull X φ q / q) = 0 ∧ P.val (pull X φ q / q) = w645499 φ P ^ (P.v121985 q + 2 * X.K P + 2)) ∧
      (v089970 ψ P = P → w645499 (φ * ψ) P = w645499 φ P * w645499 ψ P)

def v225917 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [w030724 L K] (φ : K ≃ₐ[L] K)
  (P : w877358 L K), IsOfFinOrder φ → v089970 φ P = P → IsPrimitiveRoot (w645499 φ P) (orderOf φ)

def w306187 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [w030724 L K] (φ : K ≃ₐ[L] K),
  IsOfFinOrder φ → ∃ (h : ℕ) (Z : Finset (w877358 L K)), (∀ P, P ∈ Z ↔ w443008 φ P ≠ orderOf φ) ∧
    2 * (w236986 L K : ℤ) - 2 = orderOf φ * (2 * (h : ℤ) - 2) + ∑ P ∈ Z, (((orderOf φ / w443008 φ P : ℕ) : ℤ) - 1)

def v414455 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [w030724 L K] (φ : K ≃ₐ[L] K),
  IsOfFinOrder φ → ∀ Q, w443008 φ Q < orderOf φ → w443008 φ Q ≤ 2 * w236986 L K + 2 ∧
    ∀ P, v089970 φ P = P → P ≠ Q → w443008 φ Q ≤ 2 * w236986 L K + 1

def w726491 : Prop := w219311 fun L K _ _ _ _ E φ _ _ d s => ∃ (h : ℕ) (R : Finset (w877358 L K)),
  (d : ℤ) = orderOf φ * (2 * (h : ℤ) - 2) + ∑ Q ∈ R, ((orderOf φ : ℤ) - (1 - E Q) * w443008 φ Q) ∧
  (s : ℤ) = ∑ Q ∈ R, E Q * w443008 φ Q ∧ (∀ Q ∈ R, E Q = 1 ∨ w443008 φ Q < orderOf φ) ∧
  ∀ P, E P = 1 → v089970 φ P = P → P ∈ R

def w254620 : Prop := w219311 fun _ _ _ _ _ _ _ φ _ _ d _ => orderOf φ ≤ 16 * d

def v501848 : Prop := w219311 fun _ _ _ _ _ _ E φ _ _ d s => ∀ P, E P = 1 → v089970 φ P = P → orderOf φ ≤ d ∨
  (∃ o, o ∣ orderOf φ ∧ orderOf φ = d + o ∧ ∃ Q, E Q = 1 ∧ s = w443008 φ Q + 1) ∨
  (s = 1 ∧ (orderOf φ ≤ 3 * d ∨ orderOf φ ≤ 2 * d + 4))

def v434374 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [w030724 L K] (P : w877358 L K),
  (∀ (ι : Type) (v : ι → K), (∀ i, v i ≠ 0) → (Function.Injective fun i => P.v121985 (v i)) → LinearIndependent L v) ∧
  ∀ W : Submodule L K, Module.Finite L W →
    ∃ O : Finset ℤ, O.card = finrank L W ∧ ∀ j, j ∈ O ↔ ∃ q ∈ W, q ≠ 0 ∧ P.v121985 q = j

def w352857 : Prop := w219311 fun L K _ _ _ X E φ e ζ d s => w710721 e ζ (pull X φ) (X.R 2 E) ∧
  finrank L (X.R 2 E) + 1 = d + w236986 L K ∧ ((2 : ℤ) • X.K + E).v957260 + s = 2 * d ∧
  ∀ j, v490912 ζ (pull X φ) (X.R 2 E) j ≠ 0 → e ∣ j * orderOf φ

def w674752 : Prop := w219311 fun L _ _ _ _ X E φ _ ζ _ _ => ∀ j,
  3 * orderOf φ * v490912 ζ (pull X φ) (X.R 2 E) j ≤ 3 * orderOf φ + 4 * finrank L (X.R 2 E)

def w885911 : Prop := w219311 fun _ _ _ _ _ X E φ e ζ d _ =>
  w754151 e ζ (pull X φ) (X.R 2 E) ≤ 2000 * v662275 e ζ (pull X φ) (X.R 2 E) ∧
    (φ ≠ 1 → 5000 ≤ d → 2 ≤ v662275 e ζ (pull X φ) (X.R 2 E))

def w930170 : Prop := w219311 fun L K _ _ _ X E _ _ _ d s => ∀ P, E P = 1 → ∃ O : Finset ℕ,
  O.card + 1 = d + w236986 L K ∧ (∀ j ∈ O, 1 ≤ j ∧ j + s ≤ 2 * d + 1) ∧ (∀ j, 1 ≤ j → j < d → j ∈ O) ∧
  (w236986 L K = 1 → 2 ∈ O) ∧ ∀ j ∈ O, ∃ q ∈ X.R 2 E, q ≠ 0 ∧ P.v121985 q + 2 * X.K P + 2 = j

def w090445 : Prop := w219311 fun _ _ _ _ _ X E φ e ζ _ _ => ∀ P k (O : Finset ℕ), v089970 φ P = P → w645499 φ P = ζ ^ k →
  (∀ j ∈ O, ∃ q ∈ X.R 2 E, q ≠ 0 ∧ P.v121985 q + 2 * X.K P + 2 = j) →
    ∑ j ∈ O, ((j * k % e : ℕ) : ℝ) / e ≤ v662275 e ζ (pull X φ) (X.R 2 E)

def v782116 : Prop := w219311 fun L K _ _ _ X E φ e ζ d _ => φ ≠ 1 → ∀ P (k : ℕ), E P = 1 → v089970 φ P = P →
  w645499 φ P = ζ ^ k → 1 ≤ (k : ℝ) / e + v662275 e ζ (pull X φ) (X.R 2 E) ∨
    (w236986 L K = 1 ∧ d = 1 ∧ 1 ≤ 4 * ((k : ℝ) / e) + v662275 e ζ (pull X φ) (X.R 2 E)) ∨
    (1 / 4 ≤ (k : ℝ) / e ∧ ∃ Q, E Q = 1 ∧ w443008 φ Q = 3) ∨
    (1 / 2 ≤ (k : ℝ) / e ∧ φ ^ 2 = 1 ∧ ∃ Q, E Q = 1 ∧ w443008 φ Q = 2)

def w052580 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [w030724 L K] (X : Frame L K)
  (P Q : w877358 L K), w236986 L K = 0 → P ≠ Q →
  (∀ φ : K ≃ₐ[L] K, (v089970 φ P = P → v089970 φ Q = Q → w645499 φ P * w645499 φ Q = 1) ∧ (v089970 φ P = Q → v089970 φ Q = P → φ ^ 2 = 1)) ∧
  ∃ y : K, X.R 2 (.single P 2 + .single Q 2) = L ∙ y ∧ P.val (y * (P.v901826 / X.D P.v901826) ^ 2) = 1 ∧
    Q.val (y * (Q.v901826 / X.D Q.v901826) ^ 2) = 1

def w418240 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [w030724 L K] (X : Frame L K) (E : v211053 L K),
  (∀ P, E P = 0 ∨ E P = 1) → 0 < (X.K + E).v957260 → ∀ P, E P = 1 →
    ∃ q ∈ X.R 2 (E + .single P 1), P.val (q * (P.v901826 / X.D P.v901826) ^ 2) = 1

def w077688 : Prop := w780933 fun L _ S G e ζ _ => G.σ ^ e = 1 ∧ G.π ^ e = 1 ∧
  (∀ (k : ℕ) β, ((G.π ^ k) β).1 = (G.σ ^ k) β.1 ∧ (G.π ^ k) (S.w224517 β) = S.w224517 ((G.π ^ k) β)) ∧
  (∀ β, (G.π β ∈ S.v259673 ↔ β ∈ S.v259673) ∧ (G.π β ∈ S.w076362 ↔ β ∈ S.w076362)) ∧
  (∀ β ∈ S.w076362, S.w278090 (G.π β) = G.π (S.w278090 β)) ∧ (∀ (k : ℕ) i, (G.σ ^ k) i = i → ∃ φ, G.w588642 k i φ) ∧
  (∀ k i φ, G.w588642 k i φ → (∀ ψ, G.w588642 k i ψ → ψ = φ) ∧ (∀ m, G.w588642 (k * m) i (φ ^ m)) ∧
    (0 < S.d i → v296206 (S.X i) (S.w426872 i) φ e ζ (S.d i).toNat (S.val i))) ∧ ((∀ i, G.v050344 i) → G.Φ = 1)

def w490326 : Prop := w780933 fun L _ S G e ζ _ => w710721 e ζ G.T (S.w380327 2 0) ∧ G.T ^ e = 1 ∧
  (∀ i, ∀ q ∈ v804236 S i, G.T q ∈ v804236 S (G.σ i)) ∧
  (∀ i φ, G.w588642 1 i φ → ∀ y, G.T (Pi.single i y) = Pi.single i (pull (S.X i) φ y)) ∧
  ∀ q ∈ S.w380327 2 0, ∀ β ∈ S.v259673,
    (G.π β).2.val (G.T q (G.π β).1 * S.gen (G.π β) ^ (2 : ℤ)) = β.2.val (q β.1 * S.gen β ^ (2 : ℤ))

def w507421 : Prop := ∀ (L : Type) [Field L] (S : w753444 L), S.w252693 → ∃ f : (∀ i, S.K i) →ₗ[L] (S.w931005 → L),
  (∀ q ∈ S.w380327 2 0, ∀ β, f q β = if β ∈ S.w076362 then β.2.val (q β.1 * S.gen β ^ (2 : ℤ)) else 0) ∧
  S.w380327 2 0 ⊓ LinearMap.ker f = ⨆ i, v804236 S i ∧ (S.w380327 2 0).map f = w140197 L S.w076362 S.w278090 ∧
  ∀ i, S.d i = 0 → v804236 S i = ⊥

def w710782 : Prop := w780933 fun L _ S G e ζ _ => w754151 e ζ G.T (S.w380327 2 0) ≤ 2000 * G.A e ζ ∧
  (∀ i φ, G.w588642 1 i φ → 0 < S.d i → v662275 e ζ (pull (S.X i) φ) ((S.X i).R 2 (S.w426872 i)) ≤ G.A e ζ) ∧
  (∀ i, ¬G.v050344 i → 5000 ≤ S.d i → 2 ≤ G.A e ζ) ∧ (G.w043798.card : ℝ) ≤ 8 * G.A e ζ

def w911801 : Prop := w780933 fun _ _ S G _ ζ lam => ∀ β ∈ S.w076362,
  (∀ k φ φ', (G.π ^ k) β = β → G.w588642 k β.1 φ → G.w588642 k (S.w278090 β).1 φ' →
    w645499 φ β.2 * w645499 φ' (S.w278090 β).2 = ζ ^ (k * (lam β + lam (S.w278090 β)))) ∧
  ∀ φ, G.π β = S.w278090 β → G.w588642 2 β.1 φ → w645499 φ β.2 = ζ ^ (lam β + lam (S.w278090 β))

def w199237 : Prop := w780933 fun _ _ S G e _ lam => ∀ β ∈ S.w076362,
  (G.v050344 β.1 → G.v050344 (S.w278090 β).1 → 1 ≤ w282760 S e lam β) ∧ (G.v050344 (S.w278090 β).1 → G.π β = β) ∧
  (β ∉ G.w043798 → (G.v050344 β.1 ∨ S.d β.1 < 5000) → (G.v050344 (S.w278090 β).1 ∨ S.d (S.w278090 β).1 < 5000) →
    1 / 10 ^ 11 ≤ w282760 S e lam β)

def w309969 : Prop := w780933 fun L _ S G e ζ lam => ∀ β ∈ S.w076362, ¬G.v050344 β.1 → G.v050344 (S.w278090 β).1 →
  1 ≤ w282760 S e lam β + G.A e ζ ∨ (w236986 L (S.K β.1) = 1 ∧ S.d β.1 = 1 ∧ 1 ≤ 4 * w282760 S e lam β + G.A e ζ) ∨
  (1 / 2 ≤ w282760 S e lam β ∧ ∃ β' ∈ S.w076362, β'.1 = β.1 ∧ (S.w278090 β').1 = β.1 ∧ 1 ≤ w282760 S e lam β')

def v379283 : Prop := ∀ (L : Type) [Field L] (S : w753444 L), S.w252693 → S.w591428 →
  (∀ s : Set S.ι, (∃ i ∈ s, 0 < S.d i) → (∃ i ∉ s, 0 < S.d i) → ∃ β ∈ S.w076362, β.1 ∉ s ∧ (S.w278090 β).1 ∈ s) ∧
  (S.v259673 = ∅ → ∀ i, 0 < S.d i) ∧ (S.v259673 ≠ ∅ → ∃ β ∈ S.w076362, (S.w278090 β).1 ≠ β.1 ∨ S.d β.1 = ∑ i, S.d i) ∧
  ∀ c : ℤ, (∀ i, S.d i < c) → c ≤ ∑ i, S.d i → ∑ i, S.d i ≤ c * S.w076362.card

def w993853 : Prop := ∀ (L : Type) [Field L] (S : w753444 L) (l : S.w931005 → ℝ) (p : ℝ), S.w252693 →
  (∀ β ∈ S.w076362, 0 ≤ l β ∧ l (S.w278090 β) = l β) → (p ≤ 0 ∨ p ≤ (∑ β ∈ S.w076362, l β) / 4 ∨
    (∃ β ∈ S.w076362, ((S.w278090 β).1 ≠ β.1 ∨ 2 ≤ S.d β.1) ∧ p ≤ l β) ∨
    ∃ β ∈ S.w076362, ∃ β' ∈ S.w076362, (S.w278090 β).1 ≠ β.1 ∧ β'.1 = β.1 ∧ (S.w278090 β').1 = β.1 ∧ p ≤ l β / 2 + 3 / 4 * l β') →
      w982565 S l p

def v229830 : Prop := w780933 fun _ _ S G e ζ lam => 10 ^ 20 ≤ ∑ i, S.d i → (S.v259673 ≠ ∅ ∨ G.Φ ≠ 1) →
  w982565 S (w282760 S e lam) (1 - G.A e ζ) ∧ (2 ≤ G.A e ζ ∨ ∃ β ∈ S.w076362, 1 / 10 ^ 11 ≤ w282760 S e lam β)

def w887933 : Prop := w217371 fun _ _ _ _ _ _ _ _ _ C b _ M => ∃ N', w200138 C b M N'

def w814776 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), v696127 L t →
  ∀ (N N' : v752461 L t) (b : w267866 L t), (∃ e u ζ γ, w733139 N N' b e u ζ γ) ∧ ∀ e u ζ γ, w733139 N N' b e u ζ γ →
    ∀ (k n : ℕ) (c : Ω), c ≠ 0 → w553964 (b.1 c) = n * w553964 (b.1 u) →
      b.1 ((γ ^ k) c / c - algebraMap L Ω (ζ ^ (k * n))) < 1

def v900284 : Prop := w217371 fun _ Ω _ _ _ _ _ _ _ C b S M => ∀ γ : Ω ≃ₐ[C.N.1] Ω, b.w492574 γ b →
  ∃ G : v298013 S, (∀ k, v035323 M (v939934 C (γ ^ k)) G k) ∧ ∀ β, M.v725453 (G.π β) = M.v725453 β

def w797913 : Prop := w381578 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ (j : w205338 Ω F F) (G : v298013 S) (k : ℕ),
  v035323 M j G k → ∀ β ∈ S.v259673, ∀ φ φ' (c : Ω) (η : L), (G.π ^ k) β = β → (G.π ^ k) (S.w224517 β) = S.w224517 β →
  G.w588642 k β.1 φ → G.w588642 k (S.w224517 β).1 φ' → M.par β * M.par (S.w224517 β) = algebraMap Ω F c →
  b (j.τ c / c - algebraMap L Ω η) < 1 → w645499 φ β.2 * w645499 φ' (S.w224517 β).2 = η

def w419271 : Prop := w381578 fun L Ω F _ _ _ _ _ _ X b S M =>
  (∀ (j : w205338 Ω F F) (G : v298013 S), v035323 M j G 1 → j.σ X.x = X.x → ∀ q, (∀ i, M.w393737 X 2 i q ≤ 1) →
    M.w785338 X 2 (j.σ q) = G.T (M.w785338 X 2 q)) ∧
  ∀ q (a : Ω) (η : L), (∀ i, M.w393737 X 2 i q ≤ 1) → b (a - algebraMap L Ω η) < 1 → M.w785338 X 2 (a • q) = η • M.w785338 X 2 q

def w761878 : Prop := w381578 fun L Ω F _ _ _ _ _ _ X b S M => S.w252693 → ∀ (r : ℕ) (q : Fin r → F),
  Submodule.span Ω (Set.range q) = X.R 2 0 → w430315 b (w460837 X 2 b) q → (∀ j i, M.w393737 X 2 i (q j) ≤ 1) ∧
    LinearIndependent L (fun j => M.w785338 X 2 (q j)) ∧
    Submodule.span L (Set.range fun j => M.w785338 X 2 (q j)) = S.w380327 2 0

def w206634 : Prop := w217371 fun _ Ω F _ _ _ _ _ _ C b S M => ∀ N' e u ζ γ (G : v298013 S), w200138 C b M N' →
  w733139 C.N N' b e u ζ γ → (∀ k, v035323 M (v939934 C (γ ^ k)) G k) → (∀ β, M.v725453 (G.π β) = M.v725453 β) →
  (∀ β ∈ S.v259673, ∃ c ∈ N'.1, M.par β * M.par (S.w224517 β) = algebraMap Ω F c) →
    (∃ lam, v999155 S G e ζ lam ∧ ∀ β ∈ S.w076362, M.v113546 β = w282760 S e lam β * b.v791575 C.N) ∧
      (S.v259673 = ∅ → G.Φ = 1 → C.w767388 b)

def w720837 : Prop := w217371 fun _ Ω F _ _ _ _ _ _ C b S M => ∀ N' e u ζ γ (G : v298013 S) (r : ℕ) (q : Fin r → F)
  (c : Fin r → Ω), w733139 C.N N' b e u ζ γ → v035323 M (v939934 C γ) G 1 → w710721 e ζ G.T (S.w380327 2 0) → v976633 C b q c →
  (∀ j, c j ∈ N'.1) → G.A e ζ * b.v791575 C.N = ∑ j, w553964 (b.1 (c j)) ∧
    w754151 e ζ G.T (S.w380327 2 0) = (univ.filter fun j => w553964 (b.1 (c j)) ≠ 0).card

def w329759 : Prop := w460624 fun L Ω F _ _ _ _ _ _ _ C => 10 ^ 20 ≤ w236986 Ω F → ∀ b (r : ℕ) (q : Fin r → F)
  (c : Fin r → Ω), v976633 C b q c → (∀ p ≤ 0, w324035 L C.X b.1 p) ∧ 0 ≤ delta L C.X b.1 ∧
    (univ.filter fun j => w553964 (b.1 (c j)) ≠ 0).card * b.v791575 C.N ≤ 2000 * ∑ j, w553964 (b.1 (c j)) ∧
    (¬C.w767388 b → (∀ p ≤ b.v791575 C.N - ∑ j, w553964 (b.1 (c j)), w324035 L C.X b.1 p) ∧
      2 * b.v791575 C.N ≤ ∑ j, w553964 (b.1 (c j)) + 10 ^ 12 * delta L C.X b.1)

def w174305 : Prop := w460624 fun _ Ω F _ _ _ _ _ _ _ C => ∀ b r, r + 3 = 3 * w236986 Ω F →
  ∃ (q : Fin r → F) (c : Fin r → Ω), v976633 C b q c

def v717220 : Prop := w460624 fun _ Ω F _ _ _ _ _ _ _ C => ∀ b (r : ℕ) (q : Fin r → F) (c : Fin r → Ω),
  v976633 C b q c →
    drop (C.ν 2 b) (C.hat 2 b) (C.X.R 2 0) ≤ (univ.filter fun j => w553964 (b.1 (c j)) ≠ 0).card * b.v791575 C.N

def w040453 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), v696127 L t → ∀ N : v752461 L t,
  v114827 (v599583 N) ∧ v463997 (v599583 N) = N.v745273

def w761229 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), v696127 L t → ∀ N : v752461 L t,
  (∀ c, (∀ γ : Ω ≃ₐ[N.1] Ω, γ c = c) → c ∈ N.1) ∧ ∀ d : Derivation ℤ Ω Ω, (d t = 0 ∨ d t = 1) →
    (∀ c, ∃ c', d (algebraMap L Ω c) = algebraMap L Ω c') →
      (∀ c ∈ N.1, d c ∈ N.1) ∧ ∀ (γ : Ω ≃ₐ[N.1] Ω) c, d (γ c) = γ (d c)

def w774646 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), v696127 L t →
  ∀ (N : v752461 L t) (b : w267866 L t) (d : Derivation ℤ Ω Ω), d t = 1 → (∀ c, d (algebraMap L Ω c) = 0) →
  ∀ w ∈ N.1, w553964 (b.1 w) = b.v791575 N → d w ≠ 0 ∧ w553964 (b.1 (d w)) = -v599583 N b ∧
    ∀ c ∈ N.1, b.1 c ≤ 1 → b.1 (d c) ≤ b.1 (d w)

def w071360 : Prop := w475216 fun L _ _ _ _ _ _ _ t C _ d₀ d a₀ a => ∀ b : w267866 L t, ∀ w ∈ C.N.1,
  w553964 (b.1 w) = b.v791575 C.N → ∀ q ∈ C.X.R 2 0,
    b.1 ((if C.w767388 b then 1 else w) / d₀ w * w076561 C.X a₀ q) ≤ C.ν 2 b q ∧
    ∀ i, b.1 (w076561 C.X (a i) q - d i w / d₀ w * w076561 C.X a₀ q) ≤ C.ν 2 b q

def w141201 : Prop := w475216 fun _ Ω F _ _ _ _ _ _ C r _ _ a₀ a => w546972 C.X ∧
  (∀ q ∈ C.X.R 2 0, (∀ γ, C.ρ γ q = q) → w076561 C.X a₀ q ∈ C.N.1 ∧ ∀ i, w076561 C.X (a i) q ∈ C.N.1) ∧
  (∃ f : F →ₗ[Ω] Ω, (∀ q ∈ C.X.R 2 0, f q = w076561 C.X a₀ q) ∧ (C.X.R 2 0).map f = ⊤) ∧
  (∃ e : Fin (r + 1) → F, Submodule.span Ω (Set.range e) = C.X.R 2 0) ∧
  ∀ e : Fin (r + 1) → F, Submodule.span Ω (Set.range e) = C.X.R 2 0 → LinearIndependent Ω e ∧ v511422 C.X a₀ a e ≠ 0 ∧
    ∀ g : Matrix (Fin (r + 1)) (Fin (r + 1)) Ω, v511422 C.X a₀ a (fun i => ∑ j, g i j • e j) = g.det * v511422 C.X a₀ a e

def w725573 : Prop := w475216 fun _ Ω F _ _ _ _ _ _ C r _ _ a₀ a => ∀ b (q e : Fin (r + 1) → F) (c : Fin (r + 1) → Ω),
  v976633 C b q c → Submodule.span Ω (Set.range e) = C.X.R 2 0 →
    w316019 C a₀ a e b ≤ (if C.w767388 b then 0 else b.v791575 C.N) - ∑ j, w553964 (b.1 (c j))

def w832689 : Prop := w475216 fun L Ω F _ _ _ _ _ _ C r _ _ a₀ a => 10 ^ 20 ≤ w236986 Ω F →
  ∀ e : Fin (r + 1) → F, Submodule.span Ω (Set.range e) = C.X.R 2 0 → ∀ b, w324035 L C.X b.1 (w316019 C a₀ a e b) ∧
    drop (C.ν 2 b) (C.hat 2 b) (C.X.R 2 0) ≤ 2000 * (10 ^ 12 * delta L C.X b.1 - 2 * w316019 C a₀ a e b) ∧
    ∀ q ∈ C.X.R 2 0, (b.1 (w076561 C.X a₀ q) : ℝ) ≤
      Real.exp (v599583 C.N b + 10 ^ 12 * delta L C.X b.1 - w316019 C a₀ a e b) * C.ν 2 b q

def v983226 : Prop := ∀ (L Ω V : Type) [Field L] [Field Ω] [Algebra L Ω] [AddCommGroup V] [Module Ω V] (t : Ω),
  v696127 L t → ∀ (ν : w267866 L t → V → ℝ≥0) (W : Submodule Ω V) (f : V →ₗ[Ω] Ω) (ψ : w267866 L t → ℝ), w092911 ν W →
  W.map f = ⊤ → v114827 ψ → (∀ b, ∀ v ∈ W, (b.1 (f v) : ℝ) ≤ Real.exp (ψ b) * ν b v) →
    w180682 ν W - v463997 ψ ≤ w180682 ν (W ⊓ LinearMap.ker f)

def w916980 : Prop := w462757
def w815234 : Prop := w462757 → w927023
def w488795 : Prop := w258946
def w351424 : Prop := w462757 → w637064
def w859135 : Prop := w462757 → w258946 → w637064 → v741353
def w864754 : Prop := w462757 → v741353 → w206550
def w933725 : Prop := v234420
def w190327 : Prop := w985989
def w404743 : Prop := w325526 → v743419
def w665814 : Prop := w325526 → v743419 → w696799
def w330945 : Prop := w325526 → w696799 → v225917
def w326648 : Prop := w325526 → w696799 → w306187
def w656768 : Prop := w696799 → w306187 → v414455
def w191312 : Prop := w696799 → w306187 → w726491
def w627101 : Prop := w696799 → v414455 → w726491 → w254620
def w372839 : Prop := w696799 → v414455 → w726491 → v501848
def w717329 : Prop := w325526 → v434374
def w517940 : Prop := w325526 → v743419 → w696799 → w352857
def w737011 : Prop := w325526 → v743419 → w696799 → w306187 → v434374 → w352857 → w674752
def w110772 : Prop := w462757 → v234420 → w254620 → w352857 → w674752 → w885911
def w911022 : Prop := w325526 → v434374 → w352857 → w930170
def w565801 : Prop := w325526 → w462757 → w696799 → v434374 → w352857 → w090445
def w594151 : Prop := w985989 → w696799 → v225917 → v501848 → w930170 → w090445 → v782116
def w646899 : Prop := w325526 → w696799 → w052580
def w547733 : Prop := w325526 → w418240
def w781868 : Prop := w325526 → w784177 → w696799 → w077688
def w149045 : Prop := w325526 → w784177 → v743419 → w077688 → w490326
def w265860 : Prop := w325526 → w784177 → w052580 → w418240 → w507421
def w595859 : Prop := w784177 → w462757 → w927023 → v741353 → w206550 → w352857 → w885911 → w077688 → w490326 →
  w507421 → w710782
def w541177 : Prop := w784177 → w696799 → w052580 → w077688 → w911801
def w587350 : Prop := w784177 → w696799 → v225917 → w254620 → w077688 → w911801 → w199237
def w164825 : Prop := w784177 → w696799 → v782116 → w077688 → w710782 → w911801 → w199237 → w309969
def w646773 : Prop := w784177 → v379283
def w070357 : Prop := w784177 → w993853
def w828352 : Prop := w784177 → w077688 → w710782 → w199237 → w309969 → v379283 → w993853 → v229830
def w524443 : Prop := w325526 → w792033 → w887933
def w264740 : Prop := w900823 → w814776
def w234341 : Prop := w325526 → w792033 → v900284
def w255702 : Prop := w325526 → w792033 → w696799 → w797913
def w109111 : Prop := w325526 → w792033 → w738162 → w419271
def w398987 : Prop := w900823 → w792033 → w738162 → w419271 → w761878
def w415889 : Prop := w792033 → v381901 → w814776 → w797913 → w206634
def w802084 : Prop := w462757 → w814776 → w419271 → w761878 → w720837
def w685686 : Prop := w900823 → w792033 → w014104 → w975497 → w490326 → w710782 → v229830 → w887933 →
  w814776 → v900284 → w206634 → w720837 → w329759
def w034986 : Prop := w325526 → w900823 → w277282 → w174305
def w950603 : Prop := w900823 → w277282 → v717220
def w310630 : Prop := w325526 → w900823 → w040453
def w656858 : Prop := w325526 → w761229
def w933456 : Prop := w325526 → w900823 → w761229 → w774646
def w999502 : Prop := w900823 → v436139 → w723051 → w961780 → w774646 → w071360
def w969234 : Prop := w325526 → v436139 → w761229 → w141201
def w502745 : Prop := w900823 → w761229 → w774646 → w071360 → w141201 → w725573
def w923992 : Prop := w900823 → w329759 → w174305 → v717220 → w774646 → w071360 → w725573 → w832689
def w297157 : Prop := w900823 → v983226
def w625959 : Prop := w900823 → w277282 → w975497 → v204334 → v494048 → w040453 → w071360 → w141201 → w832689 →
  v983226 → v028199

end w439130.w902588.w526801
