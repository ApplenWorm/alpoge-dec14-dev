import P.M38277

noncomputable section

namespace w439130.w902588.v878938

open Module TensorProduct
open scoped NNReal Classical

def v645707 : Prop := w380643 fun k V V' _ _ _ _ _ => ∀ (U : Submodule k V) (U' : Submodule k V'), ∀ s ∈ box U U',
  ∃ (r : ℕ) (u : Fin r → V) (q : Fin r → V'), LinearIndependent k u ∧ LinearIndependent k q ∧ (∀ l, u l ∈ U) ∧
    (∀ l, q l ∈ U') ∧ s = ∑ l, u l ⊗ₜ[k] q l

def Inter : Prop := w380643 fun k V V' _ _ _ _ _ => ∀ U' : Submodule k V',
  (∀ (I : Type) (U : I → Submodule k V), ∀ s ∈ box ⊤ U', (∀ p, s ∈ box (U p) U') → s ∈ box (⨅ p, U p) U') ∧
  ∀ U : Submodule k V, finrank k (box U U') = finrank k U * finrank k U' ∧
    (Module.Finite k U → Module.Finite k U' → Module.Finite k (box U U'))

def v804466 : Prop := ∀ (k V I : Type) [Field k] [AddCommGroup V] [Module k V] [Finite I] (r : ℕ) (v : Fin r → V)
  (J : I → V →ₗ[k] k), (∀ t : I → k, ∃ y ∈ Submodule.span k (Set.range v), ∀ p, J p y = t p) →
    ∃ φ : I → Fin r, Function.Injective φ ∧ ∀ p, J p (v (φ p)) ≠ 0

def w747431 : Prop := w380643 fun k V V' _ _ _ _ _ => ∀ (b : Valuation k ℝ≥0) (ν : V → ℝ≥0) (ν' : V' → ℝ≥0)
  (r r' : ℕ) (e : Fin r → V) (e' : Fin r' → V'), w430315 b ν e → w430315 b ν' e' →
    w430315 b (w145199 b ν ν' (.span k (Set.range e)) (.span k (Set.range e')))
      (fun p : Fin (r * r') => e (finProdFinEquiv.symm p).1 ⊗ₜ[k] e' (finProdFinEquiv.symm p).2) ∧
    Submodule.span k (Set.range fun p : Fin (r * r') =>
      e (finProdFinEquiv.symm p).1 ⊗ₜ[k] e' (finProdFinEquiv.symm p).2) =
        box (.span k (Set.range e)) (.span k (Set.range e'))

def w103981 : Prop := w380643 fun k V V' _ _ _ _ _ => ∀ (b : Valuation k ℝ≥0) (ν : V → ℝ≥0) (ν' : V' → ℝ≥0)
  (W : Submodule k V) (W' : Submodule k V'), v885827 b ν W → v885827 b ν' W' → v885827 b (w145199 b ν ν' W W') (box W W') ∧
    (∀ s ∈ box W W', w145199 b ν ν' W W' s ≤ 1 → s ∈ w903181 k (v142819 ν W) (v142819 ν' W')) ∧
    ∀ v ∈ W, ∀ v' ∈ W', w145199 b ν ν' W W' (v ⊗ₜ[k] v') ≤ ν v * ν' v'

def w651424 : Prop := w380643 fun Ω V V' _ _ _ _ _ => ∀ (L : Type) [Field L] [Algebra L Ω] (t : Ω),
  v696127 L t → ∀ (ν : w267866 L t → V → ℝ≥0) (ν' : w267866 L t → V' → ℝ≥0) (W : Submodule Ω V) (W' : Submodule Ω V'),
    w092911 ν W → w092911 ν' W' → w092911 (fun b => w145199 b.1 (ν b) (ν' b) W W') (box W W')

def w239966 : Prop := w380643 fun k V V' _ _ _ _ _ => ∀ (b : Valuation k ℝ≥0) (ν μ : V → ℝ≥0) (ν' μ' : V' → ℝ≥0)
  (W : Submodule k V) (W' : Submodule k V'), v885827 b ν W → v885827 b μ W → v885827 b ν' W' → v885827 b μ' W' →
  (∀ v ∈ W, μ v ≤ ν v) → (∀ v ∈ W', μ' v ≤ ν' v) → ∀ s ∈ w903181 k (v142819 ν W) (v142819 ν' W'), s ≠ 0 →
    ∃ (r r' : ℕ) (f : Fin r → V) (f' : Fin r' → V') (γ : Fin r → Fin r' → k) (c : k), (∀ l, f l ∈ W) ∧
      (∀ l, f' l ∈ W') ∧ w430315 b μ f ∧ w430315 b μ' f' ∧ c ≠ 0 ∧ s = c • ∑ l, ∑ l', (γ l l' • f l) ⊗ₜ[k] f' l' ∧
      (∀ l l', b (γ l l') ≤ 1) ∧ (∃ l l', b (γ l l') = 1) ∧
      ∀ l l', b (γ l l') = 1 → b c * ν (f l) ≤ 1 ∧ b c * ν' (f' l') ≤ 1

def v152670 : Prop := w380643 fun Ω V V' _ _ _ _ _ => ∀ (L : Type) [Field L] [Algebra L Ω] (t : Ω),
  v696127 L t → ∀ (τ : w267866 L t → V → ℝ≥0) (ν : ℕ → w267866 L t → V' → ℝ≥0) (S : ℕ → Submodule Ω V)
  (f : ℕ → V →ₗ[Ω] V') (p : w267866 L t → ℝ) (w : ℕ → ℝ) (α : ℝ) (n : ℕ), w092911 τ (S 0) →
  (∀ i, S (i + 1) = S i ⊓ LinearMap.ker (f i)) → w961709 τ (S 0) α → v114827 p →
  (∀ i < n, w092911 (ν i) ((S i).map (f i)) ∧
    ∀ b, p b * w i ≤ drop (ν i b) (v687809 (τ b) (f i) (S i)) ((S i).map (f i))) →
    v463997 p * ∑ i ∈ Finset.range n, w i ≤
      ∑ i ∈ Finset.range n, w180682 (ν i) ((S i).map (f i)) + |α| * finrank Ω (S 0)

def v786994 : Prop := ∀ (P w488808 la G : ℝ) (j c : ℕ), 0 ≤ w488808 → 10 ^ 6 ≤ j →
  (∀ ε > (0 : ℝ), ∃ c' : ℝ, ∀ n : ℕ,
    P * ∑ i ∈ Finset.range (n * j), ((i * (i - (12 * n + c)) : ℕ) : ℝ) / 2 ≤
      ∑ i ∈ Finset.range (n * j), (la + (24 * n + c + 24 + i : ℝ) * (24 * n + c + 24 + i - 1) / 2 * w488808) +
        (ε * (24 * n + c + 24) + c') * (G * (12 * n + c) * (12 * n + 24))) → P ≤ (1 + 1 / 1000) * w488808

def w813283 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (D : Derivation k F F) (w u u' : F) (i : ℕ),
  ∀ s ∈ w684590 D i, u ⊗ₜ[k] u' * s ∈ w684590 (w • D) i ∧ w656176 (w • D) i (u ⊗ₜ[k] u' * s) = u * u' * w ^ i * w656176 D i s

def w933120 : Prop := ∀ (k : Type) [Field k] (b : Valuation k ℝ≥0) (ρ : ℝ≥0) (N : ℤ) (i : ℕ) (T : Finset ℤ) (γ : ℤ → k),
  ρ ≤ 1 → (∀ l, b (γ l) ≤ ρ ^ ((N - l).natAbs + l.natAbs)) → (∀ j < i, b (∑ l ∈ T, (l : k) ^ j * γ l) ≤ ρ ^ i) →
    b (∑ l ∈ T, (l : k) ^ i * γ l) ≤ ρ ^ i

def w005026 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (b : Valuation k ℝ≥0) (m : Valuation F ℝ≥0)
  (ξ : F) (c : k) (A : Set F), (∀ e, m (algebraMap k F e) = b e) → m ξ = 1 → b c ≤ 1 → (∀ a ∈ A, m a ≤ 1) →
  (∀ a ∈ A, ∃ e, b e ≤ 1 ∧ ∃ a' ∈ A, ∃ a'' ∈ A, a = algebraMap k F e + c • ξ * a' + c • ξ⁻¹ * a'') →
    ∀ n, A ⊆ w623087 b m ξ (b c) n

def w765219 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (b : Valuation k ℝ≥0) (m : Valuation F ℝ≥0)
  (ξ : F) (ρ : ℝ≥0) (δ : Derivation k F F) (i : ℕ), ρ ≤ 1 → δ ξ = ξ → (∀ f, m (δ f) ≤ m f) →
  (∀ (T : Finset ℤ) (c : ℤ → k), m (∑ l ∈ T, c l • ξ ^ l) = T.sup fun l => b (c l)) →
    ∀ s ∈ w903181 k (w623087 b m ξ ρ i) (w623087 b m ξ ρ i), s ∈ w684590 δ i → m (w656176 δ i s) ≤ ρ ^ i

def w032377 : Prop := w843312 fun k F _ _ _ _ _ =>
  (∀ (P : w877358 k F) n f, f ∈ v807956 P n ↔ P.v494659 n f) ∧ ∀ E : v211053 k F,
  w169090 k E = (⨅ P, v807956 P (-E P)) ∧ (∀ E', ∀ f ∈ w169090 k E, ∀ f' ∈ w169090 k E', f * f' ∈ w169090 k (E + E')) ∧
  (∀ f : F, {P : w877358 k F | ¬P.v494659 (-E P) f}.Finite) ∧ ((w236986 k F : ℤ) ≤ E.v957260 → ∃ f ∈ w169090 k E, f ≠ 0) ∧
  (2 * (w236986 k F : ℤ) ≤ E.v957260 → ∀ P : w877358 k F, ∃ f ∈ w169090 k E, f ≠ 0 ∧ P.v121985 f + E P = 0) ∧
  (∀ f ∈ w169090 k E, f ≠ 0 → ∀ T : Finset (w877358 k F), ∑ P ∈ T, (P.v121985 f + E P) ≤ E.v957260) ∧
  (2 * (w236986 k F : ℤ) - 2 < E.v957260 → ∀ (P : w877358 k F) (h : F),
    ∃ f, P.v494659 (-E P) (f - h) ∧ ∀ P' ≠ P, P'.v494659 (-E P') f)

def w229904 : Prop := w843312 fun k F _ _ _ _ X => ∀ (P : w877358 k F) (z : F), P.v121985 z = 1 →
  (∀ (d : Derivation ℤ k k) a, w076961 d a → (∀ e ≤ (1 : ℤ), P.v494659 e (a z) → ∀ n f, P.v494659 n f → P.v494659 (n + e - 1) (a f)) ∧
    (P.v494659 0 (a z) → ∀ f, P.v494659 0 f → P.v494659 0 (a f)) ∧
    (a z ≠ 0 → P.v121985 (a z) = 0 → ∀ f, P.v121985 f ≠ 0 → a f ≠ 0 ∧ P.v121985 (a f) = P.v121985 f - 1)) ∧
  ∀ f, P.v494659 0 f → (∀ j : ℕ, P.v494659 0 (((X.D z)⁻¹ • X.D)^[j] f)) ∧
    ∀ n : ℕ, P.v494659 n f ↔ ∀ j < n, P.val (((X.D z)⁻¹ • X.D)^[j] f) = 0

def w730679 : Prop := w843312 fun k F _ _ _ _ X => ∀ (i : ℕ), ∀ s ∈ w684590 X.D i,
  (∀ (P : w877358 k F) e e', s ∈ box (v807956 P e) (v807956 P e') → P.v494659 (e + e' - i * X.K P) (w656176 X.D i s)) ∧
  ∀ E E' : v211053 k F, s ∈ box (w169090 k E) (w169090 k E') → w656176 X.D i s ∈ w169090 k (E + E' + (i : ℤ) • X.K)

def w748991 : Prop := w843312 fun k F _ _ _ _ X => ∀ (j : ℕ) (E : v211053 k F), j ^ 2 + 6 * j + 9 < 9 * w236986 k F →
  E.v957260 = 4 * w236986 k F - 4 → ∃ s ∈ box (w169090 k E) (w169090 k E) ⊓ w684590 X.D j, s ≠ 0

def w236208 : Prop := w843312 fun k F _ _ _ _ _ => ∀ (A B : v211053 k F) (M : Submodule k F), M ≤ w169090 k A →
  (∀ P : w877358 k F, ∃ s ∈ M, s ≠ 0 ∧ P.v121985 s + A P = 0) → 2 * (w236986 k F : ℤ) - 2 < (B - A).v957260 →
    w169090 k (A + B) ≤ M * w169090 k B

def w227453 : Prop := w843312 fun k F _ _ _ _ X => ∀ (E : v211053 k F) (i : ℕ) (P : w877358 k F),
  (i : ℤ) + 2 * w236986 k F ≤ E.v957260 → ∃ s ∈ box (v807956 P (E P + i * X.K P)) (w169090 k E) ⊓ w684590 X.D i, w656176 X.D i s = 1

def w217508 : Prop := w843312 fun k F _ _ _ _ X => ∀ (a b : ℤ) (i : ℕ), 2 ≤ w236986 k F →
  (i : ℤ) + 2 * w236986 k F ≤ b * (2 * w236986 k F - 2) → w179268 X a b (i + 1) → v359527 X (a + 2) b i

def w781279 : Prop := w843312 fun k F _ _ _ _ X => ∀ (b : ℤ) (i : ℕ), 2 ≤ w236986 k F →
  ∃ c : ℤ, ∀ a ≥ c, w179268 X a b i

def w670832 : Prop := w843312 fun k F _ _ _ _ _ => ∀ (E : Type) [Field E] [Algebra k E] [w030724 k E]
  (i θ : F →ₐ[k] E), i ≠ θ → ∃ y : w877358 k F, ∀ d a (a' : Derivation ℤ E E), w269520 y d a →
    (∀ f, a' (i f) = i (a f)) → ¬∀ f, a' (θ f) = θ (a f)

def w355524 : Prop := w843312 fun k F _ _ _ _ _ => ∀ (E : Type) [Field E] [Algebra k E] (i θ : F →ₐ[k] E),
  (∀ c : E, ∃ p : Polynomial F, p ≠ 0 ∧ p.eval₂ i.toRingHom c = 0) → i ≠ θ →
    ∃ y : w877358 k F, ∀ d a (a' : Derivation ℤ E E), w269520 y d a →
      (∀ f, a' (i f) = i (a f)) → ¬∀ f, a' (θ f) = θ (a f)

def w993555 : Prop := w843312 fun k F _ _ _ _ _ => w236986 k F = 1 → ∀ P Q : w877358 k F, P ≠ Q →
  ∃ σ : F ≃ₐ[k] F, (∀ f, P.v121985 (σ f) = Q.v121985 f) ∧
    ∃ T : Finset (w877358 k F), 4 ≤ T.card ∧ ∀ R ∈ T, ∀ f, R.v121985 (σ f) = R.v121985 f

def v519249 : Prop := w843312 fun k F _ _ _ _ X => ∀ (σ : F →ₐ[k] F) (R : w877358 k F) (e e' : ℤ) (i : ℕ),
  (∀ f, R.v121985 (σ f) = R.v121985 f) → ∀ s ∈ box (v807956 R e) (v807956 R e') ⊓ w684590 X.D i,
    R.v494659 (e + e' + i) (Algebra.TensorProduct.productMap (AlgHom.id k F) σ s)

def v377828 : Prop := w843312 fun k F _ _ _ _ X => w236986 k F = 1 → ∀ (E E' : v211053 k F) (i : ℕ),
  ∀ s ∈ box (w169090 k E) (w169090 k E') ⊓ w684590 X.D i, s ≠ 0 → 4 * (i : ℤ) ≤ E.v957260 + E'.v957260

def w090445 : Prop := w843312 fun k F _ _ _ _ _ => ∀ (E : v211053 k F) (T : Finset (w877358 k F)) (M : w877358 k F → ℕ)
  (u : w877358 k F → F) (t : w877358 k F → ℕ → k), (∀ P ∈ T, u P ≠ 0 ∧ P.v121985 (u P) = E P + 1) →
  2 * (w236986 k F : ℤ) - 2 < E.v957260 - ∑ P ∈ T, M P →
    ∃ f ∈ w169090 k E, ∀ P ∈ T, ∀ N ∈ Finset.Icc 1 (M P), P.v010477 P.v901826 N (f * u P) = t P N

def w622134 : Prop := w843312 fun _ _ _ _ _ _ X => Nonempty (v398232 X)

def w210601 : Prop := w607266 fun k F _ _ _ _ X Q =>
  (∀ P' P, Q.w652623 P' P → Q.Y.K P' = X.K P ∧ ¬Q.w345138 P' ∧
    ∀ f, P.v494659 0 f → P'.val (Q.j f) = algebraMap k Q.Φ (P.val f)) ∧
  ∀ P', Q.w345138 P' → Q.Y.K P' = 0 ∧ P'.v121985 (Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x)) = 1 ∧
    (∀ f, P'.v121985 (Q.j f) = 0) ∧ ∃ θ : F →ₐ[k] Q.Φ, ∀ f, θ f = P'.val (Q.j f)

def w685746 : Prop := w607266 fun _ _ _ _ _ _ X Q => Function.Injective Q.ι ∧
  (∀ n : ℤ, ∀ s ∈ box ⊤ (X.R n 0), Q.ι s ∈ Q.Y.R n 0) ∧
  ∀ n ≥ (2 : ℤ), Q.Y.R n 0 = .span Q.Φ (Q.j '' X.R n 0)

def w370243 : Prop := w607266 fun _ _ _ _ _ _ _ Q => ∃! Δ, Q.v976404 Δ

def w018982 : Prop := w607266 fun _ F _ _ _ _ X Q => ∀ Δ, Q.v976404 Δ → ∀ n : ℕ,
  (∀ s, s ∈ w684590 X.D n ↔ Δ.v494659 n (Q.ι s)) ∧ ∀ (r : ℕ) (c : Fin r → Q.Φ) (q : Fin r → F),
    Δ.v494659 n (∑ l, c l • Q.j (q l)) ↔ ∀ m < n, ∑ l, c l * Q.i (X.D^[m] (q l)) = 0

def w290700 : Prop := w607266 fun _ _ _ _ _ _ X Q => ∀ Δ, Q.v976404 Δ → ∀ (a b : ℤ) (i : ℕ), 2 ≤ b →
  w179268 X a b i → Q.Y.R b (-Finsupp.single Δ (i : ℤ)) ≤ .span Q.Φ (Q.ι '' w744042 X a b i)

def w802385 : Prop := w607266 fun k F _ _ _ _ _ Q => ∀ (A : Set (F ⊗[k] F)) (e : F ⊗[k] F),
  Q.ι e ∈ Submodule.span Q.Φ (Q.ι '' A) → e ∈ Submodule.span F A

def w261262 : Prop := w607266 fun k F _ _ _ _ X Q => ∀ Δ, Q.v976404 Δ → ∀ (a b a' b' : ℤ) (i i' : ℕ), 2 ≤ b →
  2 * (w236986 k F : ℤ) - 2 < (b - b') * (2 * w236986 k F - 2) - i + i' → Q.v810589 Δ a' b' i' → w179268 X a b i →
    w179268 X (a + a') (b + b') (i + i')

def w154070 : Prop := w607266 fun k F _ _ _ _ X Q => ∀ (E : v211053 k F) (i : ℕ), E.v957260 ≤ 4 * w236986 k F - 4 →
  ∀ s ∈ box (w169090 k E) (w169090 k E) ⊓ w684590 X.D i, s ≠ 0 → ∀ P' P, Q.w652623 P' P →
    ∃ s' ∈ w744042 X 12 12 i, s' ≠ 0 ∧ P'.v121985 (Q.ι s') + 12 * X.K P = 0

def w594942 : Prop := w607266 fun k F _ _ _ _ _ Q => ∀ (o y : w877358 k F) d a a' A, w269520 y d a → Q.w632332 a a' A →
  ∀ (m m' : ℤ), ∀ s ∈ box (w169090 k (.single o m + .single y m')) (w169090 k (.single o m + .single y m')),
    ∃ s' ∈ box (w169090 k (.single o (m + 1) + .single y (m' + 2))) (w169090 k (.single o (m + 1) + .single y (m' + 2))),
      Q.ι s' = A (Q.ι s)

def v782114 : Prop := w607266 fun k F _ _ _ _ _ Q => ∀ Δ, Q.v976404 Δ →
  (∀ a a' A, Q.w632332 a a' A → ∀ n f, Δ.v494659 n f → Δ.v494659 n (A f)) ∧
  ∀ P', Q.w345138 P' → P' ≠ Δ → ∃ y : w877358 k F, ∀ d a a' A, w269520 y d a → Q.w632332 a a' A →
    ∀ f, P'.v121985 f ≠ 0 → A f ≠ 0 ∧ P'.v121985 (A f) = P'.v121985 f - 1

def w557853 : Prop := w607266 fun k F _ _ _ _ X Q => (∀ y : w877358 k F, ∃ d a, w269520 y d a) →
  ∀ Δ, Q.v976404 Δ → ∀ (o : w877358 k F) (m : ℤ) (i : ℕ), m ≤ 4 * w236986 k F - 4 →
  ∀ s ∈ box (w169090 k (.single o m)) (w169090 k (.single o m)) ⊓ w684590 X.D i, s ≠ 0 → ∀ P', Q.w345138 P' →
    (0 ≤ P'.v121985 (Q.ι s) ∧ P'.v121985 (Q.ι s) ≤ 6 * w236986 k F - 6) ∧
    (∃ s' ∈ w744042 X 12 12 i, s' ≠ 0 ∧ P'.v121985 (Q.ι s') = P'.v121985 (Q.ι s)) ∧
    (P' ≠ Δ → ∃ s' ∈ w744042 X 12 12 i, s' ≠ 0 ∧ P'.v121985 (Q.ι s') = 0)

def w135476 : Prop := w607266 fun k F _ _ _ _ _ Q => (∀ y : w877358 k F, ∃ d a, w269520 y d a) →
  ∀ Δ, Q.v976404 Δ → Q.v810589 Δ 12 12 0 ∧ ∀ j : ℕ, j ^ 2 + 6 * j + 9 < 9 * w236986 k F →
    ∃ j₀ ≥ j, j₀ + 6 ≤ 6 * w236986 k F ∧ Q.v810589 Δ 12 12 j₀

def w861184 : Prop := w843312 fun k F _ _ _ _ X => (∀ y : w877358 k F, ∃ d a, w269520 y d a) →
  ∀ j : ℕ, j ^ 2 + 6 * j + 9 < 9 * w236986 k F → ∃ j₀ ≥ j, ∃ c ≥ 24, ∀ n i : ℕ, i < n * j₀ →
    v359527 X (12 * n + c : ℕ) (12 * n + 24 : ℕ) i

def w380884 : Prop := w381578 fun L Ω F _ _ _ _ _ _ X _ S M => ∀ (a a' : ℤ) (i : ℕ) v,
  (∀ s ∈ w903181 Ω {q | M.w393737 X a v q ≤ 1} {q | M.w393737 X a' v q ≤ 1}, s ∈ w684590 X.D i →
    M.w393737 X (a + a' + i) v (w656176 X.D i s) ≤ 1) ∧
  ∀ (I : Type) [Fintype I] (q q' : I → F), (∀ l, M.w393737 X a v (q l) ≤ 1) → (∀ l, M.w393737 X a' v (q' l) ≤ 1) →
    ∑ l, q l ⊗ₜ[Ω] q' l ∈ w684590 X.D i → ∑ l, M.w785338 X a (q l) v ⊗ₜ[L] M.w785338 X a' (q' l) v ∈ w684590 (S.X v).D i

def v900284 : Prop := w381578 fun L Ω F _ _ _ _ _ _ X b _ M => (∀ c, b c ≤ 1 → ∃ c', b (c - algebraMap L Ω c') < 1) ∧
  ∀ (n : ℤ) v, v885827 b (M.w393737 X n v) (X.R n 0) ∧ (∀ (c : Ω) q, M.w393737 X n v (c • q) = b c * M.w393737 X n v q) ∧
  (∀ q, M.w393737 X n v q ≤ 1 → (M.w785338 X n q v ≠ 0 ↔ M.w393737 X n v q = 1)) ∧
  (1 ≤ n → v885827 b (w460837 X n b) (X.R n 0) ∧ ∀ q ∈ X.R n 0, M.w393737 X n v q ≤ w460837 X n b q) ∧
  ∀ (r : ℕ) (e : Fin r → F), (w430315 b (M.w393737 X n v) e → LinearIndependent L fun l => M.w785338 X n (e l) v) ∧
    ∀ (c : Fin r → Ω) (c' : Fin r → L), (∀ l, M.w393737 X n v (e l) ≤ 1) → (∀ l, b (c l - algebraMap L Ω (c' l)) < 1) →
      M.w785338 X n (∑ l, c l • e l) v = ∑ l, c' l • M.w785338 X n (e l) v

def w043349 : Prop := w381578 fun _ Ω _ _ _ _ _ _ _ X b S M => S.w252693 → ∀ β ∈ S.w076362, ∀ (a a' : ℤ) (i N : ℕ),
  2 ≤ a → 2 ≤ a' → ∀ s ∈ w112121 X b a a' i, ∀ (c : Ω), ∀ y ∈ v142819 (w460837 X (a + a' + i) b) (X.R (a + a' + i) 0),
  c ≠ 0 → w656176 X.D i s = c • y → M.w785338 X (a + a' + i) y β.1 ≠ 0 →
  β.2.v121985 (M.w785338 X (a + a' + i) y β.1 * S.gen β ^ (a + a' + i)) ≤ N → (i - N : ℝ) * M.v113546 β / 2 ≤ w553964 (b c)

def w716454 : Prop := w381578 fun L _ _ _ _ _ _ _ _ X b S M => S.w252693 → ∀ β ∈ S.w076362, w236986 L (S.K β.1) = 1 →
  S.d β.1 = 1 → ∀ (n : ℤ) (μ : ℝ≥0), 1 ≤ n → μ ≠ 0 → ∃ E : v211053 L (S.K β.1),
    (E.v957260 - n : ℝ) * M.v113546 β ≤ w553964 μ ∧
      ∀ q ∈ X.R n 0, M.w393737 X n β.1 q = 1 → μ * w460837 X n b q ≤ 1 → M.w785338 X n q β.1 ∈ w169090 L E

def w169852 : Prop := w381578 fun L Ω _ _ _ _ _ _ _ X b S M => S.w252693 → ∀ β ∈ S.w076362, w236986 L (S.K β.1) = 1 →
  S.d β.1 = 1 → ∀ (a a' : ℤ) (i : ℕ), 2 ≤ a → 2 ≤ a' → ∀ s ∈ w112121 X b a a' i, ∀ (c : Ω) y, c ≠ 0 →
  w656176 X.D i s = c • y → M.w393737 X (a + a' + i) β.1 y = 1 → (4 * i - a - a' : ℝ) * M.v113546 β / 2 ≤ w553964 (b c)

def w469772 : Prop := ∀ (L : Type) [Field L] (S : w753444 L) (n : ℤ) (m : S.w931005 → ℕ) (t : S.w931005 → ℕ → L),
  (∀ v, 0 < S.d v → ∑ β ∈ S.w076362 with β.1 = v, (m β : ℤ) < (n - 1) * S.d v) →
    ∃ y ∈ S.w380327 n 0, ∀ β ∈ S.w076362, ∀ N ∈ Finset.Icc 1 (m β), β.2.v010477 β.2.v901826 N (y β.1 * S.gen β ^ n) = t β N

def w147839 : Prop := w381578 fun _ Ω F _ _ _ _ _ _ X b S M => S.w252693 → ∀ (n : ℤ) (m : S.w931005 → ℕ) (r : ℕ) (e : Fin r → F),
  2 ≤ n → Submodule.span Ω (Set.range e) = X.R n 0 → w430315 b (w460837 X n b) e →
  (∀ v, 0 < S.d v → ∑ β ∈ S.w076362 with β.1 = v, (m β : ℤ) < (n - 1) * S.d v) →
    ∃ φ : {p : S.w931005 × ℕ // p.1 ∈ S.w076362 ∧ p.2 ∈ Finset.Icc 1 (m p.1)} → Fin r, Function.Injective φ ∧
      ∀ p, M.w785338 X n (e (φ p)) p.1.1.1 ≠ 0 ∧ p.1.1.2.v121985 (M.w785338 X n (e (φ p)) p.1.1.1 * S.gen p.1.1 ^ n) ≤ p.1.2

def w348885 : Prop := w381578 fun _ Ω F _ _ _ _ _ _ X b _ _ => ∀ (a a' : ℤ) (i : ℕ), 2 ≤ a → 2 ≤ a' → v359527 X a a' i →
  ∃ (r : ℕ) (e : Fin r → F) (c : Fin r → Ω), w779231 X b a a' i e c ∧ w630835 X b a a' i = ∑ l, w553964 (b (c l))

def w131507 : Prop := w381578 fun _ Ω F _ _ _ _ _ _ X b S M => S.w252693 → ∀ (a a' : ℤ) (i r : ℕ) (e : Fin r → F)
  (c : Fin r → Ω) (τ : S.w931005 → ℝ), 3 ≤ a → 3 ≤ a' → w779231 X b a a' i e c → (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) →
  (∀ v, ∑ β ∈ S.w076362 with β.1 = v, τ β ≤ S.d v) →
    (∑ β ∈ S.w076362, (2 * τ β - τ β ^ 2) * M.v113546 β / 2) * (i * (i - 1) / 2) ≤ ∑ l, w553964 (b (c l))

def w006503 : Prop := w381578 fun L Ω F _ _ _ _ _ _ X b S M => S.w252693 → ∀ β ∈ S.w076362, w236986 L (S.K β.1) = 1 →
  S.d β.1 = 1 → ∀ (a a' : ℤ) (i r : ℕ) (e : Fin r → F) (c : Fin r → Ω), 2 ≤ a → 2 ≤ a' → w779231 X b a a' i e c →
    i * ((4 * i - a - a') * M.v113546 β / 2) ≤ ∑ l, w553964 (b (c l))

def w783216 : Prop := w423212 fun L Ω F _ _ _ _ _ _ X b => 2 ≤ w236986 Ω F → ∀ p, w324035 L X b p →
  ∀ a a' i : ℕ, 3 ≤ a' → a' ≤ a → v359527 X a a' i → p * (((i * (i - a) : ℕ) : ℝ) / 2) ≤ w630835 X b a a' i

def w854257 : Prop := w460624 fun L Ω F _ _ _ _ _ _ t C => ∀ p : w267866 L t → ℝ, v114827 p →
  (∀ b, w324035 L C.X b.1 (p b)) → ∀ (a a' n : ℕ) (α α' : ℝ), 3 ≤ a' → a' ≤ a → (∀ i < n, v359527 C.X a a' i) →
  w961709 (C.ν a) (C.X.R a 0) α → w961709 (C.ν a') (C.X.R a' 0) α' →
    v463997 p * ∑ i ∈ Finset.range n, ((i * (i - a) : ℕ) : ℝ) / 2 ≤
      ∑ i ∈ Finset.range n, w180682 (C.ν (a + a' + i)) (C.X.R (a + a' + i) 0) +
        |α + α'| * (4 * w236986 Ω F ^ 2 * a * a')

def w661221 : Prop := v645707
def w065274 : Prop := Inter
def w243816 : Prop := v804466
def w323923 : Prop := w747431
def w953909 : Prop := w747431 → w103981
def w584530 : Prop := w900823 → w747431 → w103981 → w651424
def w141146 : Prop := w900823 → w239966
def w634674 : Prop := w900823 → v152670
def w650021 : Prop := v786994
def w383239 : Prop := w813283
def w827254 : Prop := w933120
def w495348 : Prop := w005026
def w988740 : Prop := w933120 → w765219
def w005174 : Prop := w325526 → w032377
def w301624 : Prop := w325526 → w229904
def w610104 : Prop := w325526 → w032377 → w229904 → w813283 → w730679
def w627190 : Prop := w325526 → Inter → w730679 → w748991
def w372553 : Prop := w325526 → w032377 → w236208
def w605235 : Prop := w325526 → w032377 → w229904 → w813283 → w227453
def w471843 : Prop := w325526 → w032377 → v645707 → Inter → w730679 → w227453 → w217508
def w255077 : Prop := w325526 → w032377 → v645707 → w781279
def w054957 : Prop := w325526 → w229904 → w670832
def w184183 : Prop := w325526 → w670832 → w355524
def w031135 : Prop := w325526 → w032377 → w229904 → w993555
def w050196 : Prop := w325526 → w032377 → w229904 → w813283 → v519249
def w537049 : Prop := w325526 → w032377 → v645707 → w993555 → v519249 → v377828
def w565801 : Prop := w325526 → w032377 → w090445
def w295992 : Prop := w325526 → w622134
def w476607 : Prop := w325526 → w229904 → w210601
def w415924 : Prop := w325526 → w210601 → w685746
def w821903 : Prop := w325526 → w032377 → w210601 → w685746 → w370243
def w771425 : Prop := w325526 → w229904 → w210601 → w018982
def w036716 : Prop := w325526 → w210601 → w685746 → w018982 → w290700
def w431506 : Prop := w802385
def w173279 : Prop := w325526 → w032377 → w236208 → w210601 → w685746 → w018982 → w290700 → w802385 → w261262
def w079896 : Prop := w325526 → w032377 → v645707 → w813283 → w210601 → w685746 → w154070
def w167285 : Prop := w325526 → w229904 → w594942
def w903375 : Prop := w325526 → w229904 → w355524 → w210601 → w370243 → v782114
def w560568 : Prop := w325526 → w032377 → w210601 → w685746 → w018982 → w594942 → v782114 → w557853
def w712155 : Prop := w325526 → w748991 → w210601 → w685746 → w018982 → w154070 → w557853 → w135476
def w783753 : Prop := w622134 → w370243 → w135476 → w781279 → w261262 → w217508 → w861184
def w334995 : Prop := w792033 → w738162 → w813283 → w380884
def w234341 : Prop := w325526 → w900823 → w792033 → w738162 → v900284
def w460347 : Prop := w325526 → w792033 → w566830 → w813283 → w005026 → w765219 → w043349
def w001544 : Prop := w325526 → w792033 → v900284 → w716454
def w304813 : Prop := w792033 → w239966 → v377828 → w380884 → v900284 → w716454 → w169852
def w022969 : Prop := w325526 → w792033 → w090445 → w469772
def w289284 : Prop := w325526 → w792033 → v804466 → v900284 → w469772 → w147839
def w458306 : Prop := w900823 → w738162 → w103981 → w380884 → v900284 → w348885
def w443028 : Prop := w792033 → w043349 → w147839 → w131507
def w097110 : Prop := v900284 → w169852 → w147839 → w006503
def w021379 : Prop := w792033 → w348885 → w131507 → w006503 → w783216
def w248943 : Prop :=
  w325526 → w900823 → w277282 → Inter → w103981 → w651424 → v152670 → w783216 → w854257
def w695735 : Prop := v436139 → w975497 → v204334 → w861184 → w854257 → v786994 → v494048

end w439130.w902588.v878938
