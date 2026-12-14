import P.M89319

noncomputable section

namespace w439130.w893729

open Module w902588 IntermediateField Polynomial
open scoped NNReal Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] (v : k → ℝ) (X : Frame k K) {s r : ℕ} (b : Fin s → k)

def v159054 (φ : K) : k[X] := Classical.epsilon fun p => aeval (AdjoinSimple.gen k X.x) p = Algebra.trace k⟮X.x⟯ K φ

def v957260 : ℕ := finrank k⟮X.x⟯ K

def v809484 : K := ∏ i, (X.x - algebraMap k K (b i))

structure v782116 : Prop where
  inj : Function.Injective b
  two : 2 ≤ s
  w444202 : ∀ y : w877358 k K, y.v494659 0 X.x → X.K y ≠ 0 → y.val X.x ∈ Set.range b
  inf : ∀ y : w877358 k K, y.v494659 (-1) X.x

def w290733 (p : k[X]) (c : k) (ρ : ℝ) : ℝ := ⨆ j, v ((taylor c p).coeff j) * ρ ^ j

def w648733 (w : ℕ) (φ : K) (c : k) (ρ : ℝ) : ℝ :=
  (⨆ i : Fin (v957260 X), w290733 v (v159054 X ((φ * v809484 X b ^ w) ^ (i.1 + 1))) c ρ ^ (1 / (i.1 + 1 : ℝ))) *
    (ρ / ∏ j, max ρ (v (c - b j))) ^ w

def w482155 (w : ℕ) (φ : K) : ℝ := ⨆ π : Fin s × Fin s, w648733 v X b w φ (b π.1) (v (b π.1 - b π.2))

def v908891 (u : Fin s → k) (φ : K) : k :=
  ∑ i, u i * (v159054 X (φ * v809484 X b)).eval (b i) / ∏ j ∈ Finset.univ.erase i, (b i - b j)

def v836415 (u : Fin s → k) (π : Fin s × Fin s) : k := (u π.1 - u π.2) / (b π.1 - b π.2)

def v798554 (u : Fin r → Fin s → k) (n : ℕ) : ℝ := Real.log (⨆ (q : Fin (n + 1)) (σ : (Fin q → Fin r) × (Fin q → Fin s × Fin s)),
  v (Matrix.of fun i j => v836415 b (u (σ.1 i)) (σ.2 j)).det)

abbrev dim (g w : ℕ) : ℕ := (2 * w - 1) * (g - 1)

def w623087 (w : ℕ) {n : ℕ} (e : Fin n → K) (δ : ℝ) : Prop := Submodule.span k (.range e) = X.R w 0 ∧ ∀ a : Fin n → k,
  (⨆ i, v (a i)) ≤ Real.exp δ * w482155 v X b w (∑ i, a i • e i) ∧ w482155 v X b w (∑ i, a i • e i) ≤ Real.exp δ * ⨆ i, v (a i)

def v248192 (A : Set K) : Set K :=
  {φ | ∃ (n : ℕ) (c : Fin n → k) (q : Fin n → K), (∀ i, q i ∈ A ∧ v (c i) ≤ 1) ∧ φ = ∑ i, c i • q i}

def v918804 (q : k) : ℝ := max 0 (-Real.log (v q))

section

variable {g : ℕ} (n₀ n₁ : ℕ) (G : ∀ w, Fin (dim g w) → K) (q : k) (ν : ℕ)

def v737671 : Set K := {η | η ∈ v248192 v (.range (G 2)) ∧ ∀ j, η * G (2 * n₀ + n₁ - 1) j ∈ v248192 v
  ({φ | ∃ i i' l, φ = (G n₀ i * X.D (G n₀ i') - G n₀ i' * X.D (G n₀ i)) * G n₁ l} ∪
    {φ | ∃ (i : Fin (dim g 2)) (l : _), ν ≤ i ∧ φ = G 2 i * G (2 * n₀ + n₁ - 1) l} ∪
    .range fun i => q • G (2 * n₀ + n₁ + 1) i)}

structure v692232 (u : Fin r → Fin s → k) (δ θ : ℝ) : Prop where
  ne : q ≠ 0
  w305471 : ∀ w ∈ ({2, n₀, n₁, 2 * n₀ + n₁ - 1, 2 * n₀ + n₁ + 1} : Finset ℕ), w623087 v X b w (G w) δ
  op : ∀ η ∈ v737671 v X n₀ n₁ G q ν, ∀ a, v (v908891 X b (u a) η) ≤ Real.exp θ

end

def w000803 (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (_ : Frame Ω F)
    (_ : Valuation Ω ℝ≥0) (s : ℕ), (Fin s → Ω) → Prop) : Prop :=
  w423212 fun L Ω F _ _ _ _ _ _ X β => 2 ≤ w236986 Ω F → ∀ (s : ℕ) (b : Fin s → Ω), v782116 X b → p L Ω F X β s b

def w073076 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [w030724 k K] (X : Frame k K) (s : ℕ)
  (b : Fin s → k), v782116 X b → (∀ u, ∃ ξ : K →ₗ[k] k, ∀ η ∈ X.R 2 0, ξ η = v908891 X b u η) ∧
    ∀ (d : Derivation ℤ k k) a, w076961 d a → ∀ η ∈ X.R 2 0, w076561 X a η = -v908891 X b (fun i => d (b i)) η

def w671344 : Prop := w000803 fun _ _ _ _ _ _ _ _ X β _ b => ∀ w : ℕ, 0 < w → ∀ φ ∈ X.R w 0,
  w482155 (fun a => β a) X b w φ = w460837 X w β φ

def w357098 : Prop := w000803 fun L Ω F _ _ _ _ _ X β s b => ∀ (r : ℕ) (u : Fin r → Fin s → Ω)
  (ξ : Fin r → F →ₗ[Ω] Ω), (∀ a, ∀ η ∈ X.R 2 0, ξ a η = v908891 X b (u a) η) →
    w767491 L X β ξ ((2 * w236986 Ω F - 2) * v798554 (fun a => β a) b u r)

def w179186 : Prop := ∀ g : ℕ, ∃ n₀ n₁ : ℕ, 2 ≤ n₀ ∧ 2 ≤ n₁ ∧ Odd n₁ ∧ ∃ A : ℝ,
  w000803 fun L Ω F _ _ _ _ _ X β s b => w236986 Ω F = g → ∀ (r ν : ℕ) (u : Fin r → Fin s → Ω)
    (ξ : Fin r → F →ₗ[Ω] Ω) (G : ∀ w, Fin (dim g w) → F) (q : Ω) (δ θ : ℝ), 0 ≤ δ → 0 ≤ θ →
    (∀ a, ∀ η ∈ X.R 2 0, ξ a η = v908891 X b (u a) η) → v692232 (fun a => β a) X b n₀ n₁ G q ν u δ θ →
      w767491 L X β ξ ((2 * g - 2) * (θ + v798554 (fun a => β a) b u r - v798554 (fun a => β a) b u 1) +
        3 * ν * v918804 (fun a => β a) q + A * δ)

def v349236 : Prop := w073076 ∧ w671344 ∧ w357098 ∧ w179186

end w439130.w893729
