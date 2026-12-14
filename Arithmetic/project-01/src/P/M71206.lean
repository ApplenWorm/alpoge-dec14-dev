import P.M69148

noncomputable section

open MvPolynomial Topology w341306 MeasureTheory Matrix
open Filter hiding map

namespace w675311

section Defs
variable {k A J' : Type} [Field k] [CommRing A] {σ : v088177} {p : ℕ}

def w668941 {ι : Type} [Fintype ι] [DecidableEq ι] (π : (ι → Fin p) → A) (v : ι → Fin p → A) : A :=
  ∑ I, π I * ∏ i, v i (I i)

variable [Algebra k ℂ] [Algebra k A]

def v680926 {N : ℕ} (δ : Fin p → Derivation k A A) (G : J' → v288669 N A) (φ : A →ₐ[k] ℂ) (v : Fin p → ℂ) : J' → w704041 N :=
  ∑ a, v a • w910061 (φ : A →+* ℂ) fun j => w106649 (δ a) (G j)

def w737743 (ϑ : v512374 σ J') (δ : Fin p → Derivation k A A) (G' : J' → v288669 σ.N' A) (P : w689945 σ A) (φ : A →ₐ[k] ℂ) {j : ℕ}
    (v : Fin j → Fin p → ℂ) : w807669 := ϑ (w910061 (φ : A →+* ℂ) G') (P.w910061 (φ : A →+* ℂ)) j fun i => v680926 δ G' φ (v i)

variable {K L : Type} [Field K] [Field L]

def w252939 (k : Type) [Field k] [Algebra k L] [Algebra K L] (O : ValuationSubring L) (Z : Set K) (τ : Fin p → K) {m : ℕ}
    (π : (Fin m → Fin p) → L) : Prop := ∃ (q : ℕ) (z : Fin q → K) (c : Fin p → Fin q → L)
  (M M' : Matrix (Fin p) (Fin p) L), (∀ i, z i ≠ 0 ∧ z i ∈ Z) ∧ (∀ b i, c b i ∈ O) ∧
  (∀ (D : Derivation k L L) (b : Fin p),
    ∑ a, M b a * D (algebraMap K L (τ a)) = ∑ i, c b i * (D (algebraMap K L (z i)) / algebraMap K L (z i))) ∧
  M' * Mᵀ = 1 ∧ ∀ i (I : Fin m → Fin p), algebraMap K L (v122109 τ i) * w668941 π (fun t => M' (I t)) ∈ O

def w410675 (k : Type) [Field k] [Algebra k K] (O : ValuationSubring K) (Z : Set K) (τ : Fin p → K) {m : ℕ}
    (π : (Fin m → Fin p) → K) : Prop := ∃ (q : ℕ) (z : Fin q → K) (t : Fin p → Fin q → K), (∀ i, z i ≠ 0 ∧ z i ∈ Z) ∧
  (∀ (D : Derivation k K K) (a : Fin p), D (τ a) = ∑ i, t a i * (D (z i) / z i)) ∧
    ∀ i (I : Fin m → Fin q), v122109 τ i * w668941 π (fun s a => t a (I s)) ∈ O

end Defs

def w416059 (Q : ∀ (k E : Type) [Field k] [Algebra k ℂ] [Field E] [Algebra k E] (p m : ℕ) (A : Subalgebra k E)
    (_ : Fin p → A) (_ : Fin p → Derivation k E E) (_ : Fin p → Derivation k A A) (_ : Fin m → A), Prop) : Prop :=
  ∀ (k E : Type) [Field k] [Algebra k ℂ] [Field E] [Algebra k E] (p m : ℕ) (A : Subalgebra k E) (τ : Fin p → A)
    (δ₀ : Fin p → Derivation k E E) (δ : Fin p → Derivation k A A) (y : Fin m → A), v696127 (fun i => (τ i : E)) δ₀ →
    w774392 (fun i => (τ i : E)) δ₀ (fun i => (y i : E)) A → (∀ i (x : A), (δ i x : E) = δ₀ i x) → Q k E p m A τ δ₀ δ y

def w605869 : Prop := w416059 fun k _ _ _ _ _ _ _ A τ _ _ y => ∃ (B : ℝ) (c : ℕ), 1 ≤ B ∧ ∀ (φ : A →ₐ[k] ℂ) (R : ℝ),
  1 ≤ R → (∀ i, ‖φ (y i)‖ ≤ R) → ∃ Φ, w166675 τ (Metric.ball (fun i => φ (τ i)) (B * R ^ c)⁻¹) Φ ∧
    Φ (fun i => φ (τ i)) = φ ∧ ∀ w ∈ Metric.ball (fun i => φ (τ i)) (B * R ^ c)⁻¹, ∀ i, ‖Φ w (y i) - φ (y i)‖ ≤ 1 / 2

def w742713 : Prop := w416059 fun k E _ _ _ _ p _ A τ _ δ _ => ∀ (U : Set (Fin p → ℂ)) (Φ : _ → A →ₐ[k] ℂ),
  w166675 τ U Φ → (∀ w ∈ U, ∀ x v, fderiv ℂ (fun w' => Φ w' x) w v = ∑ a, v a * Φ w (δ a x)) ∧
    ∀ (Δ : MvPolynomial (Fin p) k) (A' : Subalgebra k E) (h : A ≤ A'), Δ ≠ 0 →
      A' = Algebra.adjoin k (insert (aeval (fun i => (τ i : E)) Δ)⁻¹ (A : Set E)) →
      (∀ φ φ' : A' →ₐ[k] ℂ, aeval (fun i => φ (Subalgebra.inclusion h (τ i))) Δ ≠ 0 ∧
        (φ.comp (Subalgebra.inclusion h) = φ'.comp (Subalgebra.inclusion h) → φ = φ')) ∧
      ∃ Φ' : _ → A' →ₐ[k] ℂ, w166675 (fun i => Subalgebra.inclusion h (τ i)) {w ∈ U | aeval w Δ ≠ 0} Φ' ∧
        ∀ w ∈ U, aeval w Δ ≠ 0 → (Φ' w).comp (Subalgebra.inclusion h) = Φ w

def w112353 : Prop := w416059 fun k _ _ _ _ _ _ _ A τ _ _ _ => ∀ g : A, g ≠ 0 → (∃ φ : A →ₐ[k] ℂ, φ g ≠ 0) ∧
  ∀ (U) (Φ : _ → A →ₐ[k] ℂ), w166675 τ U Φ → ∀ w ∈ U, ∃ᶠ w' in 𝓝 w, Φ w' g ≠ 0

def w727392 : Prop := ∀ (p : ℕ) (k A J J' : Type) [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] [Fintype J]
  [Fintype J'] (U : Set (Fin p → ℂ)) (Φ : (Fin p → ℂ) → A →ₐ[k] ℂ), IsOpen U →
  (∀ x, AnalyticOnNhd ℂ (fun w => Φ w x) U) →
  (∀ (N n d a b : ℕ) (G : J → v288669 N A), w128340 n d a b G → w128340 n d 0 0 G ∧
    w505523 n d a b U (fun w => w910061 (Φ w : A →+* ℂ) G) ∧ ∀ (q : ℕ) (δ : Fin q → Derivation k A A) (c : Fin q → ℂ) w v,
      (∀ x, fderiv ℂ (fun w' => Φ w' x) w v = ∑ i, c i * Φ w (δ i x)) →
        w219778 d (fun w => w910061 (Φ w : A →+* ℂ) G) w v = v680926 δ G (Φ w) c) ∧
  ∀ (σ : v088177) (G : J → v288669 σ.N A) (G' : J' → v288669 σ.N' A) (P : w689945 σ A), w128340 σ.n σ.d 0 0 G →
    w128340 (σ.r * σ.n) σ.d' 0 0 G' → w039318 G G' P → v372544 U (fun w => w910061 (Φ w : A →+* ℂ) G)
      (fun w => w910061 (Φ w : A →+* ℂ) G') fun w => P.w910061 (Φ w : A →+* ℂ)

structure w374004 (k : Type) {A J J' : Type} [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] {σ : v088177} (u u' : ℕ)
    (θ : v821188 σ.N' J') (ϑ : v512374 σ J') (ν : (J' → w704041 σ.N') → w689945 σ ℂ → ℝ) (G : J → v288669 σ.N A) (G' : J' → v288669 σ.N' A)
    (P : w689945 σ A) : Prop where
  iter : w146806 J u u' θ ϑ ν
  base : w128340 σ.n σ.d 0 0 G
  top : w128340 (σ.r * σ.n) σ.d' 0 0 G'
  patch : w039318 G G' P
  ne : w376285 k G' P

def w191989 : Prop := ∀ (s N n d u u' : ℕ) (e : w711835 s N (N - (n + 1)) d), ∃ u₁ : ℕ,
  w416059 fun k _ _ _ _ _ p _ A _ _ δ _ => ∀ (N' d' r q e' : ℕ) (l S) (J' : Type) [Fintype J'] θ ϑ ν (F : w572068 s N A) G'
    (P : w689945 ⟨N, n, d, N', d', r, q, e', l, S⟩ A) (g : GL (Fin N) A), w374004 (J' := J') k u u' θ ϑ ν (w553143 d F) G' P →
    w294144 d F → w128340 n d 0 0 (w553143 d (w547636 g.val F)) → ∃ B : ℝ, ∀ (φ : A →ₐ[k] ℂ) (t : Fin e.t) (j : ℕ)
      (v : Fin j → Fin p → ℂ) (R ρ : ℝ), 1 ≤ R → 0 < ρ → (∀ α, ‖φ ((w547636 g.val F).coeff α)‖ ≤ R ∧
        ∀ i, ‖∑ a, v i a * φ (δ a ((w547636 g.val F).coeff α))‖ ≤ ρ) →
      ‖w737743 ϑ δ G' P φ v‖ * ‖φ (w080660 (w547636 g.val F) (e.φ t))‖ ^ (u' * j) ≤ (B * R ^ u₁ * ρ) ^ j * ‖w737743 ϑ δ G' P φ ![]‖

def w766147 : Prop := ∀ (N n d p : ℕ) (J : Type) [Fintype J] (c : ℝ) (θ : v821188 N J) (k E : Type) [Field k]
  [Algebra k ℂ] [Field E] [Algebra k E] (G₀ : J → v288669 N E), w869881 n d 0 0 c θ → w128340 n d 0 0 G₀ →
  ∃ T : Set E, T.Finite ∧ ∀ (A' A : Subalgebra k E) (e : E) (D : Fin p → Derivation k E E)
    (δ : Fin p → Derivation k A A) (M : Matrix (Fin p) (Fin p) A) (G : J → v288669 N A), w769887 T A' e D → A' ≤ A →
    e⁻¹ ∈ A → w910061 (A.val : A →+* E) G = G₀ → (∀ b (x : A), D b x = ∑ a, (M b a : E) * δ a x) →
      ∃ (q : ℕ) (y : Fin q → A) (B : ℝ), (∀ i, (y i : E) ∈ A') ∧ ∀ (φ : A →ₐ[k] ℂ) b,
        ‖θ (w910061 (φ : A →+* ℂ) G) (v680926 δ G φ fun a => φ (M b a))‖ ^ 2 ≤ B * ∑ i, ‖φ (y i)‖ ^ 2

def w568716 : Prop := ∀ p : ℕ, ∃ C : ℝ, ∀ (v : (Fin p → ℂ) → ℝ) (w₀ : Fin p → ℂ) (r K B : ℝ) (Δ : MvPolynomial (Fin p) ℂ),
  0 < r → K * r ^ 2 ≤ 1 → eval w₀ Δ ≠ 0 → (∀ w ∈ Metric.ball w₀ r, eval w Δ ≠ 0 → ContinuousAt v w ∧ 0 < v w ∧ v w ≤ B ∧
    ∀ z, v788731 (fun t => v (w + t • z)) 0 (-(K * ‖z‖ ^ 2))) →
    ENNReal.ofReal (v w₀ * r ^ (2 * p)) ≤
      ENNReal.ofReal C * ∫⁻ w in {w ∈ Metric.ball w₀ r | eval w Δ ≠ 0}, ENNReal.ofReal (v w)

def v381901 : Prop := ∀ (p : ℕ) (w₀ : Fin p → ℂ) (r : ℝ) (Δ : MvPolynomial (Fin p) ℂ),
  IsPreconnected {w ∈ Metric.ball w₀ r | eval w Δ ≠ 0}

def v992012 : Prop := w416059 fun k E _ _ _ _ p _ A₀ τ _ _ y => ∀ c : ℕ, ∃ κ : ℕ, ∀ (Δ : MvPolynomial (Fin p) k)
  (A : Subalgebra k E) (h : A₀ ≤ A) (δ : Fin p → Derivation k A A) (σ : v088177) (J J' : Type) [Fintype J] [Fintype J']
  u u' θ ϑ ν (G : J → v288669 σ.N A) (G' : J' → v288669 σ.N' A) (P : w689945 σ A) (B₀ : ℝ), Δ ≠ 0 →
  A = Algebra.adjoin k (insert (aeval (fun i => (τ i : E)) Δ)⁻¹ (A₀ : Set E)) →
  (∀ (U) (Φ : _ → A →ₐ[k] ℂ), w166675 (fun i => Subalgebra.inclusion h (τ i)) U Φ → ∀ w ∈ U, ∀ x v,
    fderiv ℂ (fun w' => Φ w' x) w v = ∑ a, v a * Φ w (δ a x)) → w374004 k u u' θ ϑ ν G G' P →
  w834019 k (fun i => Subalgebra.inclusion h (y i)) G G' P →
  w214270 k κ (fun i => Subalgebra.inclusion h (τ i)) (fun i => Subalgebra.inclusion h (y i)) G' P →
  (∀ (φ : A →ₐ[k] ℂ) (R : ℝ) v, 1 ≤ R → (∀ i, ‖φ (Subalgebra.inclusion h (y i))‖ ≤ R) →
    ‖w737743 ϑ δ G' P φ ![v]‖ ≤ B₀ * R ^ c * ‖v‖ * ‖w737743 ϑ δ G' P φ ![]‖) →
    ∃ B : ℝ, ∀ φ : A →ₐ[k] ℂ,
      ‖w737743 ϑ δ G' P φ ![]‖ ^ 2 * (1 + ∑ i, ‖φ (Subalgebra.inclusion h (τ i))‖ ^ 2) ≤ B

def w262510 (Q : ∀ (E : Type) [Field E] [Algebra ℂ E] (p m : ℕ) (A : Subalgebra ℂ E) (_ : Fin p → A)
    (_ : Fin p → Derivation ℂ E E) (_ : Fin p → Derivation ℂ A A) (_ : Fin m → A), Prop) : Prop :=
  ∀ (E : Type) [Field E] [Algebra ℂ E] (p m : ℕ) (A : Subalgebra ℂ E) (τ : Fin p → A)
    (δ₀ : Fin p → Derivation ℂ E E) (δ : Fin p → Derivation ℂ A A) (y : Fin m → A), v696127 (fun i => (τ i : E)) δ₀ →
    w774392 (fun i => (τ i : E)) δ₀ (fun i => (y i : E)) A → (∀ i (x : A), (δ i x : E) = δ₀ i x) → Q E p m A τ δ₀ δ y

def w969428 : Prop := w262510 fun E _ _ _ _ A τ _ _ y => ∀ (W : (A →ₐ[ℂ] ℂ) → ℝ) (π : (A →ₐ[ℂ] ℂ) → ℂ) (B : ℝ) (c : ℕ),
  (∃ φ, 0 < W φ) → (∀ φ R, 1 ≤ R → (∀ i, ‖φ (y i)‖ ≤ R) → 0 ≤ W φ ∧ (1 + ‖π φ‖ ^ 2) * W φ ≤ B * R ^ c) →
  (∀ U Φ, w166675 τ U Φ → ∀ w ∈ U, ContinuousAt (fun w' => W (Φ w')) w ∧
    (W (Φ w) = 0 → ∃ C : ℝ, ∀ᶠ w' in 𝓝 w, W (Φ w') ≤ C * ‖w' - w‖) ∧ (0 < W (Φ w) →
      AnalyticAt ℂ (fun w' => π (Φ w')) w ∧ ∀ z, v788731 (fun t => W (Φ (w + t • z))) 0 0)) →
    ∃ f g : A, g ≠ 0 ∧ ∀ φ : A →ₐ[ℂ] ℂ, φ g ≠ 0 → 0 < W φ ∧ π φ = φ f / φ g

def w075121 : Prop := w262510 fun _ _ _ _ _ A τ _ _ _ => ∀ ν : (A →ₐ[ℂ] ℂ) → ℝ,
  (∀ U Φ, w166675 τ U Φ → ∀ w ∈ U, ∀ᶠ w' in 𝓝 w, ν (Φ w') = ν (Φ w)) → ∀ φ φ', ν φ = ν φ'

structure w744949 {A J' : Type} [CommRing A] [Algebra ℂ A] {σ : v088177} {p j ρ : ℕ} (ϑ : v512374 σ J')
    (δ : Fin p → Derivation ℂ A A) (G' : J' → v288669 σ.N' A) (P : w689945 σ A) (W : (A →ₐ[ℂ] ℂ) → ℝ)
    (f : (Fin ρ × Fin j → Fin p) → A) (g : A) : Prop where
  pos : 0 < ρ ∧ g ≠ 0 ∧ ∃ I, f I = g
  last : ∀ φ (v : Fin (j + 1) → Fin p → ℂ), w737743 ϑ δ G' P φ v = 0
  gram : ∀ φ : A →ₐ[ℂ] ℂ, φ g ≠ 0 → 0 < W φ ∧ ∀ v : Fin ρ × Fin j → Fin p → ℂ,
    W φ * ‖w668941 (fun I => φ (f I)) v‖ ^ 2 = w923969 fun a => w737743 ϑ δ G' P φ fun i => v (a, i)

def v084879 : Prop := w262510 fun _ _ _ p _ A _ _ δ y => ∀ (σ : v088177) (J J' : Type) [Fintype J] [Fintype J'] u u' θ ϑ ν
  (G : J → v288669 σ.N A) (G' : J' → v288669 σ.N' A) (P : w689945 σ A) (B : ℝ) (c : ℕ), w374004 ℂ u u' θ ϑ ν G G' P →
  (∀ (φ : A →ₐ[ℂ] ℂ) (R : ℝ) (j : ℕ) (I : Fin j → Fin p), 1 ≤ R → (∀ i, ‖φ (y i)‖ ≤ R) →
    ‖w737743 ϑ δ G' P φ fun i => Pi.single (I i) 1‖ ≤ (B * R ^ c) ^ (j + 1)) →
    ∃ (j ρ : ℕ) (W : _) (f : (Fin ρ × Fin j → Fin p) → A) (g : A), w744949 ϑ δ G' P W f g

def w429200 : Prop := ∀ (A J J' : Type) [CommRing A] [Algebra ℂ A] [Fintype J] [Fintype J'] (σ : v088177) (p j ρ : ℕ)
  u u' θ ϑ ν (τ : Fin p → A) (δ : Fin p → Derivation ℂ A A) (G : J → v288669 σ.N A) (G' : J' → v288669 σ.N' A) (P : w689945 σ A) W
  (f : (Fin ρ × Fin j → Fin p) → A) (g : A), w374004 ℂ u u' θ ϑ ν G G' P → w744949 ϑ δ G' P W f g → IsUnit g →
  (∀ a b, δ a (τ b) = if a = b then 1 else 0) → w109492 δ fun φ => W φ * (1 + ∑ i, ‖φ (τ i)‖ ^ 2) ^ ρ

def w289413 {k A J' κ : Type} [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] [Fintype κ] {σ : v088177} {p : ℕ}
    (ϑ : v512374 σ J') (ν : (J' → w704041 σ.N') → w689945 σ ℂ → ℝ) (δ : Fin p → Derivation k A A) (G' : J' → v288669 σ.N' A)
    (P : w689945 σ A) (M : Matrix (Fin p) (Fin p) A) (a : κ → A) (b : A) : Prop := ∃ B : ℝ, ∀ (φ : A →ₐ[k] ℂ) (j : ℕ)
  (I : Fin j → Fin p), ‖w737743 ϑ δ G' P φ fun i c => φ (M (I i) c)‖ ^ 2 * ‖φ b‖ ^ (2 * j) ≤
    (B * (1 + ν (w910061 (φ : A →+* ℂ) G') (P.w910061 (φ : A →+* ℂ)) ^ 2) * ∑ β, ‖φ (a β)‖ ^ 2) ^ j * ‖w737743 ϑ δ G' P φ ![]‖ ^ 2

def w062374 : Prop := w416059 fun k _ _ _ _ _ p _ A _ _ δ _ => ∀ (σ : v088177) (J J' κ : Type) [Fintype J] [Fintype J']
  [Fintype κ] u u' θ ϑ ν (G : J → v288669 σ.N A) (G' : J' → v288669 σ.N' A) (P : w689945 σ A) (M : Matrix (Fin p) (Fin p) A)
  (a : κ → A) (B : ℝ), w374004 k u u' θ ϑ ν G G' P → (∀ (φ : A →ₐ[k] ℂ) b,
    ‖θ (w910061 (φ : A →+* ℂ) G') (v680926 δ G' φ fun c => φ (M b c))‖ ^ 2 ≤ B * ∑ i, ‖φ (a i)‖ ^ 2) → w289413 ϑ ν δ G' P M a 1

def w755805 : Prop := w416059 fun k _ _ _ _ _ p _ A _ _ δ _ => ∀ (s N n d N' d' r q e' : ℕ) (l S) (J' : Type)
  [Fintype J'] u u' θ ϑ ν (e : w711835 s N (N - (n + 1)) d) (F : w572068 s N A) G' (P : w689945 ⟨N, n, d, N', d', r, q, e', l, S⟩ A)
  (g : GL (Fin N) A) (t : Fin e.t) (M : Matrix (Fin p) (Fin p) A), w374004 (J' := J') k u u' θ ϑ ν (w553143 d F) G' P →
  w294144 d F → w128340 n d 0 0 (w553143 d (w547636 g.val F)) → ∃ (m : ℕ) (a : Fin m → A),
    (∀ C : Subring A, (∀ α, (w547636 g.val F).coeff α ∈ C ∧ ∀ i, ∑ c, M i c * δ c ((w547636 g.val F).coeff α) ∈ C) →
      ∀ β, a β ∈ C) ∧ w289413 ϑ ν δ G' P M a (w080660 (w547636 g.val F) (e.φ t) ^ u')

def w133071 : Prop := ∀ (k k' A A' J J' : Type) [Field k] [Field k'] [Algebra k ℂ] [Algebra k' ℂ] [CommRing A]
  [CommRing A'] [Algebra k A] [Algebra k' A'] [Fintype J] [Fintype J'] (σ : v088177) (p : ℕ) u u' θ ϑ ν (j : A →+* A')
  (δ : Fin p → Derivation k A A) (δ' : Fin p → Derivation k' A' A') (G : J → v288669 σ.N A) (G' : J' → v288669 σ.N' A)
  (P : w689945 σ A) (res : (A' →ₐ[k'] ℂ) → A →ₐ[k] ℂ), (∀ φ x, res φ x = φ (j x)) → (∀ a x, δ' a (j x) = j (δ a x)) →
  w374004 k u u' θ ϑ ν G G' P → w374004 k' u u' θ ϑ ν (w910061 j G) (w910061 j G') (P.w910061 j) ∧
    (∀ φ (i : ℕ) (v : Fin i → Fin p → ℂ), w737743 ϑ δ' (w910061 j G') (P.w910061 j) φ v = w737743 ϑ δ G' P (res φ) v) ∧
    ∀ (κ : Type) [Fintype κ] (M : Matrix (Fin p) (Fin p) A) (a : κ → A) b, w289413 ϑ ν δ G' P M a b →
      w289413 ϑ ν δ' (w910061 j G') (P.w910061 j) (M.map j) (j ∘ a) (j b)

def w637022 : Prop := w685459 fun s N n d _ _ p E _ _ τ δ F => ∀ [Algebra w340002 ℂ], ∃ (N' d' r q e q' u u' : ℕ)
  (l : _) (S : _) (c : ℝ) (θ : v821188 N' (Fin q')) (ϑ : _) (ν : _) (G' : Fin q' → v288669 N' E),
  w869881 (r * n) d' 0 0 c θ ∧ w128340 (r * n) d' 0 0 G' ∧ ∀ T : Set E, T.Finite → ∃ (m : ℕ) (A : Subalgebra w340002 E)
    (τ₁ : Fin p → A) (y : Fin m → A) (δ₁ : Fin p → Derivation w340002 A A) (F₁ : w572068 s N A) (G₁ : Fin q' → v288669 N' A)
    (P : w689945 ⟨N, n, d, N', d', r, q, e, l, S⟩ A) (B : ℝ), (fun i => (τ₁ i : E)) = τ ∧
    w774392 τ δ (fun i => (y i : E)) A ∧ T ⊆ A ∧ (∀ i (x : A), (δ₁ i x : E) = δ i x) ∧ map (A.val : A →+* E) F₁ = F ∧
    w910061 (A.val : A →+* E) G₁ = G' ∧ w374004 w340002 u u' θ ϑ ν (w553143 d F₁) G₁ P ∧
      ∀ φ : A →ₐ[w340002] ℂ, ‖w737743 ϑ δ₁ G₁ P φ ![]‖ ^ 2 * (1 + ∑ i, ‖φ (τ₁ i)‖ ^ 2) ≤ B

def w257369 (k E : Type) [Field k] [Algebra k ℂ] [Field E] [Algebra k E] (p : ℕ) (A : Subalgebra k E) (τ : Fin p → A)
    (δ : Fin p → Derivation k A A) : Prop := ∀ (σ : v088177) (J J' H : Type) [Fintype J] [Fintype J'] [Fintype H]
  (κ : H → Type) [∀ h, Fintype (κ h)] u u' θ ϑ ν (G : J → v288669 σ.N A) (G' : J' → v288669 σ.N' A) (P : w689945 σ A)
  (M : H → Matrix (Fin p) (Fin p) A) (a : ∀ h, κ h → A) (b : H → A) (B : ℝ), 0 < p → w374004 k u u' θ ϑ ν G G' P →
  (∀ φ : A →ₐ[k] ℂ, ‖w737743 ϑ δ G' P φ ![]‖ ^ 2 * (1 + ∑ i, ‖φ (τ i)‖ ^ 2) ≤ B) →
  (∀ h, w289413 ϑ ν δ G' P (M h) (a h) (b h)) → (∃ h, M h = 1 ∧ IsUnit (b h)) →
    ∃ (m : ℕ) (π : (Fin m → Fin p) → E), π ≠ 0 ∧ ∀ O : ValuationSubring E, Over k O → ∀ h, (∀ β, (a h β : E) ∈ O) →
      O.valuation (b h : E) = 1 → ∀ i (I : Fin m → Fin p), (v122109 τ i : A) * w668941 π (fun t c => (M h (I t) c : E)) ∈ O

def w011356 : Prop := w262510 fun E _ _ p _ A τ _ δ _ => w257369 ℂ E p A τ δ

def w429500 : Prop := ∀ (k E : Type) [Field k] [IsAlgClosed k] [Algebra k ℂ] [Field E] [Algebra k E] (p : ℕ)
  (τ : Fin p → E) (δ : Fin p → Derivation k E E), v696127 τ δ → ∃ (E' : Type) (_ : Field E') (_ : Algebra ℂ E')
    (j : E →+* E') (δ' : Fin p → Derivation ℂ E' E'), v696127 (j ∘ τ) δ' ∧
    (∀ c, j (algebraMap k E c) = algebraMap ℂ E' (algebraMap k ℂ c)) ∧ (∀ a x, δ' a (j x) = j (δ a x)) ∧
    IntermediateField.adjoin ℂ (Set.range j) = ⊤ ∧
    (∀ x : E', (∀ O : ValuationSubring E', Over ℂ O → Set.range j ⊆ O → x ∈ O) → x ∈ Submodule.span ℂ (Set.range j)) ∧
    ∀ O : ValuationSubring E, Over k O → ∃ O' : ValuationSubring E', Over ℂ O' ∧ O'.comap j = O ∧
      ∀ (q : ℕ) (c : Fin q → ℂ) (x : Fin q → E), LinearIndependent k c → ∑ i, c i • j (x i) ∈ O' → ∀ i, x i ∈ O

def w613649 : Prop := w416059 fun k E _ _ _ _ p _ A τ _ δ _ => IsAlgClosed k → w257369 k E p A τ δ

def w329409 : Prop := ∀ (k E : Type) [Field k] [CharZero k] [Field E] [Algebra k E] (p : ℕ) (τ : Fin p → E) (T : Set E),
  (⊤ : IntermediateField k E).FG → IsTranscendenceBasis k τ → T.Finite →
    ∃ (q : ℕ) (A : Fin q → Subalgebra k E) (e : Fin q → E) (D : Fin q → Fin p → Derivation k E E) (z : Fin q → Fin p → E),
      (∀ ν, w769887 T (A ν) (e ν) (D ν)) ∧ ∀ O : ValuationSubring E, Over k O → ∃ ν, (∀ a ∈ A ν, a ∈ O) ∧
        (∀ b i, D ν b (z ν i) / z ν i ∈ O) ∧ O.valuation (Matrix.of fun b i => D ν b (z ν i) / z ν i).det = 1

def w565689 : Prop := w685459 fun s N n d _ _ p E _ _ τ δ F => ∀ (J : Type) [Finite J] (h : J → GL (Fin N) E), 0 < p →
  ∃ (m : ℕ) (π : (Fin m → Fin p) → E), π ≠ 0 ∧ ∀ O : ValuationSubring E, Over w340002 O →
    (∃ (z : Fin p → E) (M' : Matrix (Fin p) (Fin p) E), M' * (Matrix.of fun a b => δ a (z b) / z b) = 1 ∧
      ∀ i (I : Fin m → Fin p), v122109 τ i * w668941 π (fun t => M' (I t)) ∈ O) ∧
    ∀ j, w966096 (N - (n + 1)) d O (w547636 (h j).val F) → ∃ (α : Fin p → v973332 s N →₀ ℕ) (M' : Matrix (Fin p) (Fin p) E),
      M' * (Matrix.of fun a b => δ a ((w547636 (h j).val F).coeff (α b))) = 1 ∧
        ∀ i (I : Fin m → Fin p), v122109 τ i * w668941 π (fun t => M' (I t)) ∈ O

def w365001 : Prop := ∀ (s N n d a b p : ℕ) (L J : Type) [Field L] [CharZero L] [IsAlgClosed L] [Finite J]
  (τ : Fin p → L) (F : w572068 s N L) (h : J → GL (Fin N) L), 0 < a → 0 < b → 0 < p → AlgebraicIndependent ℚ τ →
  w371974 n d a b F → (∀ (D : Derivation ℚ L L) Y, w814801 D F = w393319 Y F → ∀ a, D (τ a) = 0) →
  (∀ D : Derivation ℚ L L, (∀ a, D (τ a) = 0) → w814801 D F = 0 ∧ ∀ j i i', D ((h j).val i i') = 0) →
  ∃ (m : ℕ) (π : (Fin m → Fin p) → L), π ≠ 0 ∧ ∀ O : ValuationSubring L, Over ℚ O →
    (∃ (z : Fin p → L) (M M' : Matrix (Fin p) (Fin p) L), M' * Mᵀ = 1 ∧
      (∀ (D : Derivation ℚ L L) b, ∑ a, M b a * D (τ a) = D (z b) / z b) ∧
        ∀ i (I : Fin m → Fin p), v122109 τ i * w668941 π (fun t => M' (I t)) ∈ O) ∧
    ∀ j, w966096 (N - (n + 1)) d O (w547636 (h j).val F) → ∃ (α : Fin p → v973332 s N →₀ ℕ) (M M' : Matrix (Fin p) (Fin p) L),
      M' * Mᵀ = 1 ∧ (∀ (D : Derivation ℚ L L) b, ∑ a, M b a * D (τ a) = D ((w547636 (h j).val F).coeff (α b))) ∧
        ∀ i (I : Fin m → Fin p), v122109 τ i * w668941 π (fun t => M' (I t)) ∈ O

def w420539 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (p m : ℕ) (τ : Fin p → K)
  (π : (Fin m → Fin p) → AlgebraicClosure K), π ≠ 0 → ∃ (m' : ℕ) (π' : (Fin m' → Fin p) → K), π' ≠ 0 ∧
    ∀ (O : ValuationSubring K) (Z : Set K), (∀ O' : ValuationSubring (AlgebraicClosure K),
      O'.comap (algebraMap K _) = O → w252939 k O' Z τ π) → w410675 k O Z τ π'

def w230302 : Prop := ∀ (s N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (F : w572068 s N K) (𝒯 : Set (Set K)), 0 < a →
  0 < b → w371974 n d a b F → 𝒯.Finite →
  (∀ T ∈ 𝒯, ∀ O : ValuationSubring K, Over ℚ O → T ⊆ O → v379426 (N - (n + 1)) d O F) →
    ∃ (p m : ℕ) (τ : Fin p → K) (π : (Fin m → Fin p) → K) (g : GL (Fin N) (AlgebraicClosure K)),
      AlgebraicIndependent ℚ τ ∧ π ≠ 0 ∧
      (∀ α, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun a => algebraMap K (AlgebraicClosure K) (τ a)))
        ((w547636 g.val (map (algebraMap K (AlgebraicClosure K)) F)).coeff α)) ∧
      ∀ O : ValuationSubring K, Over ℚ O → w410675 ℚ O {z | (∃ T ∈ 𝒯, T ⊆ O) → O.valuation z = 1} τ π

def w909216 : Prop := ∀ (N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (I : Ideal (MvPolynomial (Fin N) K))
  (𝒯 : Set (Set K)), 0 < a → 0 < b → w887255 n d a b I → w958147 I → 𝒯.Finite →
  (∀ T ∈ 𝒯, ∀ O : ValuationSubring K, Over ℚ O → T ⊆ O → w060234 n d a b O I) →
    ∃ (p m : ℕ) (τ : Fin p → K) (π : (Fin m → Fin p) → K) (h : GL (Fin N) (AlgebraicClosure K))
      (G : Set (MvPolynomial (Fin N) (AlgebraicClosure K))), AlgebraicIndependent ℚ τ ∧ π ≠ 0 ∧
      (∀ f ∈ G, ∀ α, IsAlgebraic
        (IntermediateField.adjoin ℚ (Set.range fun a => algebraMap K (AlgebraicClosure K) (τ a))) (f.coeff α)) ∧
      (∀ f, f ∈ move h (I.map (map (algebraMap K (AlgebraicClosure K)))) ↔ v795985 (Ideal.span G) f) ∧
      ∀ O : ValuationSubring K, Over ℚ O → w410675 ℚ O {z | (∃ T ∈ 𝒯, T ⊆ O) → O.valuation z = 1} τ π

end w675311
