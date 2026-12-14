import P.M97204

set_option autoImplicit false
noncomputable section
namespace w957154
open MeasureTheory Filter Topology Metric Set

abbrev E (k : ℕ) := Fin k → ℂ
def B (N : ℕ) : Set (E N) := ball 0 1
def w750543 {k N : ℕ} (O : Set (E k)) (ψ : E k → E N) : Prop := IsOpen O ∧ AnalyticOnNhd ℂ ψ O ∧ MapsTo ψ O (B N)
def v200799 {k n : ℕ} (O : Set (E k)) (ψ : E k → E n) : Prop :=
  IsOpen O ∧ AnalyticOnNhd ℂ ψ O ∧ InjOn ψ O ∧ ∀ t ∈ O, Function.Injective (fderiv ℂ ψ t)

structure w062698 (N : ℕ) where
  T : ∀ {k : ℕ}, Set (E k) → (E k → E N) → Measure (E k)
  loc : ∀ {k} (O O' : Set (E k)) ψ ψ', w750543 O ψ → IsOpen O' → O' ⊆ O → EqOn ψ ψ' O' → T O' ψ' = (T O ψ).restrict O'
  pull : ∀ {k} (O O' : Set (E k)) ψ γ, w750543 O ψ → v200799 O' γ → MapsTo γ O' O →
    ∀ A ⊆ O', MeasurableSet A → T O' (ψ ∘ γ) A = T O ψ (γ '' A)
  up : ∀ {k} (O K : Set (E k)), IsCompact K → K ⊆ O → ∃ C : NNReal, ∀ ψ, w750543 O ψ → T O ψ K ≤ C
  cont : ∀ {k} (O : Set (E k)) (ψ : ℕ → E k → E N) ψ', (∀ l, w750543 O (ψ l)) → w750543 O ψ' → TendstoLocallyUniformlyOn ψ ψ' atTop O →
    ∀ χ : E k → ℝ, Continuous χ → HasCompactSupport χ → tsupport χ ⊆ O → Tendsto (fun l => ∫ t, χ t ∂T O (ψ l)) atTop (𝓝 (∫ t, χ t ∂T O ψ'))
  null : ∀ {k} (O : Set (E k)) ψ (h : E k → ℂ), w750543 O ψ → IsPreconnected O → AnalyticOnNhd ℂ h O → (∃ t ∈ O, h t ≠ 0) → T O ψ {t | h t = 0} = 0

structure Box (N s κ : ℕ) where
  I : Type
  [w151872 : Countable I]
  β : I → E N → E N
  n : I → ℕ
  d : NNReal
  C : ℝ
  V : Set (E N)
  X : w062698 N
  M : w062698 N
  q : E N → E s
  l : E s → E κ
  w376402 : IsOpen V ∧ V ⊆ ball 0 (1 / 8)
  emb : ∀ i, v200799 (B N) (β i) ∧ MapsTo (β i) (B N) (ball 0 (1 / 4)) ∧ MapsTo (β i) V V ∧ LipschitzOnWith (1 / 2) (β i) (B N)
  anti : ∀ i, ∀ x ∈ B N, ∀ v, ‖v‖ ≤ Real.exp (C * n i) * ‖fderiv ℂ (β i) x v‖
  w821279 : Pairwise fun i j => Disjoint (β i '' V) (β j '' V)
  hd : 1 < d ∧ ∀ i, 0 < n i
  sum : HasSum (fun i => ((d : ℝ) ^ (N * n i))⁻¹) 1 ∧ Summable fun i => n i * ((d : ℝ) ^ (N * n i))⁻¹
  scale : ∀ i k (O : Set (E k)) ψ, w750543 O ψ →
    X.T O ψ = (d ^ (k * n i)) • X.T O (β i ∘ ψ) ∧ M.T O ψ = (d ^ (k * n i)) • M.T O (β i ∘ ψ)
  pos : X.T V id V ≠ 0
  sub : AnalyticOnNhd ℂ q (B N) ∧ AnalyticOnNhd ℂ l (q '' B N) ∧
    ∀ x ∈ B N, Function.Surjective (fderiv ℂ q x) ∧ Function.Surjective (fderiv ℂ (l ∘ q) x)
  w795628 : ∀ i, ∃ γ : E s → E s, AnalyticOnNhd ℂ γ (q '' B N) ∧ EqOn (q ∘ β i) (γ ∘ q) (B N)
  Mq : ∀ k (O : Set (E k)) ψ ψ', w750543 O ψ → w750543 O ψ' → EqOn (q ∘ ψ) (q ∘ ψ') O → M.T O ψ = M.T O ψ'
  w255389 : ∃ e : Fin κ → ℂ, (∀ j, 1 < ‖e j‖) ∧ ∀ i, ∃ (c : E κ) (a : Fin κ → Fin κ → ℂ), (∀ j k, a j k ≠ 0 → ‖e k‖ < ‖e j‖) ∧
    ∀ x ∈ B N, ∀ j, l (q x) j = e j ^ n i * l (q (β i x)) j + ∑ k, a j k * l (q (β i x)) k + c j

variable {N s κ : ℕ}
def Box.μ (X : Box N s κ) : Measure (E N) := (X.X.T X.V id X.V)⁻¹ • X.X.T X.V id
def w929671 {k : ℕ} (b : ℕ) (h : E k → ℂ) (t : E k) : Prop := h =O[𝓝 t] fun u => ‖u - t‖ ^ (b + 1)
abbrev w213904 (N b : ℕ) := Fin N → Fin (b + 1)
def w455305 {b : ℕ} (c : w213904 N b → ℂ) (z : E N) : ℂ := ∑ m, c m * ∏ i, z i ^ (m i : ℕ)
def w812906 (X : Box N s κ) (r' j : ℕ) (O : Set (E (r' + j))) (ψ : E (r' + j) → E N) : Prop :=
  (∀ᵐ t ∂X.X.T O ψ, j ≤ Module.finrank ℂ (LinearMap.range (fderiv ℂ (X.q ∘ ψ) t).toLinearMap)) ∧
  (∃ L : Submodule ℂ (E κ), Module.finrank ℂ L + s ≤ κ + j ∧ ∀ t ∈ O, ∀ t' ∈ O, X.l (X.q (ψ t)) - X.l (X.q (ψ t')) ∈ L) ∧
  ∀ (O₁ : Set (E r')) (O₂ : Set (E j)) (γ : E (r' + j) → E (r' + j)) (a₀ : E r'), IsOpen O₁ → IsOpen O₂ → a₀ ∈ O₁ →
    v200799 (image2 Fin.append O₁ O₂) γ → MapsTo γ (image2 Fin.append O₁ O₂) O →
    (∀ a ∈ O₁, ∀ t ∈ O₂, X.q (ψ (γ (Fin.append a t))) = X.q (ψ (γ (Fin.append a₀ t)))) →
    ∀ S, MeasurableSet S → (X.X.T (image2 Fin.append O₁ O₂) (ψ ∘ γ) S = 0 ↔
      ∀ᵐ t ∂X.M.T O₂ (fun t => ψ (γ (Fin.append a₀ t))), X.X.T O₁ (fun a => ψ (γ (Fin.append a t))) {a | Fin.append a t ∈ S} = 0)

structure w823593 (X : Box N s κ) (r : ℕ) (w681938 : (E r → E N) → Prop) where
  Y : Type
  [w117776 : MeasurableSpace Y]
  [sY : StandardBorelSpace Y]
  P : Measure Y
  [w462872 : IsProbabilityMeasure P]
  T : Y ≃ᵐ Y
  inv : MeasurePreserving T P P
  a : Y → X.I
  x : Y → E N
  J : ∀ b, Y → Submodule ℂ (w213904 N b → ℂ)
  w766448 : (∀ i, MeasurableSet {y | a y = i}) ∧ Measurable x ∧ ∀ b c, Measurable fun y => infDist c (J b y : Set (w213904 N b → ℂ))
  law : P.map x = X.μ
  step : ∀ᵐ y ∂P, x y = X.β (a y) (x (T y)) ∧ ∀ b c c', w929671 b (w455305 c ∘ X.β (a y) - w455305 c') (x (T y)) → (c ∈ J b y ↔ c' ∈ J b (T y))
  w042897 : ∀ η > (0 : ENNReal), ∃ (ν : Measure ℝ) (ψ : ℝ → E r → E N) (π : ℝ × E r → Y) (K : ProbabilityTheory.Kernel ℝ (E r)),
    IsFiniteMeasure ν ∧ ProbabilityTheory.IsFiniteKernel K ∧ Measurable (Function.uncurry ψ) ∧ Measurable π ∧
    (ν.compProd K).map π ≤ P ∧ 1 ≤ ν.compProd K univ + η ∧
    ∀ g, w681938 (ψ g) ∧ v200799 (B r) (ψ g) ∧ MapsTo (ψ g) (B r) (B N) ∧
      (∃ O ⊆ B r, IsOpen O ∧ MapsTo (ψ g) O X.V ∧ K g = X.X.T O (ψ g)) ∧ ∀ᵐ t ∂K g,
      x (π (g, t)) = ψ g t ∧ (∀ b c, c ∈ J b (π (g, t)) ↔ w929671 b (w455305 c ∘ ψ g) t) ∧
      ∀ᵐ t' ∂K g, ∀ k, a (T.symm^[k + 1] (π (g, t))) = a (T.symm^[k + 1] (π (g, t')))

end w957154


namespace w957154
open MeasureTheory ProbabilityTheory Filter Topology Metric Set G
open scoped Matrix.Norms.Elementwise
attribute [instance] Box.w151872 w823593.w117776 w823593.sY w823593.w462872

structure w654877 (N : ℕ) where
  lam : Fin N → ℝ
  b : ℕ
  top : ℝ
  pos : ∀ i, 0 < lam i ∧ lam i ≤ top ∧ top < (b + 1) * lam i
variable {N R s κ : ℕ} (Λ : w654877 N)
def w654877.wt (m : w213904 N (Λ.b + 1)) : ℝ := ∑ i, (m i : ℕ) * Λ.lam i
def w654877.ι : Type := {i : w213904 N (Λ.b + 1) × Bool // Λ.wt i.1 ≤ Λ.top ∧ (i.1 = 0 → i.2 = true)}
instance : Fintype Λ.ι := by classical exact inferInstanceAs (Fintype (Subtype _))
instance : DecidableEq Λ.ι := Classical.decEq _
def w654877.v204373 (i : Λ.ι) : ℝ := Λ.wt i.1.1
def w654877.w644741 (z : E N) (i : Λ.ι) : ℝ := (if i.1.2 then Complex.re else Complex.im) (∏ j, z j ^ (i.1.1 j : ℕ))
def w654877.v089970 (g : v460876 Λ.ι) (z : E N) (j : Fin N) : ℂ :=
  ∑ i : Λ.ι, if i.1.1 = Pi.single j 1 then (if i.1.2 then 1 else Complex.I) * (g.mulVec (Λ.w644741 z) i : ℝ) else 0
def w654877.w354531 (g : v460876 Λ.ι) : Prop := IsUnit g ∧ (∀ i j, g i j ≠ 0 → Λ.v204373 j ≤ Λ.v204373 i) ∧ Differentiable ℂ (Λ.v089970 g) ∧ ∀ z, g.mulVec (Λ.w644741 z) = Λ.w644741 (Λ.v089970 g z)
def w654877.w573637 (φ : E N → E N) : Prop := AnalyticAt ℂ φ 0 ∧ ∀ z, Tendsto (fun t => Λ.v089970 (w269636 Λ.v204373 t) (φ (Λ.v089970 (w269636 Λ.v204373 (-t)) z))) atTop (𝓝 z)
def w654877.v892529 (Λ : w654877 (R + s)) : w654877 R := ⟨fun i => Λ.lam (Fin.castAdd s i), Λ.b, Λ.top, fun _ => Λ.pos _⟩
instance (X : Box N s κ) : MeasurableSpace X.I := ⊤
def Box.p (X : Box N s κ) : Measure X.I := Measure.sum fun i => ((X.d ^ (N * X.n i))⁻¹ : NNReal) • Measure.dirac i
def Box.τ (X : Box N s κ) : Measure (ℕ → X.I) := Measure.infinitePi fun _ => X.p

structure v528738 (X : Box (R + s) s κ) where
  Λ : w654877 (R + s)
  z : (ℕ → X.I) × E (R + s) → E (R + s) → E (R + s)
  A : E (R + s) → v460876 Λ.ι
  F : E (R + s) → E (R + s)
  a : E (R + s) → X.I
  w766448 : Measurable (Function.uncurry z) ∧ Measurable F ∧ Measurable a ∧ Measurable A ∧ ∀ i, ∀ x ∈ X.V, F (X.β i x) = x ∧ a (X.β i x) = i
  w373745 : v665907 (X.τ.prod X.μ) (fun y => (v189870 (a y.2) y.1, F y.2)) Λ.v204373 fun y => A y.2
  emb : ∀ᵐ y ∂X.τ.prod X.μ, v200799 (B _) (z y) ∧ z y y.2 = 0 ∧
    (∃ ζ : E s → E s, AnalyticOnNhd ℂ ζ (X.q '' B _) ∧ ∀ u ∈ B _, ∀ j, z y u (Fin.natAdd R j) = ζ (X.q u) j) ∧
    (∀ i, Λ.w354531 (A (X.β i y.2)) ∧ EqOn (z (v189870 i y.1, y.2)) (Λ.v089970 (A (X.β i y.2)) ∘ z (y.1, X.β i y.2) ∘ X.β i) (B _)) ∧
    (∀ᵐ x ∂X.μ, ∃ g, Λ.w354531 g ∧ EqOn (z (y.1, x)) (Λ.v089970 g ∘ z y) (B _)) ∧
    ∀ᵐ α ∂X.τ, ∃ γ, Λ.w573637 γ ∧ z y =ᶠ[𝓝 y.2] γ ∘ z (α, y.2)
  two : ∃ G : Set ((ℕ → X.I) × E (R + s)), (∀ᵐ y ∂X.τ.prod X.μ, y ∈ G) ∧ ∀ y ∈ G, ∀ y' ∈ G,
    (y.1 = y'.1 → ∃ g, Λ.w354531 g ∧ EqOn (z y') (Λ.v089970 g ∘ z y) (B _)) ∧ (y.2 = y'.2 → ∃ γ, Λ.w573637 γ ∧ z y =ᶠ[𝓝 y.2] γ ∘ z y')
def v896959 : Prop := ∀ (R s κ : ℕ) (X : Box (R + s) s κ), Nonempty (v528738 X)

def v810589 {X : Box N s κ} {r : ℕ} {w681938} (S : w823593 X r w681938) : Prop :=
  (∀ i (c : ℕ → (b : ℕ) × (w213904 N b → ℂ)) (D : Set (E N × (ℕ → ℝ))), MeasurableSet D →
    S.P {y | S.a (S.T.symm y) = i ∧ (S.x y, fun k => infDist (c k).2 (S.J (c k).1 y : Set _)) ∈ D} =
      X.p {i} * S.P {y | (S.x y, fun k => infDist (c k).2 (S.J (c k).1 y : Set _)) ∈ D}) ∧
  ∃ (z : E N → E N) (D k : ℕ), r + k = N ∧ v200799 (B N) z ∧ ∀ᵐ y ∂S.P, ∃ (c : Fin k → w213904 N D → ℂ) (ψ : E r → E N),
    Function.Surjective (fderiv ℂ (fun u i => w455305 (c i) (z u)) (S.x y)) ∧ AnalyticAt ℂ ψ 0 ∧ ψ 0 = S.x y ∧ Function.Injective (fderiv ℂ ψ 0) ∧
    (∀ᶠ t in 𝓝 0, ∀ i, w455305 (c i) (z (ψ t)) = 0) ∧ ∀ b c', c' ∈ S.J b y ↔ w929671 b (w455305 c' ∘ ψ) 0
def w860751 {X : Box (R + s) s κ} (Z : v528738 X) : Prop := ∀ᵐ y ∂X.τ.prod X.μ, let Λ := Z.Λ.v892529
  ∃ (k g : Submodule ℝ (v460876 Λ.ι)) (G₁ : Submonoid (v460876 Λ.ι)), w851393 Λ.v204373 k ∧ (∀ u ∈ v453658 k, Λ.w354531 u) ∧ (∃ v ∈ k, Λ.v089970 v 0 ≠ 0) ∧
    (∀ a ∈ G₁, Λ.w354531 a ∧ v593690 Λ.v204373 a ∧ a⁻¹ ∈ G₁ ∧ w391106 a k = k ∧ w391106 a g = g) ∧ Matrix.diagonal Λ.v204373 ∉ g ∧
    (∀ v ∈ g, (∀ t : ℝ, NormedSpace.exp (t • v) ∈ G₁) ∧ ∀ v' ∈ g, v * v' - v' * v ∈ g) ∧
    (∀ (c : ℝ → v460876 Λ.ι) v, HasDerivAt c v 0 → c 0 = 1 → (∀ᶠ t in 𝓝 0, c t ∈ G₁) → v ∈ g) ∧
    ∀ᵐ α ∂X.τ, ∃ γ, Λ.w573637 γ ∧
      (∀ᶠ u in 𝓝 y.2, X.q u = X.q y.2 → γ (fun i => Z.z (α, y.2) u (Fin.castAdd s i)) = fun i => Z.z y u (Fin.castAdd s i)) ∧
      ∀ᶠ u in 𝓝[v453658 k] 1, ∃ u' ∈ v453658 k, ∃ a ∈ G₁, Λ.w573637 (Λ.v089970 (u' * a)⁻¹ ∘ γ ∘ Λ.v089970 u)
def w837989 (z : E (R + s)) : E s := fun j => z (Fin.natAdd R j)
structure w502244 {X : Box (R + s) s κ} {r : ℕ} {w681938} (S : w823593 X r w681938) (Z : v528738 X) where
  L : w426908 Z.Λ.v204373
  ok : L.w619450
  e : L.I ≃ X.I
  al : L.Ξ → ℕ → X.I
  cod : (ℕ → L.I) → E (R + s)
  c : (ℕ → X.I) → E (R + s) → E (R + s)
  b : L.w300491 → v460876 Z.Λ.ι
  a : L.Ξ → v460876 Z.Λ.ι
  f : L.Ξ → (Fin r ↪ Fin (R + s))
  w779923 : L.Ξ → E r → E (R + s)
  pr : S.Y → L.w300491
  ρ : Measure ((ℕ → L.I) × ℝ)
  Θ : (ℕ → X.I) × (ℕ → L.I) × ℝ → L.w300491
  mp : L.p.map e = X.p ∧ MeasurePreserving al L.τ X.τ ∧ MeasurePreserving cod L.μ X.μ ∧ MeasurePreserving pr S.P L.P ∧
    IsProbabilityMeasure ρ ∧ MeasurePreserving Θ (X.τ.prod ρ) L.P
  w766448 : Measurable (Function.uncurry c) ∧ Measurable b ∧ Measurable a ∧ ∀ φ, MeasurableSet {ξ | f ξ = φ}
  code : (∀ x, cod x ∈ closure X.V ∧ cod x = X.β (e (x 0)) (cod fun k => x (k + 1))) ∧ (∀ z, al (L.S z) = v189870 (e z.2) (al z.1)) ∧
    (∀ ξ t, w779923 ξ t = Z.Λ.v089970 (a ξ) (Function.extend (f ξ) t 0)) ∧ (∀ y, v593690 Z.Λ.v204373 (b y)) ∧ (∀ z, al (Θ z).1 = z.1 ∧ (Θ z).2 = z.2.1) ∧
    ∀ ξ w005195 x, al ξ = al w005195 → L.s (ξ, x) = L.s (w005195, x) ∧ b (ξ, x) = b (w005195, x)
  fr : ∀ᵐ y ∂L.P, Z.Λ.w354531 (L.s y) ∧ Z.Λ.w354531 (b y) ∧ Z.Λ.w354531 (L.u (y.1, y.2 0)) ∧ Z.Λ.w354531 (a y.1) ∧ v593690 Z.Λ.v204373 (a y.1) ∧
    EqOn (c (al y.1)) (Z.Λ.v089970 (L.s y * b y) ∘ Z.z (al y.1, cod y.2)) (B _) ∧ (∀ g ∈ [L.s y, b y, L.a y], ∀ z z', w837989 z = w837989 z' ↔ w837989 (Z.Λ.v089970 g z) = w837989 (Z.Λ.v089970 g z')) ∧
    (b (L.T y))⁻¹ * L.a y * b y = Z.A (cod y.2) ∧ range (w779923 (L.T y).1) = Z.Λ.v089970 (L.a y) '' range (w779923 y.1)
  inj : ∃ G, (∀ᵐ ξ ∂L.τ, ξ ∈ G) ∧ InjOn (fun ξ => (al ξ, range (w779923 ξ))) G
  w324956 : ∀ᵐ y ∂S.P, pr (S.T y) = L.T (pr y) ∧ cod (pr y).2 = S.x y ∧ (∀ k, al (pr y).1 k = S.a (S.T.symm^[k + 1] y)) ∧
    ∃ ψ : E r → E (R + s), AnalyticAt ℂ ψ 0 ∧ ψ 0 = S.x y ∧ c (al (pr y).1) ∘ ψ =ᶠ[𝓝 0] Z.Λ.v089970 (L.s (pr y)) ∘ w779923 (pr y).1 ∧
      ∀ k c', c' ∈ S.J k y ↔ w929671 k (w455305 c' ∘ ψ) 0
  fn : ∀ v, L.w527648 v → ∃ v' : L.Ξ → Submodule ℝ (v460876 Z.Λ.ι), w780004 v' ∧ ∀ᵐ y ∂L.P, v y = v' y.1
  all : ∀ v, L.w527648 v → ∀ᵐ z ∂(X.τ.prod X.τ).prod ρ, w391106 (b (Θ (z.1.1, z.2)))⁻¹ (v (Θ (z.1.1, z.2))) = w391106 (b (Θ (z.1.2, z.2)))⁻¹ (v (Θ (z.1.2, z.2))) ∧
    Z.Λ.v089970 (b (Θ (z.1.1, z.2)))⁻¹ '' range (w779923 (Θ (z.1.1, z.2)).1) = Z.Λ.v089970 (b (Θ (z.1.2, z.2)))⁻¹ '' range (w779923 (Θ (z.1.2, z.2)).1)
  shift : ∃ F : (ℕ → L.I) × ℝ → (ℕ → L.I) × ℝ, MeasurePreserving (fun z => (v189870 (e (z.2.1 0)) z.1, F z.2)) (X.τ.prod ρ) (X.τ.prod ρ) ∧
    ∀ᵐ z ∂X.τ.prod ρ, L.T (Θ z) = Θ (v189870 (e (z.2.1 0)) z.1, F z.2)
section
variable {r' j : ℕ} {X : Box (R + s) s κ} {w681938 : (E (r' + j) → E (R + s)) → Prop} {S : w823593 X (r' + j) w681938} {Z : v528738 X} (Y : w502244 S Z)
def w502244.v202846 (ξ : Y.L.Ξ) (g : v460876 Z.Λ.ι) : Set (E (r' + j)) := (Z.Λ.v089970 g ∘ Y.w779923 ξ) ⁻¹' (Y.c (Y.al ξ) '' B _)
def w502244.v157470 (ξ : Y.L.Ξ) (g : v460876 Z.Λ.ι) : E (r' + j) → E (R + s) := Function.invFunOn (Y.c (Y.al ξ)) (B _) ∘ Z.Λ.v089970 g ∘ Y.w779923 ξ
def w502244.w207321 (P : v930451 Y.L) : Prop := (∀ i, P.e i = X.d ^ ((r' + j) * X.n (Y.e i))) ∧ (∀ ξ w005195, Y.al ξ = Y.al w005195 → P.m ξ = P.m w005195) ∧ ∀ᵐ ξ ∂Y.L.τ,
  (∀ g ∈ v453658 (P.m ξ), Z.Λ.w354531 g ∧ (∀ z z', w837989 z = w837989 z' → w837989 (Z.Λ.v089970 g z) = w837989 (Z.Λ.v089970 g z')) ∧
    (g ∈ v453658 (P.n ξ) ↔ range (w837989 ∘ Z.Λ.v089970 g ∘ Y.w779923 ξ) = range (w837989 ∘ Y.w779923 ξ))) ∧
  (∀ g ∈ v453658 (P.l ξ), range (Z.Λ.v089970 g ∘ Y.w779923 ξ) = range (Y.w779923 ξ)) ∧ ∀ g, (ξ, g) ∈ P.w568236 → Z.Λ.w354531 g ∧ w812906 X r' j (Y.v202846 ξ g ∩ Y.v157470 ξ g ⁻¹' X.V) (Y.v157470 ξ g) ∧
    (P.t (ξ, g)).map Y.cod = ((X.X.T (Y.v202846 ξ g) (Y.v157470 ξ g)).map (Y.v157470 ξ g)).restrict X.V ∧
    ∀ᵐ x ∂P.t (ξ, g), (∀ k, Y.cod (fun n => x (n + k)) ∈ X.V) ∧ Z.Λ.v089970 (Y.L.s (ξ, x)) 0 = Y.c (Y.al ξ) (Y.cod x)
def w502244.v033979 {H : w456370 Y.L} (W : w962288 H) : Prop := W.b = Y.b ∧ (∀ ξ w005195, W.pa ξ = W.pa w005195 ↔ Y.al ξ = Y.al w005195) ∧
  W.Q = ((X.τ.prod X.τ).prod Y.ρ).map (fun z => (Y.Θ (z.1.1, z.2), Y.Θ (z.1.2, z.2))) ∧ ∀ᵐ z ∂W.Q, ∃ (γ : E (R + s) → E (R + s)) (d : v460876 Z.Λ.ι → v460876 Z.Λ.ι),
    Z.Λ.w573637 γ ∧ Z.z (Y.al z.1.1, Y.cod z.1.2) =ᶠ[𝓝 (Y.cod z.1.2)] γ ∘ Z.z (Y.al z.2.1, Y.cod z.1.2) ∧ AnalyticAt ℝ d 1 ∧
    ∀ᶠ g in 𝓝[v453658 (w391106 (Y.b z.1)⁻¹ (H.m z.1.1))] 1, Z.Λ.w354531 (d g) ∧ v593690 Z.Λ.v204373 (d g) ∧ Z.Λ.w573637 (Z.Λ.v089970 (W.Γ z g * d g)⁻¹ ∘ γ ∘ Z.Λ.v089970 g)
def w502244.v996760 (H K : w456370 Y.L) : Prop := ∀ᵐ ξ ∂Y.L.τ, ∃ k : Submodule ℝ (v460876 Z.Λ.ι), w851393 Z.Λ.v204373 k ∧
  (∀ v, v ∈ k ↔ v ∈ K.l ξ ∧ w837989 (Z.Λ.v089970 v 0) = 0) ∧ k ⊔ H.l ξ = K.l ξ ∧ (∀ v ∈ k, (∀ z, w837989 z = 0 → Z.Λ.v089970 v z = 0) → v ∈ H.l ξ) ∧
  (K.l ξ ≠ H.l ξ → ∃ v ∈ k, Z.Λ.v089970 v 0 ≠ 0)
def w502244.w855058 (P : v930451 Y.L) (H : w456370 Y.L) : Prop := H.l = P.l ∧ H.n = P.n ∧ H.m = P.m ∧ (∀ z, H.e z = P.e z.2) ∧
  ∀ᵐ y ∂Y.L.P, (∀ᵐ g ∂H.lam y.1, (y.1, g) ∈ P.w568236) ∧ ∀ g,
    (H.κ (y.1, g)).restrict (ball (Y.L.s y) (P.r y)) = ((P.t (y.1, g)).map fun x => Y.L.s (y.1, x)).restrict (ball (Y.L.s y) (P.r y))
end
def v783589 (p : ∀ {R s κ r' j : ℕ} {X : Box (R + s) s κ} {w681938 : (E (r' + j) → E (R + s)) → Prop} {S : w823593 X (r' + j) w681938} {Z : v528738 X}, w502244 S Z → Prop) : Prop :=
  ∀ (R s κ r' j : ℕ) (X : Box (R + s) s κ) (w681938 : (E (r' + j) → E (R + s)) → Prop) (S : w823593 X (r' + j) w681938) (Z : v528738 X) (Y : w502244 S Z),
    (∀ ψ, w681938 ψ → w812906 X r' j (B _) ψ) → p Y
def w870567 : Prop := ∀ (R s κ r : ℕ) (X : Box (R + s) s κ) (w681938 : (E r → E (R + s)) → Prop) (S : w823593 X r w681938) (Z : v528738 X), Nonempty (w502244 S Z)
def w384224 : Prop := v783589 fun Y => ∃ P, Y.w207321 P
def w953077 : Prop := v783589 fun Y => ∀ P H, Y.w207321 P → Y.w855058 P H → ∃ W : w962288 H, Y.v033979 W
def w811979 : Prop := v783589 fun Y => ∀ P H K, Y.w207321 P → Y.w855058 P H → K.Over H → Y.v996760 H K
def w021657 : Prop := v783589 fun {_ _ _ _ _ _ _ S _} Y => ∀ P (H K : w456370 Y.L) (W : w962288 H), Y.w207321 P → Y.w855058 P H → K.Over H → K.v192946 → Y.v033979 W →
  (∀ᵐ ξ ∂Y.L.τ, K.l ξ = H.l ξ) → v810589 S
def w894110 : Prop := v783589 fun {_ _ _ _ _ _ _ _ Z} Y => ∀ P H K (W : w962288 H), Y.w207321 P → Y.w855058 P H → K.Over H → K.v192946 → Y.v033979 W → Y.v996760 H K →
  ¬ (∀ᵐ ξ ∂Y.L.τ, K.l ξ = H.l ξ) → w860751 Z
def w565871 : Prop := ∀ (R s κ r' j : ℕ) (X : Box (R + s) s κ) (w681938 : (E (r' + j) → E (R + s)) → Prop) (S : w823593 X (r' + j) w681938) (Z : v528738 X),
  (∀ ψ, w681938 ψ → w812906 X r' j (B _) ψ) → v810589 S ∨ w860751 Z
theorem w291503 (h1 : w870567) (h2 : w384224) (h3 : w486235) (h4 : w424917) (h5 : w953077) (w911673 : w811979) (h7 : w021657) (w376869 : w894110) : w565871 := by
  intro R s κ r' j X w681938 S Z h
  obtain ⟨Y⟩ := h1 R s κ _ X w681938 S Z
  obtain ⟨P, hP⟩ := h2 R s κ r' j X w681938 S Z Y h
  obtain ⟨H, hH⟩ := h3 _ _ Y.L P Y.ok
  obtain ⟨K, hK, hM⟩ := h4 _ _ Y.L H Y.ok
  obtain ⟨W, hW⟩ := h5 R s κ r' j X w681938 S Z Y h P H hP hH
  by_cases hc : ∀ᵐ ξ ∂Y.L.τ, K.l ξ = H.l ξ
  · exact .inl (h7 R s κ r' j X w681938 S Z Y h P H K W hP hH hK hM hW hc)
  · exact .inr (w376869 R s κ r' j X w681938 S Z Y h P H K W hP hH hK hM hW (w911673 R s κ r' j X w681938 S Z Y h P H K hP hH hK) hc)

end w957154
