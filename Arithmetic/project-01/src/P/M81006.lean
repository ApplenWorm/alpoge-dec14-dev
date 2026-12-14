import P.M27729

set_option autoImplicit false
noncomputable section
namespace w957154.G
open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped Matrix.Norms.Elementwise
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def ex (X : v460876 ι) : v460876 ι := ∑ i ∈ Finset.range (Fintype.card ι + 1), ((i.factorial : ℝ)⁻¹) • X ^ i
def w553964 (g : v460876 ι) : v460876 ι := ∑ i ∈ Finset.range (Fintype.card ι), ((-1) ^ i / (i + 1) : ℝ) • (g - 1) ^ (i + 1)
def w851393 (w : ι → ℝ) (l : Submodule ℝ (v460876 ι)) : Prop :=
  ∀ X ∈ l, w856118 w X ∧ (∀ t, w269636 w t * X * w269636 w (-t) ∈ l) ∧ ∀ X' ∈ l, X * X' - X' * X ∈ l
def v453658 (l : Submodule ℝ (v460876 ι)) : Set (v460876 ι) := ex '' l
def w391106 (A : v460876 ι) (l : Submodule ℝ (v460876 ι)) : Submodule ℝ (v460876 ι) := l.map (LinearMap.mulLeftRight ℝ (A, A⁻¹))
def v694194 (A g : v460876 ι) : v460876 ι := A * g * A⁻¹
def v913498 : EuclideanSpace ℝ (ι × ι) →ₗ[ℝ] v460876 ι where
  toFun u := Matrix.of fun i j => u (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def w258029 (l : Submodule ℝ (v460876 ι)) : Measure (v460876 ι) :=
  (volume.withDensity fun u => ENNReal.ofReal (Real.exp (-Real.pi * ‖u - (l.comap v913498).starProjection u‖ ^ 2))).map
    fun u => v913498 ((l.comap v913498).starProjection u)
def w691979 (l : Submodule ℝ (v460876 ι)) (φ : v460876 ι → ENNReal) (g : v460876 ι) : ENNReal := ∫⁻ X, φ (g * ex X) ∂w258029 l
def w138154 (k h : Submodule ℝ (v460876 ι)) : Submodule ℝ (v460876 ι) := k ⊓ ((h.comap v913498)ᗮ).map v913498
def lo (w : ι → ℝ) : Submodule ℝ (v460876 ι) := Submodule.span ℝ {X | w856118 w X}
def w314679 (l : Submodule ℝ (v460876 ι)) (X : v460876 ι) : v460876 ι := v913498 ((l.comap v913498).starProjection (WithLp.toLp 2 fun a => X a.1 a.2))
def v918804 (w : ι → ℝ) (l : Submodule ℝ (v460876 ι)) (g : v460876 ι) : v460876 ι := Classical.epsilon fun t => t ∈ w138154 (lo w) l ∧ ∃ X ∈ l, g = ex t * ex X
def w970258 (f : v460876 ι → ℝ) : Prop := ∃ p : MvPolynomial (ι × ι) ℝ, ∀ g, f g = MvPolynomial.eval (fun i => g i.1 i.2) p
def w711026 (l : ℕ → Submodule ℝ (v460876 ι)) (l' : Submodule ℝ (v460876 ι)) : Prop := ∀ X, Tendsto (fun n => w314679 (l n) X) atTop (𝓝 (w314679 l' X))
def w189078 (φ : v460876 ι → ℝ) : Prop := Continuous φ ∧ HasCompactSupport φ
def w152664 (μ : ℕ → Measure (v460876 ι)) (μ' : Measure (v460876 ι)) : Prop := ∀ φ, w189078 φ → Tendsto (fun n => ∫ g, φ g ∂μ n) atTop (𝓝 (∫ g, φ g ∂μ'))
def w961495 (w : ι → ℝ) (a : ℝ) (X : v460876 ι) : Prop := ∀ i j, X i j ≠ 0 → a ≤ w i - w j
def w420888 (w : ι → ℝ) (l : Submodule ℝ (v460876 ι)) : Prop := ∀ X ∈ l, ∀ t, w269636 w t * X * w269636 w (-t) ∈ l
def w007618 (l : Submodule ℝ (v460876 ι)) (m : Measure (v460876 ι)) : Prop := m (v453658 l)ᶜ = 0 ∧ ∀ φ : v460876 ι → ℝ, AnalyticAt ℝ φ 1 →
  (∃ O ∈ 𝓝 (1 : v460876 ι), ∀ᵐ g ∂m, g ∈ O → φ g = 0) → ∀ᶠ g in 𝓝[v453658 l] 1, φ g = 0

def w560604 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ), (∀ X, X ∈ lo w ↔ w856118 w X) ∧ w851393 w (lo w) ∧
  (∀ X, w856118 w X → X ^ Fintype.card ι * X = 0 ∧ w856118 w (ex X - 1) ∧ w553964 (ex X) = X ∧ (ex X)⁻¹ = ex (-X) ∧ (∀ s t : ℝ, ex ((s + t) • X) = ex (s • X) * ex (t • X)) ∧
    ∀ t : ℝ, HasDerivAt (fun s : ℝ => ex (s • X)) (ex (t • X) * X) t) ∧
  (∀ g, w856118 w (g - 1) → IsUnit g ∧ w856118 w (w553964 g) ∧ ex (w553964 g) = g ∧ ∀ g', w856118 w (g' - 1) → w856118 w (g * g' - 1)) ∧
  (∀ A X : v460876 ι, IsUnit A → v694194 A (ex X) = ex (v694194 A X) ∧ v694194 A (w553964 X) = w553964 (v694194 A X)) ∧ (∀ i j : ι, w970258 (ex · i j) ∧ w970258 (w553964 · i j)) ∧
  (∀ A l, v593690 w A → v593690 w A⁻¹ ∧ (∀ t, A * w269636 w t = w269636 w t * A) ∧ (w851393 w l → w851393 w (w391106 A l)))
def w417707 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ), ∃ c > (0 : ℝ), (∀ X, w856118 w X ↔ w961495 w c X) ∧
  (∀ a X X' Z Z', w856118 w X → w856118 w X' → w856118 w Z → w856118 w Z' → w961495 w a (X - X') → w961495 w a (Z - Z') →
    w961495 w (a + c) (w553964 (ex X * ex Z) - X - Z - (w553964 (ex X' * ex Z') - X' - Z'))) ∧
  ∀ l, w420888 w l → (∀ X ∈ l, ∀ a, (Matrix.of fun i j => if w i - w j = a then X i j else 0) ∈ l) ∧ (∀ a X, w961495 w a X → w961495 w a (w314679 l X)) ∧
    (∀ X t, w314679 l (w269636 w t * X * w269636 w (-t)) = w269636 w t * w314679 l X * w269636 w (-t)) ∧ ∀ k, w420888 w k → w420888 w (w138154 k l)
def w485109 : Prop := ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  (μ : Measure F) [μ.IsAddHaarMeasure] (k : ℕ) (V : ℕ → Submodule ℝ F) (N : F → F), V 0 = ⊤ → V k = ⊥ → Antitone V →
    (∀ i x y, x - y ∈ V i → N x - N y ∈ V (i + 1)) → (∀ x y, x + N x = y ↔ x = (fun z => y - N z)^[k] 0) ∧
      (Measurable N → MeasurePreserving (fun x => x + N x) μ μ)
def w851048 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], (∀ l : Submodule ℝ (v460876 ι), w258029 l = (volume : Measure (l.comap v913498)).map fun u => v913498 u.1) ∧
  (∀ h k : Submodule ℝ (v460876 ι), h ≤ k → ((w258029 (w138154 k h)).prod (w258029 h)).map (fun z => z.1 + z.2) = w258029 k ∧ ∀ X, w314679 (w138154 k h) X = w314679 k X - w314679 h X) ∧
  ∀ (Y : Type) [MeasurableSpace Y] (l : Y → Submodule ℝ (v460876 ι)), (w780004 l ↔ ∀ X, Measurable fun y => w314679 (l y) X) ∧
    (w780004 l → (∃ K : Kernel Y (v460876 ι), IsSFiniteKernel K ∧ ∀ y, K y = w258029 (l y)) ∧ Measurable fun y => Module.finrank ℝ (l y))
def w074266 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (S : Set (v460876 ι → ℝ)) (V : Submonoid (v460876 ι)), (∀ f ∈ S, w970258 f) →
  (∀ g, g ∈ V ↔ w856118 w (g - 1) ∧ ∀ f ∈ S, f g = 0) → (∀ g ∈ V, ∀ t, w269636 w t * g * w269636 w (-t) ∈ V) → ∃ l, w851393 w l ∧ v453658 l = V
def w993993 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (l : Submodule ℝ (v460876 ι)), w851393 w l →
  IsClosed (v453658 l) ∧ ∀ g ∈ v453658 l, w391106 g l = l ∧ ∀ g' ∈ v453658 l, g * g' ∈ v453658 l
def w311168 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (l : Submodule ℝ (v460876 ι)), w851393 w l → (w258029 l).map Neg.neg = w258029 l ∧
  ∀ g ∈ v453658 l, ((w258029 l).map ex).map (g * ·) = (w258029 l).map ex ∧ ((w258029 l).map ex).map (· * g) = (w258029 l).map ex
def w574292 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (h k : Submodule ℝ (v460876 ι)), w851393 w h → w851393 w k → h ≤ k →
  ((w258029 (w138154 k h)).prod (w258029 h)).map (fun z => ex z.1 * ex z.2) = (w258029 k).map ex ∧ ∀ c, w420888 w c → c ⊓ h = ⊥ → c ⊔ h = k →
    ∃ θ : v460876 ι → v460876 ι, (∀ i j, w970258 (θ · i j)) ∧ (∀ g ∈ v453658 k, θ g ∈ c ∧ ex (-θ g) * g ∈ v453658 h) ∧ ∀ v ∈ c, ∀ g ∈ v453658 h, θ (ex v * g) = v
def w589770 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ), ∃ θ : (v460876 ι →L[ℝ] v460876 ι) → v460876 ι → v460876 ι,
  Continuous (Function.uncurry θ) ∧ (∀ i j, ∃ D, ∀ P, ∃ p : MvPolynomial (ι × ι) ℝ, p.totalDegree ≤ D ∧ ∀ g, θ P g i j = MvPolynomial.eval (fun a => g a.1 a.2) p) ∧
  ∀ l (P : v460876 ι →L[ℝ] v460876 ι), w851393 w l → (∀ X, P X = w314679 l X) →
    ∀ g, w856118 w (g - 1) → v918804 w l g = θ P g ∧ v918804 w l g ∈ w138154 (lo w) l ∧ ex (-v918804 w l g) * g ∈ v453658 l ∧ (∀ k ∈ v453658 l, v918804 w l (g * k) = v918804 w l g) ∧
      (∀ t, v918804 w l (w269636 w t * g * w269636 w (-t)) = w269636 w t * v918804 w l g * w269636 w (-t)) ∧ (w553964 g ∈ w138154 (lo w) l → v918804 w l g = w553964 g) ∧
      ∀ m, w851393 w m → l ≤ m → g ∈ v453658 m → v918804 w l g ∈ m
def w412175 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ j : v460876 ι → Submodule ℝ (v460876 ι) → NNReal,
  (∀ B l, IsUnit B → 0 < j B l ∧ (w258029 l).map (v694194 B) = j B l • w258029 (w391106 B l)) ∧
  ∀ (Y : Type) [MeasurableSpace Y] (B : Y → v460876 ι) l, Measurable B → (∀ y, IsUnit (B y)) → w780004 l → w780004 (fun y => w391106 (B y) (l y)) ∧ Measurable fun y => j (B y) (l y)
def w933413 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ),
  (∀ R : ℝ, ∃ C : NNReal, ∀ l, w851393 w l → ∀ g, w856118 w (g - 1) → w691979 l ((ball 0 R).indicator 1) g ≤ C) ∧
  (∀ l l' φ, (∀ n, w851393 w (l n)) → w851393 w l' → w711026 l l' → w189078 φ → ContinuousOn (fun g => ∫ X, φ (g * ex X) ∂w258029 l') (v453658 (lo w)) ∧
    TendstoLocallyUniformlyOn (fun n g => ∫ X, φ (g * ex X) ∂w258029 (l n)) (fun g => ∫ X, φ (g * ex X) ∂w258029 l') atTop (v453658 (lo w))) ∧
  ∀ l, w851393 w l → (∃ ρ : v460876 ι → NNReal, Continuous ρ ∧ (∀ g, 0 < ρ g) ∧ ∀ g, w856118 w (g - 1) → w691979 l (ρ ·) g = 1) ∧
    ∀ (μ : Measure (v460876 ι)) [SFinite μ] F φ, (∀ X ∈ l, μ.map (· * ex X) = μ) → Measurable F → Measurable φ →
      ∫⁻ g, F g * w691979 l φ g ∂μ = ∫⁻ g, w691979 l F g * φ g ∂μ
def w791761 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ), ∃ (O : Set (v460876 ι)) (l d : v460876 ι → v460876 ι), IsOpen O ∧
  AnalyticOnNhd ℝ l O ∧ AnalyticOnNhd ℝ d O ∧ (∀ g : v460876 ι, g.PosDef → g ∈ O) ∧
  (∀ g ∈ O, ∃ u, w856118 w (l g - 1) ∧ v593690 w (d g) ∧ w856118 (-w) (u - 1) ∧ g = l g * d g * u) ∧
  ∀ a b u, w856118 w (a - 1) → v593690 w b → w856118 (-w) (u - 1) → a * b * u ∈ O ∧ l (a * b * u) = a ∧ d (a * b * u) = b
def w170741 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ φ : ℕ → v460876 ι → ℝ, (∀ i, w189078 (φ i) ∧ 0 ≤ φ i) ∧
  (∀ ψ, w189078 ψ → 0 ≤ ψ → ∃ j, ∀ ε > (0 : ℝ), ∃ i, ∀ g, |ψ g - φ i g| ≤ ε * φ j g) ∧
  (∀ (μ : ℕ → Measure (v460876 ι)) μ', (∀ n, IsLocallyFiniteMeasure (μ n)) → IsLocallyFiniteMeasure μ' →
    (∀ i, Tendsto (fun n => ∫ g, φ i g ∂μ n) atTop (𝓝 (∫ g, φ i g ∂μ'))) → w152664 μ μ') ∧
  ∀ μ μ' : Measure (v460876 ι), IsLocallyFiniteMeasure μ' → (∀ i, ∫⁻ g, ENNReal.ofReal (φ i g) ∂μ ≤ ∫⁻ g, ENNReal.ofReal (φ i g) ∂μ') → μ ≤ μ'
def w499508 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ φ : ℕ → v460876 ι → ℝ, (∀ i, ContDiff ℝ 1 (φ i) ∧ HasCompactSupport (φ i)) ∧
  ∀ μ : Measure (v460876 ι), IsLocallyFiniteMeasure μ → (∀ ξ : v460876 ι → v460876 ι, Continuous ξ → (∀ i, ∫ g, fderiv ℝ (φ i) g (ξ g) ∂μ = 0) →
      ∀ ψ : v460876 ι → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → ∫ g, fderiv ℝ ψ g (ξ g) ∂μ = 0) ∧
    ∀ (w : ι → ℝ) X, w856118 w X → ((∀ t : ℝ, μ.map (· * ex (t • X)) = μ) ↔ ∀ i, ∫ g, fderiv ℝ (φ i) g (g * X) ∂μ = 0)

def w169058 {𝕜 κ : Type} [RCLike 𝕜] [Fintype κ] (f : (κ → 𝕜) → 𝕜) (D : ℕ) (p : MvPolynomial κ 𝕜) : Prop :=
  p.totalDegree ≤ D ∧ (fun x => f x - MvPolynomial.eval x p) =O[𝓝 0] fun x => ‖x‖ ^ (D + 1)
def w785269 : Prop := ∀ (𝕜 κ : Type) [RCLike 𝕜] [Fintype κ] (f : (κ → 𝕜) → 𝕜), (∀ D p q, w169058 f D p → w169058 f D q → p = q) ∧
  (AnalyticAt 𝕜 f 0 → (∀ D, ∃ p, w169058 f D p) ∧ ((∀ D, w169058 f D 0) → f =ᶠ[𝓝 0] 0)) ∧
  ∀ D D' p q m, w169058 f D p → w169058 f D' q → m.degree ≤ D → m.degree ≤ D' → p.coeff m = q.coeff m
def w287714 : Prop := ∀ (𝕜 κ : Type) [RCLike 𝕜] [Fintype κ] (u : κ → ℝ) (f : (κ → 𝕜) → 𝕜) (χ : ℝ), (∀ i, 0 < u i) → AnalyticAt 𝕜 f 0 →
  List.TFAE [∀ x : κ → 𝕜, Tendsto (fun t : ℝ => Real.exp (χ * t) • f fun i => Real.exp (-(u i * t)) • x i) atTop (𝓝 0),
    TendstoLocallyUniformly (fun (t : ℝ) (x : κ → 𝕜) => Real.exp (χ * t) • f fun i => Real.exp (-(u i * t)) • x i) 0 atTop,
    ∀ D p, w169058 f D p → ∀ m ∈ p.support, χ < m.sum fun i k => k * u i]
def v692238 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (l : Submodule ℝ (v460876 ι)) (m : Measure (v460876 ι)), w851393 w l → w007618 l m →
  (∀ O ∈ 𝓝 (1 : v460876 ι), m O ≠ 0) ∧ (∀ f, w970258 f → (∀ᶠ g in 𝓝[v453658 l] 1, f g = 0) → ∀ g ∈ v453658 l, f g = 0) ∧
  (∀ O ∈ 𝓝 (1 : v460876 ι), ∀ᶠ g in 𝓝[v453658 l] 1, ∀ φ : v460876 ι → ℝ, AnalyticOnNhd ℝ φ O → (∀ᵐ g ∂m, g ∈ O → φ g = 0) → φ g = 0) ∧
  ∀ A, v593690 w A → w007618 (w391106 A l) (m.map (v694194 A))

end w957154.G
