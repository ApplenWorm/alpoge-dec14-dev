import P.M58199

set_option autoImplicit false
noncomputable section
namespace w957154.A
open MvPolynomial MeasureTheory Filter Topology Classical
open scoped BoundedContinuousFunction ENNReal

def v658437 {ι : Type} {ρ : ℕ} (β : Fin ρ → v921748 ι) (S : Set (ι → ℂ)) : Prop := ∀ a : Fin ρ → ℂ, (∀ x ∈ S, eval x (∑ i, a i • β i) = 0) → a = 0
def w261321 : Prop := ∀ (ι : Type) [Fintype ι] (p : Ideal (v921748 ι)), (p.IsPrime → (gen p).NeBot ∧ (∀ g, (∀ x ∈ w142202 p, eval x g = 0) → g ∈ p) ∧ ∀ S,
    (S ∈ gen p ↔ ∃ g ∉ p, ∀ x ∈ w142202 p, eval x g ≠ 0 → x ∈ S) ∧ ((∃ᶠ x in gen p, x ∈ S) ↔ ∀ g ∉ p, ∃ x ∈ S, x ∈ w142202 p ∧ eval x g ≠ 0)) ∧
  (∀ ρ (β : Fin ρ → v921748 ι) S, v658437 β S → ∃ x : Fin ρ → ι → ℂ, (∀ i, x i ∈ S) ∧ (Matrix.of fun i => ev β (x i)).det ≠ 0) ∧
  (∀ (κ : Type) (s : κ → v921748 ι) (τ : v298013) x, ev (w731930 τ s) (τ ∘ x) = τ ∘ ev s x) ∧ (IsClosed (w142202 p) ∧ ∀ τ, w142202 (w317241 τ p) = (τ ∘ ·) '' w142202 p) ∧
    ∀ (ψ : w043594 ι), (∀ τ z, ψ.at τ z ∈ Set.Icc (0 : ℝ) ψ.t) ∧ (∀ τ, Measurable (ψ.at τ)) ∧
    (∀ x, Measurable fun τ : v298013 => ψ.at τ (τ ∘ x)) ∧ ∀ τ z, ev (w731930 τ (Sum.elim ψ.a ψ.b)) z ≠ 0 → ContinuousAt (ψ.at τ) z
def w648548 : Prop := ∀ (ι : Type) (p : Ideal (v921748 ι)), p.IsPrime → ∀ B L M : w508236 p, (B ≤ L → Sub B L) ∧ (Sub B L → Sub L M → Sub B M) ∧ (Sub B L → Sub (B * M) (L * M)) ∧
  (Sub B L → ∀ n, Sub (B ^ n) (L ^ n)) ∧ (M ≠ ⊥ → M.FG → Sub B (B * M)) ∧ (∀ n, B.FG → B ^ (n + 1) ≤ L * B ^ n → Sub B L) ∧
  (Sub B L → ∃ N : w508236 p, N ≠ ⊥ ∧ N.FG ∧ ∀ (j : ℕ) (E : w508236 p), E.FG → L.FG → Module.finrank ℂ ↥(B ^ j * E) ≤ Module.finrank ℂ ↥(L ^ j * E * N)) ∧
  ∀ (κ κ' : Type) [Finite κ] [Finite κ'] (s : κ → v921748 ι) (s' : κ' → v921748 ι), (v657442 p s).FG ∧ (v657442 p s = ⊥ ↔ ∀ k, s k ∈ p) ∧ v657442 p (fun k : κ × κ' => s k.1 * s' k.2) = v657442 p s * v657442 p s' ∧
    ∀ (I : Type) [Fintype I] (μ : I → Type) (t : ∀ i, μ i → v921748 ι), v657442 p (fun k : ∀ i, μ i => ∏ i, t i (k i)) = ∏ i, v657442 p (t i)
def w892165 : Prop := ∀ (ι κ κ' Ω : Type) [Finite κ] [Finite κ'] [Field Ω] [Algebra ℂ Ω] (y : ι → Ω) (s : κ → v921748 ι) (b : κ' → v921748 ι), (∃ k, aeval y (s k) ≠ 0) →
  let K := IntermediateField.adjoin ℂ (w955610.v343061 fun k => aeval y (s k)); let P := ∃ m, Sub (v657442 (w955610.w001567 ℂ y) b) (v657442 (w955610.w001567 ℂ y) s ^ (m + 1))
  (P → ∀ x ∈ w955610.v343061 fun k => aeval y (b k), IsAlgebraic K x) ∧ ((∀ k, IsAlgebraic K (aeval y (b k))) → P)
def w995760 : Prop := w648548 → w892165 → w710439
def v593690 {ι : Type} {r : ℕ} (p : Ideal (v921748 ι)) (q : Fin (r + 1) → v921748 ι) (δ : ℕ) : Prop := ∀ (Ω : Type) [Field Ω] [Algebra ℂ Ω] (y : ι → Ω), w955610.w001567 ℂ y = p →
  AlgebraicIndependent ℂ (fun i : Fin r => aeval y (q i.succ) / aeval y (q 0)) ∧ aeval y (q 0) ≠ 0 ∧
    (IntermediateField.adjoin ℂ (w955610.v343061 fun k => aeval y (q k))).relfinrank (IntermediateField.adjoin ℂ (Set.range y)) = δ
def w410692 : Prop := w572055 fun ι _ p r => ∀ q : Fin (r + 1) → v921748 ι, w524132 p q → ∃ δ, w748890 (v657442 p q) r δ ∧ v593690 p q δ
def w920719 : Prop := w648548 → w768082 → w410692 → w329354
def w182603 : Prop := w572055 fun ι _ p r => ∀ (q : Fin (r + 1) → v921748 ι) δ, 0 < δ → v593690 p q δ → ∀ g ∉ p, ∃ (w : v921748 (Fin r)) (χ : Polynomial (v921748 (Fin r))) (a : ι → Polynomial (v921748 (Fin r))),
  w ≠ 0 ∧ ∀ t, eval t w ≠ 0 → (χ.map (eval t)).natDegree = δ ∧ (χ.map (eval t)).Separable ∧ (∀ z ∈ v795964 p q t, eval z g ≠ 0) ∧
    Set.BijOn (fun θ i => (a i).eval₂ (eval t) θ / eval t w) {θ | χ.eval₂ (eval t) θ = 0} (v795964 p q t)
def w787172 : Prop := ∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  (F : X → Set Y) (U : Set X) (δ : ℕ) (ν : Measure X) [IsProbabilityMeasure ν], IsOpen U → ν Uᶜ = 0 → 0 < δ → (∀ t ∈ U, ∃ σ : Fin δ → X → Y, (∀ j, ContinuousAt (σ j) t) ∧
    ∀ᶠ t' in 𝓝 t, Function.Injective (σ · t') ∧ Set.range (σ · t') = F t') → ∃ m : Measure Y, IsProbabilityMeasure m ∧
      (∀ S, MeasurableSet S → δ * m S = ∫⁻ t, (S ∩ F t).encard ∂ν) ∧ ∀ φ : Y → ℝ, Measurable φ → (∃ c, ∀ y, |φ y| ≤ c) → δ * ∫ y, φ y ∂m = ∫ t, ∑ᶠ y ∈ F t, φ y ∂ν
def w435170 : Prop := ∀ r (w : v921748 (Fin r)), w ≠ 0 → volume {t : Fin r → ℂ | eval t w = 0} = 0
def w909412 : Prop := w435170 → w410692 → w182603 → w787172 → w410146
def w396564 : Prop := ∀ (A : w574571) ρ (M : Matrix (Fin ρ) (Fin ρ) ℂ), M.det ≠ 0 → let w309973 := fun τ : v298013 => ∑ i, Real.log ‖τ ∘ fun j => M i j‖ - Real.log ‖τ M.det‖
  Integrable w309973 A.P ∧ (∀ τ, - Real.log ρ.factorial ≤ w309973 τ) ∧ ∫ τ, w309973 τ ∂A.P ≤ ∑ i, A.h fun j => M i j
def w228005 : Prop := w572055 fun ι _ p r => ∀ (A : w574571) (κ : Type) [Fintype κ] (s : κ → v921748 ι), w524132 p s → ∃ (c : ℕ) (g : v921748 ι) (ρ : ℕ → ℕ) (β : ∀ e, Fin (ρ e) → v921748 ι), g ∉ p ∧
  (∀ e, 0 < ρ e ∧ ρ e ≤ c * (e + 1) ^ r ∧ v658437 (β e) (w142202 p) ∧ ∀ y ∈ w142202 p, eval y g ≠ 0 → ev s y ≠ 0 ∧ (ev (β e) y ≠ 0 → A.h (ev (β e) y) ≤ (e + c) * A.h (ev s y) + c)) ∧
  ∀ (B : w508236 p) (u : ℕ), Sub B (v657442 p s ^ u) → ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ e : ℕ in atTop, ∀ j : ℕ, (u * j : ℝ) ≤ ε * e →
    (Module.finrank ℂ ↥(B ^ j * v657442 p (β e)) : ℝ) ≤ (1 + 2 ^ r * ε) * ρ e
def w293545 {ρ n n' : ℕ} (e : Fin ρ × Fin 2 ≃ Fin n ⊕ Fin n') (a : Fin n → Fin 2 → ℂ) (β : Fin n → Fin ρ → ℂ) (β' : Fin n' → Fin ρ → ℂ) (c : Fin n' → Fin 2) : ℂ :=
  (Matrix.of fun i k : Fin ρ × Fin 2 => (e i).elim (fun i => β i k.1 * a i k.2) fun j => if k.2 = c j then β' j k.1 else 0).det
def w062141 : Prop := ∀ (A : w574571) ρ n n' (e : Fin ρ × Fin 2 ≃ Fin n ⊕ Fin n') a β β' (b : Fin n' → Fin 2 → ℂ) (Δ : ℂ), Δ ≠ 0 → (∀ j, b j ≠ 0) →
  (∀ c, w293545 e a β β' c = Δ * ∏ j, b j (c j)) → ∑ j, A.h (b j) ≤ ∑ i, (A.h (a i) + A.h (β i)) + ∑ j, A.h (β' j) + Real.log (2 * ρ).factorial
def w114550 : Prop := ∀ (X : Type) ρ (β : X → Fin ρ → ℂ) (l : X → Fin 2 → ℂ) (S S' : Set X), (∀ x, l x 0 ≠ 0) → let V := Submodule.span ℂ (Set.range fun (k : Fin ρ × Fin 2) x => β x k.1 * l x k.2)
  (∀ f ∈ V, (∀ x ∈ S, f x = 0) → f = 0) → (∀ a : Fin ρ → ℂ, (∀ y ∈ S', ∑ k, a k * β y k = 0) → a = 0) →
  ∃ (n n' : ℕ) (e : Fin ρ × Fin 2 ≃ Fin n ⊕ Fin n') (x : Fin n → X) (y : Fin n' → X) (Δ : ℂ), n = Module.finrank ℂ V ∧ (∀ i, x i ∈ S) ∧ (∀ j, y j ∈ S') ∧ Δ ≠ 0 ∧
    ∀ c, w293545 e (fun i => ![l (x i) 1, - l (x i) 0]) (β ∘ x) (β ∘ y) c = Δ * ∏ j, l (y j) (c j)
def w235496 : Prop := w261321 → w648548 → w370465 → w228005 → w062141 → w114550 → w222084
def w346396 : Prop := ∀ (κ : Type) [Fintype κ] ρ (a : Fin ρ → κ → ℂ), (∀ i, a i ≠ 0) → ∃ ζ : κ → ℂ, (∀ k, ‖ζ k‖ = 1) ∧ (∀ i, ∑ k, ζ k * a i k ≠ 0) ∧
  ∑ i, Real.log ‖a i‖ ≤ ∑ i, Real.log ‖∑ k, ζ k * a i k‖ + ρ * Fintype.card κ
def w147228 : Prop := w011811 → w346396 → w025473
def w590174 : Prop := w261321 → w648548 → w370465 → w396564 → w228005 → w025473 → w739728
def w476712 : Prop := w261321 → w370465 → w739728 → w720146
def w522012 : Prop := ∀ r (ν : Measure (Fin r → ℂ)) c, w583508 ν c → ∃ (T : ℕ → Finset (Fin r → ℂ)) (w : ℕ → (Fin r → ℂ) → NNReal),
  (∀ n, ∀ t ∈ T n, (∀ τ : v298013, τ ∘ t ∈ T n ∧ w n (τ ∘ t) = w n t) ∧ ∀ i, ∃ a : ℤ, t i ^ (n + 1) = 2 ^ a) ∧
  (∀ δ > 0, ∀ᶠ n in atTop, ∑ t ∈ T n, w n t * ∑ i, |Real.log ‖t i‖| ≤ c + δ) ∧ ∀ φ : (Fin r → ℂ) → ℝ, (∃ b, ∀ t, |φ t| ≤ b) → (∀ᵐ t ∂ν, ContinuousAt φ t) →
    Tendsto (fun n => ∑ t ∈ T n, w n t * φ t) atTop (𝓝 (∫ t, φ t ∂ν))
def w999098 : Prop := w572055 fun ι _ p r => ∀ (q : Fin (r + 1) → v921748 ι) δ ν c (m : w630910 ι), w524132 p q → w748890 (v657442 p q) r δ → w583508 ν c → (∀ τ, w995071 (w317241 τ p) (w731930 τ q) ν δ (m τ)) →
  ∀ g ∉ p, (∀ τ, m τ (w142202 (w317241 τ p))ᶜ = 0 ∧ m τ {z | eval z (map (τ : ℂ →+* ℂ) g) = 0} = 0) ∧ ∃ (Y : ℕ → Finset (ι → ℂ)) (w : ℕ → (ι → ℂ) → NNReal),
    (∀ n, ∀ y ∈ Y n, y ∈ w142202 p ∧ eval y g ≠ 0) ∧ Tendsto (fun n => ∑ y ∈ Y n, (w n y : ℝ)) atTop (𝓝 1) ∧
    (∀ A : w574571, ∀ δ > 0, ∀ᶠ n in atTop, ∑ y ∈ Y n, w n y * A.h (ev q y) ≤ c + δ) ∧
    ∀ (ψ : w043594 ι) (τ : v298013), Tendsto (fun n => ∑ y ∈ Y n, w n y * ψ.at τ (τ ∘ y)) atTop (𝓝 (∫ z, ψ.at τ z ∂m τ))
def w165274 : Prop := w435170 → w261321 → w370465 → w896220 → w410146 → w787172 → w522012 → w999098
def w566219 : Prop := w261321 → w999098 → w670595
end w957154.A
