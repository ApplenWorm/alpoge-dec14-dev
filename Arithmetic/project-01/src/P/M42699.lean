import P.M02337

noncomputable section

open MvPolynomial Filter Topology Matrix
open scoped InnerProductSpace

namespace w341306.w776185

def v821038 {r : ℕ} : Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r) where
  toFun T := WithLp.toLp 2 fun q => T q.1 q.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def w211864 : Prop := ∀ r : ℕ, Function.Bijective (v821038 (r := r)) ∧ ∀ Y Z : Matrix (Fin r) (Fin r) ℂ,
  ⟪v821038 Y, v821038 Z⟫_ℂ = trace (Yᴴ * Z) ∧ ‖v821038 (Y * Z)‖ ≤ ‖v821038 Y‖ * ‖v821038 Z‖ ∧ ‖v821038 Yᴴ‖ = ‖v821038 Y‖ ∧
    ‖v821038 (Y * Z)‖ ^ 2 = ∑ j, w142498 (Y *ᵥ fun i => Z i j) ∧ (∀ β, w142498 (Y *ᵥ β) ≤ ‖v821038 Y‖ ^ 2 * w142498 β) ∧
      ∀ a : ℝ, (∀ i j, ‖Y i j‖ ≤ a) → ‖v821038 Y‖ ≤ r * a

def w804453 : Prop := ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (p : ℕ) (x : Fin p → V),
  (0 < w923969 x ↔ LinearIndependent ℂ x) ∧ 0 ≤ w923969 x ∧ w923969 x ≤ ∏ a, ‖x a‖ ^ 2 ∧
  (∀ g : Matrix (Fin p) (Fin p) ℂ, w923969 (fun a => ∑ b, g a b • x b) = ‖g.det‖ ^ 2 * w923969 x) ∧
  (∀ y : Fin p → V, ‖(Matrix.of fun a b => ⟪y a, x b⟫_ℂ).det‖ ^ 2 ≤ w923969 x * ∏ a, ‖y a‖ ^ 2) ∧
  (0 < w923969 x → ∃ y : Fin p → V, Orthonormal ℂ y ∧ Submodule.span ℂ (Set.range y) = Submodule.span ℂ (Set.range x) ∧
    ‖(Matrix.of fun a b => ⟪y a, x b⟫_ℂ).det‖ ^ 2 = w923969 x)

def w032893 : Prop := ∀ (r : ℕ) (T N U V : Matrix (Fin r) (Fin r) ℂ) (ε : ℝ), w101243 T U V ε → Commute T N → 0 ≤ ε →
  ε ≤ 1 → ‖v821038 T‖ ≤ 1 →
    ‖v821038 (V * N * Uᴴ)‖ ^ 2 ≤ (1 + 6 * ε + 2 * ‖v821038 T‖ ^ 4) * ‖v821038 N‖ ^ 2 - ‖v821038 (Tᴴ * N - N * Tᴴ)‖ ^ 2

def w099467 : Prop := ∀ r : ℕ, ∃ c > (0 : ℝ), ∀ (T : Matrix (Fin r) (Fin r) ℂ) (p : ℕ)
  (N : Fin p → Matrix (Fin r) (Fin r) ℂ), IsNilpotent T → Orthonormal ℂ (fun a => v821038 (N a)) →
  v821038 T ∈ Submodule.span ℂ (Set.range fun a => v821038 (N a)) → c * ‖v821038 T‖ ^ 2 ≤ ∑ a, ‖v821038 (Tᴴ * N a - N a * Tᴴ)‖ ^ 2

def w590948 : Prop := ∀ (r p : ℕ) (T U V : Matrix (Fin r) (Fin r) ℂ) (N x : Fin p → Matrix (Fin r) (Fin r) ℂ) (ε : ℝ),
  w101243 T U V ε → (∀ a, Commute T (N a) ∧ ‖v821038 (N a)‖ = 1) → 0 ≤ ε → ε ≤ 1 → ‖v821038 T‖ ≤ 1 →
    ‖(Matrix.of fun a b => ⟪v821038 (N a), v821038 (Vᴴ * x b * U)⟫_ℂ).det‖ ^ 2 *
      Real.exp (∑ a, ‖v821038 (Tᴴ * N a - N a * Tᴴ)‖ ^ 2 - p * (6 * ε + 2 * ‖v821038 T‖ ^ 4)) ≤ w923969 fun b => v821038 (x b)

def w285585 : Prop := ∀ (p : ℕ) (m : ℂ → Matrix (Fin p) (Fin p) ℂ) (Ψ : ℂ → ℝ) (t₀ : ℂ) (κ C : ℝ),
  (∀ a b, AnalyticAt ℂ (fun t => m t a b) t₀) → 0 < Ψ t₀ → ‖(m t₀).det‖ ^ 2 = Ψ t₀ →
  (∀ᶠ t in 𝓝 t₀, ∃ m' : Matrix (Fin p) (Fin p) ℂ, (∀ a b, ‖m' a b - m t a b‖ ≤ C * ‖t - t₀‖ ^ 3) ∧
    ‖m'.det‖ ^ 2 * Real.exp (κ * ‖t - t₀‖ ^ 2 - C * ‖t - t₀‖ ^ 3) ≤ Ψ t) → v788731 Ψ t₀ κ

def w350400 : Prop := ∀ (n d r : ℕ) (θ : w704041 n → w704041 n →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ), w467075 d r θ →
  ∀ (p : ℕ) (Φ : ℂ → w704041 n) (ξ : Fin p → ℂ → w704041 n) (η : w704041 n) (t₀ : ℂ) (N : Fin p → Matrix (Fin r) (Fin r) ℂ) (κ : ℝ),
    w214054 d Φ t₀ → w209013 (Φ t₀) → (∀ a, w214054 d (ξ a) t₀) → w398064 Φ η t₀ →
    0 < w923969 (fun a => v821038 (θ (Φ t₀) (ξ a t₀))) → (∀ a, ‖v821038 (N a)‖ = 1 ∧ N a ∈ LinearMap.range (θ (Φ t₀))) →
    ‖(Matrix.of fun a b => ⟪v821038 (N a), v821038 (θ (Φ t₀) (ξ b t₀))⟫_ℂ).det‖ ^ 2 = w923969 (fun a => v821038 (θ (Φ t₀) (ξ a t₀))) →
    κ ≤ ∑ a, ‖v821038 ((θ (Φ t₀) η)ᴴ * N a - N a * (θ (Φ t₀) η)ᴴ)‖ ^ 2 →
      v788731 (fun t => w923969 fun a => v821038 (θ (Φ t) (ξ a t))) t₀ κ

def w334352 : Prop := ∀ (n d r : ℕ) (θ : w704041 n → w704041 n →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ), w467075 d r θ →
  ∀ (T : Type) (l : Filter T) (Φ ξ w005195 : T → w704041 n) (F η η' : w704041 n), w209013 F → w714145 d l Φ F →
    w714145 d l ξ η → w714145 d l w005195 η' →
      Tendsto (fun t => ⟪v821038 (θ (Φ t) (ξ t)), v821038 (θ (Φ t) (w005195 t))⟫_ℂ) l (𝓝 ⟪v821038 (θ F η), v821038 (θ F η')⟫_ℂ)

def w525627 : Prop := ∀ (n d r : ℕ) (θ : w704041 n → w704041 n →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ), w467075 d r θ →
  ∃ c, w869881 d r c fun F => v821038 ∘ₗ θ F

def w218866 : Prop := (∀ (Ψ W : ℂ → ℝ) (t : ℂ) (κ κ' : ℝ), v788731 Ψ t κ → v788731 W t κ' →
    v788731 (fun s => Ψ s * W s) t (κ + κ')) ∧
  (∀ (Ψ : ℂ → ℝ) (t : ℂ) (κ : ℝ), v788731 Ψ t κ → IsLocalMax Ψ t → κ ≤ 0) ∧
  ∀ (t₀ t : ℂ) (R : ℝ), ‖t - t₀‖ < R →
    v788731 (fun s => (R ^ 2 - ‖s - t₀‖ ^ 2) ^ 2) t (-(2 * R ^ 2 / (R ^ 2 - ‖t - t₀‖ ^ 2) ^ 2))

def w048899 : Prop := ∀ (Ψ : ℂ → ℝ) (t₀ : ℂ) (R c : ℝ), 0 < c → ContinuousOn Ψ (Metric.ball t₀ R) →
  (∀ t ∈ Metric.ball t₀ R, 0 < Ψ t → v788731 Ψ t (c * Ψ t)) →
    ∀ t ∈ Metric.ball t₀ R, c * Ψ t ≤ 2 * R ^ 2 / (R ^ 2 - ‖t - t₀‖ ^ 2) ^ 2

def Liouville : Prop := ∀ (Ψ : ℂ → ℝ) (B : ℝ), Continuous Ψ → (∀ t, 0 ≤ Ψ t ∧ Ψ t ≤ B) →
  (∀ t, 0 < Ψ t → v788731 Ψ t 0) → ∀ s t, Ψ s = Ψ t

variable {n : ℕ}

def w970949 (d r : ℕ) (c : ℝ) (θ : w704041 n → w704041 n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)) : Prop :=
  ∀ (Φ : ℂ → w704041 n) (η : w704041 n) (t₀ t : ℂ) (R : ℝ),
    (∀ α, DifferentiableOn ℂ (fun s => (Φ s).coeff α) (Metric.ball t₀ R)) → (∀ s ∈ Metric.ball t₀ R, w232148 d (Φ s)) →
    t ∈ Metric.ball t₀ R → w398064 Φ η t → c * ‖θ (Φ t) η‖ ^ 2 ≤ 2 * R ^ 2 / (R ^ 2 - ‖t - t₀‖ ^ 2) ^ 2

def v619242 : Prop := ∀ (n d r : ℕ) (c : ℝ) (θ : w704041 n → w704041 n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)),
  w869881 d r c θ → w970949 d r c θ

def w770616 : Prop := ∀ (n d r : ℕ) (c : ℝ) (θ : w704041 n → w704041 n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)), 1 ≤ d →
  w869881 d r c θ → w970949 d r c θ → ∀ (g : ℂ → Matrix (Fin n) (Fin n) ℂ) (F ξ : w704041 n),
    (∀ i j, Differentiable ℂ fun t => g t i j) → (∀ t, IsUnit (g t)) → w232148 d F → ξ.IsHomogeneous d →
      ‖θ (subst (g 1) F) (subst (g 1) ξ)‖ = ‖θ (subst (g 0) F) (subst (g 0) ξ)‖

def v306242 : Prop := ∀ (n d r : ℕ) (c : ℝ) (θ : w704041 n → w704041 n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)), 1 ≤ d →
  w869881 d r c θ → w970949 d r c θ → ∀ (F ξ w005195 : w704041 n) (g : GL (Fin n) ℂ), w232148 d F → ξ.IsHomogeneous d →
    w005195.IsHomogeneous d → ⟪θ (subst g.val F) (subst g.val ξ), θ (subst g.val F) (subst g.val w005195)⟫_ℂ = ⟪θ F ξ, θ F w005195⟫_ℂ

def v774258 : Prop := ∀ (n d : ℕ) (Φ : ℕ → w704041 n) (g : ℕ → GL (Fin n) ℂ) (F G : w704041 n), 3 ≤ d → w209013 F →
  w209013 G → w714145 d atTop Φ F → w714145 d atTop (fun k => subst (g k).val (Φ k)) G →
    ∃ g₀ : GL (Fin n) ℂ, G = subst g₀.val F

def Lift : Prop := ∀ (n d r : ℕ) (c : ℝ) (θ : w704041 n → w704041 n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)) (F : w704041 n), 1 ≤ d →
  w869881 d r c θ → w232148 d F → ∃ δ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ G ξ : w704041 n, G.IsHomogeneous d → size (G - F) < δ →
    ξ.IsHomogeneous d → ∃ Y : Matrix (Fin n) (Fin n) ℂ, size (ξ + ∑ i, ∑ j, Y i j • (X j * pderiv i G)) ≤ C * ‖θ G ξ‖

def w335959 : Prop := ∀ (n d : ℕ) (F : w704041 n), 3 ≤ d → w232148 d F → ∃ δ > (0 : ℝ), ∃ C ≥ (0 : ℝ),
  ∀ (Φ : ℂ → w704041 n) (a : ℂ) (ρ : ℝ) (g : GL (Fin n) ℂ), w374000 d Φ → ‖a‖ < 1 → size (subst g.val (Φ 0) - F) ≤ ρ →
    ρ + C * Real.log ((1 + ‖a‖) / (1 - ‖a‖)) < δ →
      ∃ g' : GL (Fin n) ℂ, size (subst g'.val (Φ a) - F) ≤ ρ + C * Real.log ((1 + ‖a‖) / (1 - ‖a‖))

structure w775258 : Prop where
  w042989 : w063982
  w459039 : w674610
  w367924 : w942211
  w931733 : w302138
  w421781 : w747098
  w255218 : w511487
  w590838 : v810778
  w735868 : w677331
  w710869 : w063982 → w674610 → w942211 → w302138 → w747098 → w511487 → v810778 → w677331 → w016441
  w979360 : w540370
  G2 : v873513
  w047994 : v754175
  w260135 : v754175 → w252727
  w645496 : v754175 → w071412
  w239012 : v754175 → w491641
  w160042 : w064238
  A1 : w064238 → v330102
  A2 : w838211
  w800264 : w064238 → w838211 → w296456
  w029086 : w064238 → w838211 → w819484
  w771673 : w024822
  w456837 : w064238 → w024822 → w924852
  w945029 : w296456 → v688080
  K1 : v602443
  K2 : v602443 → v917016
  w513889 : v602443 → v917016 → w383703
  w961996 : v602443 → w556306
  w926895 : v878938
  E2 : v602443 → w721673
  w209888 : v602443 → v611333
  w608183 : v602443 → v878938 → w721673 → v611333 → w353862
  w248003 : v602443 → v917016 → w383703 → v688080 → w353862 → w095208
  E6 : v602443 → w064238 → v419420
  E7 : v602443 → w383703 → w540370 → v873513 → w325652
  w966260 : v602443 → w063982 → w064238 → w894234
  N2 : v602443 → w063982 → w894234 → v556251
  T1 : w556306 → w838211 → v556251 → v821188
  w074002 : w252727 → w071412 → w491641 → v249888
  w561525 : w016441 → w383703 → w556306 → w095208 → v419420 → w325652 → v821188 → v249888 → w064238 →
    w296456 → w819484 → w715792
  M0 : w211864
  w064955 : w804453
  M2 : w211864 → w032893
  w654583 : w211864 → w099467
  w882884 : w211864 → w804453 → w032893 → w590948
  w030224 : w285585
  w323815 : w211864 → w064238 → v330102 → w590948 → w285585 → w350400
  w915989 : w211864 → w064238 → v330102 → w334352
  w561542 : w211864 → w064238 → w804453 → w099467 → w350400 → w334352 → w525627
  S0 : w218866
  S1 : w218866 → w048899
  w649985 : w218866 → Liouville
  w831177 : w064238 → w048899 → v619242
  w005260 : w064238 → w296456 → w024822 → w924852 → Liouville → w770616
  w672972 : w024822 → w770616 → v306242
  w736679 : w064238 → w296456 → w024822 → w924852 → v774258
  w526792 : w064238 → w296456 → Lift
  w983214 : w064238 → w296456 → w024822 → w924852 → v774258 → Lift → w023567 → w335959
  w747250 : w064238 → w024822 → v774258 → w335959 → w772194

theorem w775258.v080706 (R : w775258) : w023567 := by
  intro n d hd
  have hO := R.w800264 R.w160042 R.A2
  have hB := R.K2 R.K1
  have hK := R.w513889 R.K1 hB
  have hS := R.w961996 R.K1
  have hL := R.A1 R.w160042
  obtain ⟨r, θ, hθ⟩ := R.w561525 (R.w710869 R.w042989 R.w459039 R.w367924 R.w931733 R.w421781 R.w255218 R.w590838 R.w735868) hK hS
    (R.w248003 R.K1 hB hK (R.w945029 hO) (R.w608183 R.K1 R.w926895 (R.E2 R.K1) (R.w209888 R.K1))) (R.E6 R.K1 R.w160042) (R.E7 R.K1 hK R.w979360 R.G2)
    (R.T1 hS R.A2 (R.N2 R.K1 R.w042989 (R.w966260 R.K1 R.w042989 R.w160042))) (R.w074002 (R.w260135 R.w047994) (R.w645496 R.w047994) (R.w239012 R.w047994)) R.w160042 hO
    (R.w029086 R.w160042 R.A2) n d hd
  obtain ⟨c, hc⟩ := R.w561542 R.M0 R.w160042 R.w064955 (R.w654583 R.M0) (R.w323815 R.M0 R.w160042 hL (R.w882884 R.M0 R.w064955 (R.M2 R.M0)) R.w030224)
    (R.w915989 R.M0 R.w160042 hL) n d r θ hθ
  have h4 := R.w831177 R.w160042 (R.S1 R.S0) n d r c _ hc
  exact ⟨r, c, _, hc, h4, R.w672972 R.w771673 (R.w005260 R.w160042 hO R.w771673 (R.w456837 R.w160042 R.w771673) (R.w649985 R.S0)) n d r c _ (by omega) hc h4⟩

theorem w775258.w942444 (R : w775258) : w772194 :=
  have hO := R.w800264 R.w160042 R.A2
  have hF := R.w456837 R.w160042 R.w771673
  have hP := R.w736679 R.w160042 hO R.w771673 hF
  R.w747250 R.w160042 R.w771673 hP (R.w983214 R.w160042 hO R.w771673 hF hP (R.w526792 R.w160042 hO) R.v080706)

end w341306.w776185
