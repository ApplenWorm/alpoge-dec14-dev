import P.M34877
import P.M53372

set_option autoImplicit false
noncomputable section
namespace w837530.v821721
open Matrix Complex w581521 w175273 w175273.w892357 MvPolynomial Filter Topology
open w810138 (w300491 w478944)
open w228282 (co w982834 w833695 w247873)
open w299695 (w042895 E w524132)
open w581521.w964983 (v376252 v930430)

def w492105 {g r : ℕ} (T : w300491 (g + r)) : ℝ := ((w228282.v918804 T).map im).det
structure w376627 (g r M a b : ℕ) : Prop where
  law : 0 < a ∧ ∀ β ∈ w228282.w457624 g r M, w228282.w419489 β ∧ ∀ T ∈ w982834 g r, ∃ s : ℂ, co M (w810138.v089970 β.1 T) = s • co M T ∧
    s ^ (2 * a) = (w810138.den β.1 T).det ^ a
  low : ∃ C : ℝ, ∀ T ∈ w982834 g r, 1 ≤ C * (‖co M T‖ ^ 4 * w492105 T)
  w609506 : ∀ T₁ ∈ w982834 g r, ∃ k ≤ b, ∃ h : MvPolynomial (w247873 g r M) ℂ, h.IsHomogeneous k ∧ eval (co M T₁) h ≠ 0 ∧ ∃ C : ℝ,
    ∀ T ∈ w982834 g r, ∀ i j, Real.exp |(w833695 T i j).im| * ‖eval (co M T) h‖ ≤ C * ‖co M T‖ ^ k
  w013419 : ∀ T₁ ∈ w982834 g r, ∃ U : Finset (w810138.w529675 g M), U.card ≤ b ∧ ∏ c ∈ U, co M T₁ (none, c) ≠ 0 ∧ ∀ (m : ℕ) (A : ℝ), ∃ C : ℝ,
    ∀ T ∈ w982834 g r, (∀ i j, |(w833695 T i j).im| ≤ A) → (‖∏ c ∈ U, co M T (none, c)‖ * ‖co M T‖ ^ m) ^ 4 * w492105 T ^ (U.card + m) ≤ C
structure w380327 (D : w063846) {κ : Type} [Fintype κ] (t : w295602 D.n ℝ → κ → ℂ) (Λ : Set (w473129 D.n)) (a j b : ℕ) (𝒥 : w295602 D.n ℝ → ℂ) : Prop where
  w499379 : 0 < a ∧ 0 < j ∧ D.w750543 𝒥 ∧ ∀ i, D.w750543 (t · i)
  law : ∀ δ ∈ Λ, w581521.w323984 D.L D.y₀ δ ∧ ∀ y ∈ D.X, ∃ s : ℂ, t (v089970 δ y) = s • t y ∧ s ^ a * 𝒥 (v089970 δ y) = D.w825404 (v930430 D δ) y ^ j * 𝒥 y
  low : ∃ C : ℝ, ∀ y ∈ D.X, 1 ≤ C * (‖t y‖ ^ (2 * a) * (‖𝒥 y‖ ^ 2 * v376252 D y ^ j))
  w013419 : ∀ y₁ ∈ D.X, ∃ k ≤ b, ∃ h : MvPolynomial κ ℂ, h.IsHomogeneous k ∧ eval (t y₁) h ≠ 0 ∧ ∀ m : ℕ, ∃ C : ℝ, ∀ y ∈ D.X,
    (‖eval (t y) h‖ * ‖t y‖ ^ m) ^ (2 * a) * (‖𝒥 y‖ ^ 2 * v376252 D y ^ j) ^ (k + m) ≤ C
section
variable {n g r : ℕ} {D : w194980 n} {μ₀ : w295602 n ℂ} {B : w892357 g} {𝔲 : w228282.Sub r} (e : v200799 D μ₀ r B 𝔲)
structure w761908 (q : ℕ) (s : MvPolynomial (Fin n × Fin (w293545 D μ₀)) ℂ) : Prop where
  le : 0 < q ∧ q ≤ r + 1
  wt : ∀ (F : Matrix _ _ ℂ) (u : w427199 (w293545 D μ₀) ℂ), w743629 s (F * u) = u.det ^ q * w743629 s F
  ne : ∀ μ F, w012146 D μ₀ μ F → w743629 s (of F) ≠ 0
  law : ∀ μ F, w012146 D μ₀ μ F → ∀ (γ : w473129 n) (β : w810138.w467740 (g + r)) (δ : w473129 B.D.n), w228282.w419489 β → w581521.w323984 B.D.L B.D.y₀ δ →
    e.α * γ.1.map Int.cast = δ.1.map Int.cast * e.α → (∀ x, e.ρ (γ.1.map Int.cast *ᵥ x) * w810138.v886128 β.1 = w810138.v886128 β.1 * e.ρ x) →
    ∀ μ' ∈ v202846 D μ₀, μ = γ.1.map Int.cast *ᵥ μ' → e.σ μ = v481252 β δ (e.σ μ') ∧
      w743629 s ((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * of F) * (w810138.den β.1 (e.σ μ').1).det * B.D.w825404 (v930430 B.D δ) (e.σ μ').2 ^ q = w743629 s (of F)
  idx : ∀ μ F, w012146 D μ₀ μ F → ∀ t ∈ w779923 D.L D.w ℂ 2, w743629 s ((1 + ad D.L ℂ t)ᵀ * of F) = w743629 s (of F)
  nm : ∀ μ F, w012146 D μ₀ μ F → ∀ a, w323984 D μ₀ a → ∀ μ' ∈ v202846 D μ₀, μ = a.map ofReal *ᵥ μ' →
    ‖w743629 s ((a.map ofReal)ᵀ * of F)‖ ^ 2 * (w492105 (e.σ μ').1 * v376252 B.D (e.σ μ').2 ^ q) =
      ‖w743629 s (of F)‖ ^ 2 * (w492105 (e.σ μ).1 * v376252 B.D (e.σ μ).2 ^ q)
def Lw (M : ℕ) (Λ : Set (w473129 B.D.n)) (Γ : Subgroup (w473129 n)) : Prop := ∀ γ ∈ Γ, w323984 D μ₀ (γ.1.map Int.cast) ∧ ∃ β ∈ w228282.w457624 g r M, ∃ δ ∈ Λ,
  e.α * γ.1.map Int.cast = δ.1.map Int.cast * e.α ∧ ∀ x, e.ρ (γ.1.map Int.cast *ᵥ x) * w810138.v886128 β.1 = w810138.v886128 β.1 * e.ρ x
def w413510 (b : ℕ) : Prop := n ≤ b ∧ r ≤ b ∧ (∀ i p p', w399838.w384056 b (e.ρ (Pi.single i 1) p p')) ∧ ∀ t ∈ w779923 D.L D.w ℝ 2, ∀ A : ℝ,
  0 ≤ A → (∀ p p', |∑ i, t i * (e.ρ (Pi.single i 1) p p' : ℝ)| ≤ A) → ∀ i, |t i| ≤ b * A
def w964983 (W : Set (B.P r)) (u : B.P r → ℂ) : Prop := ∀ (ι : Type) [Fintype ι] (Φ : (ι → ℂ) → B.P r) v,
  AnalyticAt ℂ (fun v => v811181 (Φ v)) v → (∀ᶠ v in 𝓝 v, Φ v ∈ W) → AnalyticAt ℂ (fun v => u (Φ v)) v
end
def w448691 {A κ : Type} [Fintype κ] (X : Set A) (θ : A → κ → ℂ) (k : ℕ) (u : A → ℂ) : Prop :=
  (∀ x ∈ X, ∀ x' ∈ X, ∀ s : ℂ, θ x' = s • θ x → u x' = s ^ k * u x) ∧ ∃ C : ℝ, ∀ x ∈ X, ‖u x‖ ≤ C * ‖θ x‖ ^ k
def w535948 (Q : ∀ (n : ℕ) (D : w194980 n) (μ₀ : w295602 n ℂ) (g r : ℕ) (B : w892357 g) (𝔲 : w228282.Sub r) (_ : v200799 D μ₀ r B 𝔲) (κ : Type) [Fintype κ],
    (B.P r → κ → ℂ) → Subgroup (w473129 n) → ℕ → Prop) : Prop :=
  w625077 fun n D μ₀ g r B 𝔲 e => ∀ M (κ : Type) [Fintype κ] (t : _ → κ → ℂ) Λ Γ a a' j b 𝒥, w524132 b → a ≤ b → a' ≤ b → j ≤ b → w413510 e b →
    w376627 g r M a b → w380327 B.D t Λ a' j b 𝒥 → Lw e M Λ Γ → Q n D μ₀ g r B 𝔲 e _ (w228768 (co M) t) Γ b
def w876214 : Prop := w625077 fun _ _ _ _ _ _ _ e => ∃ q s, w761908 e q s
def w097783 : Prop := ∀ g M r R, w056784.v080436 9 g M → w056784.w863139 g r M R → ∃ a ≤ E 1 R, w376627 g r M a (E 1 R)
def w283504 : Prop := w671555 fun _ _ _ _ _ B _ _ g' τ M R => ∃ a ≤ E 1 (R + M), ∃ j ≤ E 1 (R + M), ∃ 𝒥,
  w380327 B.D (fun y => w810138.w814753 M (τ y)) {δ | ∃ δ' ∈ w810138.w006465 g' M, w399838.B.w594461 τ δ δ'} a j (E 1 (R + M)) 𝒥 ∧ ∀ y ∈ B.D.X, τ y ∈ w810138.w499241 g'
def w097933 : Prop := w625077 fun _ _ _ _ _ _ _ e => ∀ R, w350125 e R → w413510 e (E 3 R)
def w026459 : Prop := w535948 fun _ D μ₀ _ _ _ _ e κ _ Θ Γ b => ∀ δ (P : MvPolynomial κ ℂ), w042895 Set.univ δ P →
  v468098 D.v906890 μ₀ Γ (E 2 (δ + b)) {μ ∈ v202846 D μ₀ | eval (Θ (e.σ μ)) P = 0}
def w848704 : Prop := w535948 fun _ D μ₀ _ _ _ _ e _ _ Θ Γ b =>
  (∀ μ ∈ v202846 D μ₀, ∀ μ' ∈ v202846 D μ₀, w478944 (Θ (e.σ μ)) (Θ (e.σ μ')) → ∃ γ ∈ Γ, μ' = γ.1.map Int.cast *ᵥ μ) →
  ∀ δ, ∀ F ∈ w281062 D.v906890 μ₀ Γ δ, ∀ μ₁ ∈ v202846 D μ₀, F μ₁ ≠ 0 → ∃ k u, 0 < k ∧ k ≤ E 1 (δ + b) ∧ w964983 (e.σ '' v202846 D μ₀) u ∧
    w448691 (e.σ '' v202846 D μ₀) Θ k u ∧ u (e.σ μ₁) ≠ 0 ∧ ∀ μ ∈ v202846 D μ₀, F μ = 0 → u (e.σ μ) = 0
def w973852 : Prop := ∀ g r M (B : w892357 g) (κ : Type) [Fintype κ] (θ : _ → κ → ℂ) c w085098 w111452 𝒯 (l : B.L r) x Δ k u, 0 < M → 3 ∣ M →
  w228282.w767388 g M c w085098 → B.D.Base M θ w111452 → w810138.F.v827334 (B.X r) (w228768 (co M) θ) 𝒯 → w496948 l x →
  w810138.F.w989219 (B.X r) (w810138.F.w357546 (w228768 (co M) θ)) (w059429 M (v460018 l x)) → w399838.B.v996760 (v460018 l x) (w228768 (co M) θ) Δ → 0 < k → w964983 (v460018 l x) u →
  w448691 (v460018 l x) (w228768 (co M) θ) k u → ∀ p ∈ v460018 l x, u p ≠ 0 → ∃ P, w042895 Set.univ (Δ * k) P ∧ eval (w228768 (co M) θ p) P ≠ 0 ∧
    ∀ z ∈ v460018 l x, u z = 0 → eval (w228768 (co M) θ z) P = 0
def v549765 : Prop := w671555 fun _ D μ₀ _ _ _ _ e _ τ _ R => ∃ 𝔥, w228282.w668408 𝔥 (v458770 e τ μ₀) ∧ w228282.w117227 𝔥 (E 2 R) ∧ w228282.v460018 𝔥 (v458770 e τ μ₀) = v458770 e τ '' v202846 D μ₀
def w178906 : Prop := w097783 → w283504 → w097933 → w026459 → ∀ F, w399838.w265480 F → w840713 F
def w417400 : Prop := w097783 → w283504 → w097933 → w848704 → w973852 → v549765 → ∀ F, w399838.w265480 F → w411488 F
end w837530.v821721
