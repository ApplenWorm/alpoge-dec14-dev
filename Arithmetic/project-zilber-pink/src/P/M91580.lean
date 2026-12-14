import P.M58780
import P.M47845
import P.M21339
import P.M87292

set_option autoImplicit false
noncomputable section
namespace w581521.v568754
open Matrix Complex MvPolynomial
open w581521.w964983 (v930430 v376252 w488775)

section
variable (D : w063846)
def w403676 (Γ : Subgroup (w473129 D.n)) (k : ℕ) (f : w295602 D.n ℝ → ℂ) : Prop :=
  ∀ γ ∈ Γ, ∀ y ∈ D.X, f (v089970 γ y) = D.w825404 (v930430 D γ) y ^ k * f y
def w296653 (Γ : Subgroup (w473129 D.n)) : Set (w295602 D.n ℝ → ℂ) := {f | ∃ k, D.w750543 f ∧ w403676 D Γ k f ∧ w488775 D k f}
def w049370 (M : ℕ) (Λ : Subgroup (w473129 D.n)) : Prop := Λ ≤ D.w499190 M ∧ (Λ.subgroupOf (D.w499190 M)).FiniteIndex
def w654877 (M : ℕ) {κ : Type} (θ : w295602 D.n ℝ → κ → ℂ) (k : ℕ) : Prop := 0 < k ∧ ∀ j f, D.w387038 M (k * j) f ↔
  ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous j ∧ ∀ y ∈ D.X, f y = eval (θ y) P
def v795964 (B₀ : w196953 D.L D.y₀) (y : w295602 D.n ℝ) : Matrix (Fin D.n) (Fin (w293545 D.L D.y₀)) ℂ := D.e2 (D.co D.y₀ y) * of B₀
end
def v990159 {A κ : Type} (b : κ → ℕ) (u : A → κ → ℂ) (S : Set A) : Set (κ → ℂ) :=
  {x | ∃ s : ℂ, s ≠ 0 ∧ ∃ y ∈ S, ∀ i, x i = s ^ b i * u y i}
def w879198 {κ : Type} (S : Set (κ → ℂ)) (n : ℕ) : Prop := ∀ q : Fin (n + 1) → MvPolynomial κ ℂ,
  ∃ R : MvPolynomial (Fin (n + 1)) ℂ, R ≠ 0 ∧ aeval q R ∈ vanishingIdeal ℂ S
def w665555 (P : ∀ (D : w063846) (_ : ℕ) (κ : Type) [Fintype κ], (w295602 D.n ℝ → κ → ℂ) → Finset (Finset κ) → Prop) : Prop :=
  ∀ (D : w063846) (M : ℕ) (κ : Type) [Fintype κ] θ 𝒯, 0 < M → 3 ∣ M → D.Base M θ 𝒯 → P D M κ θ 𝒯

def w640954 : Prop := ∀ D : w063846, ∃ (B₀ : w196953 D.L D.y₀) (T : w196953 D.L D.y₀ → w295602 D.n ℂ) (d : w196953 D.L D.y₀ → ℂ) (c : ℝ), 0 < c ∧
  (∀ F, AnalyticAt ℂ d F ∧ (d F ≠ 0 → AnalyticAt ℂ T F)) ∧
  (∃ C : Matrix (Fin (w293545 D.L D.y₀)) (Fin D.n) ℂ, ∀ F, d F = (C * of F).det) ∧ ∀ y ∈ D.X, w012146 D.L D.y₀ y (v795964 D B₀ y) ∧
    w012146 D.L D.y₀ y (D.v132842 y * of B₀ :) ∧ ‖d (D.v132842 y * of B₀ :)‖ * v376252 D y = 1 ∧
    ‖((v795964 D B₀ y)ᴴ * w825663 D.L ℂ * v795964 D B₀ y).det‖ = c * v376252 D y ∧ (∀ g : w427199 D.n ℂ, d (g * v795964 D B₀ y :) = D.w825404 g y) ∧
    ∀ F, w012146 D.L D.y₀ y F → T F = D.co D.y₀ y ∧ ∃ u : Matrix _ _ ℂ, u.det ≠ 0 ∧ of F = v795964 D B₀ y * u ∧ d F = u.det
def w832856 : Prop := Lie.w725101 → Lie.w264051 → w640954
def w832119 : Prop := ∀ D : w063846, ContinuousOn (D.co D.y₀) D.X ∧ Bornology.IsBounded (D.co D.y₀ '' D.X) ∧ IsClosed D.X ∧
  (∃ O, IsOpen O ∧ D.co D.y₀ '' D.X = O ∩ LinearMap.range (D.pm D.y₀).mulVecLin) ∧
  ∃ ψ : w295602 D.n ℂ → w295602 D.n ℝ, ContinuousOn ψ (D.co D.y₀ '' D.X) ∧ ∀ y ∈ D.X, ψ (D.co D.y₀ y) = y
def w774911 : Prop := Lie.w725101 → Lie.w264051 → w640954 → w832119
def w444342 : Prop := ∀ D : w063846, (∀ g, D.w750543 (D.w825404 g)) ∧ (∀ f, D.w750543 f → ContinuousOn f D.X ∧
    (∃ φ, AnalyticOnNhd ℂ φ (D.co D.y₀ '' D.X) ∧ ∀ y ∈ D.X, f y = φ (D.co D.y₀ y)) ∧
    ∀ γ, w323984 D.L D.y₀ γ → D.w750543 fun y => f (v089970 γ y)) ∧
  ∀ (ι : Type) (f : ι → w295602 D.n ℝ → ℂ), (∀ i, D.w750543 (f i)) →
    (∀ R : ℝ, ∃ u : ι → ℝ, Summable u ∧ ∀ i, ∀ y ∈ D.X, 1 + ‖y‖ ≤ R → ‖f i y‖ ≤ u i) → D.w750543 fun y => ∑' i, f i y
def w002741 : Prop := w640954 → w832119 → w444342
def w814104 : Prop := w665555 fun D _ _ _ θ _ => ∀ U y, D.w496948 U y → ∃ (r : ℝ) (Φ : (Fin (D.w457948 U y) → ℂ) → w295602 D.n ℝ), 0 < r ∧
  Φ 0 = y ∧ (∀ w ∈ Metric.ball 0 r, Φ w ∈ D.v460018 U y) ∧
  (∀ f, D.w750543 f → DifferentiableOn ℂ (fun w => f (Φ w)) (Metric.ball 0 r)) ∧ ∀ s : ℂ, s ≠ 0 →
    Function.Injective (fderiv ℂ (fun w : Fin (D.w457948 U y + 1) → ℂ => (s + w 0) • θ (Φ (Fin.tail w))) 0)
def w559338 : Prop := Lie.w725101 → Lie.w264051 → F.w311857 → w640954 → w832119 → w814104

def w181703 : Prop := ∀ D : w063846, (∃ (C : ℝ) (k : ℕ), ∀ y ∈ D.X, 1 ≤ C * v376252 D y * (1 + ‖y‖) ^ k) ∧ ∀ Γ ≤ D.w499190 1,
  v805736.w418758.v037641 D.X (fun γ : Γ => v089970 γ.1) (fun γ => D.w825404 (v930430 D γ.1)) (fun y => √(v376252 D y)) fun y => 1 + ‖y‖
def w262933 : Prop := F.w249175 → w964983.w731612 → w640954 → w181703
def w488423 (D : w063846) (Γ : Subgroup (w473129 D.n)) (k : ℕ) (h : w295602 D.n ℝ → ℂ) (y : w295602 D.n ℝ) : ℂ :=
  ∑' γ : Γ, h (v089970 γ.1 y) / D.w825404 (v930430 D γ.1) y ^ k
def w967127 : Prop := ∀ D : w063846, ∀ Γ ≤ D.w499190 1, (∀ h ∈ D.w414667, ∀ᶠ k in Filter.atTop, w488423 D Γ k h ∈ D.w414667 ∧
    w403676 D Γ k (w488423 D Γ k h) ∧ w488775 D k (w488423 D Γ k h) ∧
      ∀ y ∈ D.X, Summable fun γ : Γ => h (v089970 γ.1 y) / D.w825404 (v930430 D γ.1) y ^ k) ∧
  ∀ p ∈ D.X, ∃ Q ∈ D.w414667, ∃ e : ℕ, 0 < e ∧ ∀ h ∈ D.w414667, h * Q ∈ D.w414667 ∧
    (h p ≠ 0 → ∀ᶠ m in Filter.atTop, w488423 D Γ (e * m) (h * Q) p ≠ 0)
def w957045 : Prop := F.w249175 → w832119 → w444342 → w181703 → w967127
def w812411 : Prop := ∀ D : w063846, ∀ Γ ≤ D.w499190 1, w296653 D Γ ⊆ D.w414667 ∧
  (∀ W, w810138.F.v556251 D.X (w296653 D Γ) W ↔ w810138.F.v556251 D.X D.w414667 W ∧ w059429 Γ W = W) ∧
  ∀ y ∈ D.X, ∀ T ⊆ D.X, T.Finite → y ∉ w059429 Γ T → ∃ f ∈ w296653 D Γ, f y ≠ 0 ∧ ∀ t ∈ T, f t = 0
def w210211 : Prop := F.w249175 → w832119 → w444342 → w181703 → w812411
def w220525 : Prop := F.w249175 → w812411 → w288750
def w846000 : Prop := ∀ D : w063846, ∀ Γ ≤ D.w499190 1, ∀ W, v556251 D.L D.y₀ Γ W ↔ w810138.F.v556251 D.X (w296653 D Γ) W
def w400997 : Prop := F.w249175 → w640954 → w444342 → w846000

def w025473 : Prop := w665555 fun D M _ _ θ 𝒯 => ∀ ε : ℝ, 0 < ε → ∃ K ⊆ D.X, IsCompact K ∧ ∀ T ∈ 𝒯, ∀ y ∈ D.X,
  ε * ‖θ y‖ ^ T.card ≤ ‖∏ i ∈ T, θ y i‖ → y ∈ w059429 (D.w499190 M) K
def w147228 : Prop := w832119 → w025473
def w946046 : Prop := w911354 fun D _ _ _ θ => ∀ U y, D.w496948 U y → w879198 (v990159 (fun _ => 1) θ (D.v460018 U y)) (D.w457948 U y + 1)
def w627337 : Prop := w810138.F.v575289 → w810138.F.v952115 → w810138.F.w738794 → F.w311857 → w655437 → w946046
def w299484 : Prop := w911354 fun D M κ _ θ => ∀ k b Λ, ∀ u ∈ D.w414667, w654877 D M θ k → w049370 D M Λ → w403676 D Λ (k * b) u →
  ∃ P : Polynomial (MvPolynomial κ ℂ), P.Monic ∧ ∀ s : ℂ, ∀ y ∈ D.X, (P.map (eval (s • θ y))).eval (s ^ b * u y) = 0
def w154741 : Prop := F.w249175 → w444342 → w181703 → w299484
def w442670 : Prop := ∀ (κ : Type) [Fintype κ] (S : Set (κ ⊕ Unit → ℂ)) (n : ℕ) (P : Polynomial (MvPolynomial κ ℂ)),
  (vanishingIdeal ℂ S).IsPrime → P.Monic → (∀ x ∈ S, (P.map (eval (x ∘ Sum.inl))).eval (x (.inr ())) = 0) →
    w879198 ((· ∘ Sum.inl) '' S) n → w879198 S n
def w950072 : Prop := ∀ D : w063846, (∀ M, 0 < M → w049370 D 1 (D.w499190 M)) ∧ ∀ Γ, v724242 D.L D.y₀ Γ → Γ ≤ D.w499190 1 ∧
  ∃ Λ ≤ Γ, w049370 D 1 Λ ∧ w049370 D 3 Λ ∧ ∀ γ ∈ D.w499190 1, ∀ s ∈ Λ, γ * s * γ⁻¹ ∈ Λ
def w447028 : Prop := F.w249175 → w950072
def w538605 : Prop := w665555 fun D M _ _ θ 𝒯 => ∀ k b Λ U y, ∀ u ∈ D.w414667, w654877 D M θ k → w049370 D M Λ → w403676 D Λ (k * b) u → D.w496948 U y →
  let A := v990159 (Sum.elim (fun _ => 1) fun _ : Unit => b) (fun x => Sum.elim (θ x) fun _ => u x) (D.v460018 U y)
  ∀ x ∈ zeroLocus ℂ (vanishingIdeal ℂ A), x ∘ Sum.inl ≠ 0 → (∃ T ∈ 𝒯, ∏ i ∈ T, x (.inl i) ≠ 0) → x ∈ A
def w178750 : Prop := w810138.w666576 → F.w249175 → F.w311857 → F.w973823 → F.w410663 → w950072 → w832119 → w444342 → w181703 → w814104 → w025473 → w946046 → w299484 → w442670 → w538605
def w865545 : Prop := w911354 fun D M _ _ _ => ∀ Λ U y, w049370 D M Λ → D.w496948 U y →
  w810138.F.w989219 D.X (w296653 D Λ) (w059429 Λ (D.v460018 U y))
def w093633 : Prop := F.w249175 → F.w311857 → w181703 → w812411 → w538605 → w865545
def w849985 : Prop := ∀ (n : ℕ) (L : w148367 n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)), J₀ ∈ w715738 L →
  v724242 L J₀ Γ → v006856 L J₀ Γ
def w017304 : Prop := w810138.F.w966260 → w810138.F.v461021 → w810138.F.w537396 → w810138.F.w738794 → w810138.F.w260135 → F.w249175 → F.w311857 → F.w997614 → w655437 → w288750 → w950072 → w444342 →
  w812411 → w846000 → w865545 → (w006228 → w849985) ∧ v542856

end w581521.v568754
