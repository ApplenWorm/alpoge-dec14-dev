import P.M07053

set_option autoImplicit false
noncomputable section
namespace w581521.w569026
open Matrix Complex
open W hiding w625077 v782114 w356848 w076074 w926431 w158966 w024916 w925012 w867876 w644116 w873392 w999565 w303248 w366903 w727806 w200049 w250165 w822722 w025473
open w964983 (w488775 v930430 w379299 v376252 w595371)
open w926680 hiding w260610 w635875 w867876 w873392 w424917 w075978
open w810138 (w300491 v460876)

section
variable {D : w063846} {m : ℕ} (ρ : Fin D.n → w427199 m ℚ) (ψ a : w427199 m ℚ) (z : w427199 m ℝ)
def v647467 (x : w295602 D.n ℝ) : w427199 m ℝ := ∑ k, x k • w093127 (ρ k)
def Lift (h : w427199 D.n ℝ) (A : w427199 m ℝ) : Prop := Aᵀ * w093127 ψ * A = w093127 ψ ∧ A * w093127 a = w093127 a * A ∧ ∀ x, A * v647467 ρ x = v647467 ρ (h *ᵥ x) * A
structure w765278 (y : w295602 D.n ℝ) (t : Fin 2 → w427199 D.n ℚ) (e : Fin 2 → w427199 m ℚ) (X : ℕ) (q : ℚ) : Prop where
  cut : v699051 D ∧ y ∈ D.X ∧ |(w825663 D.L ℤ).det| ≤ X ∧ ∀ i, w039537 (t i) y = y
  pair : Pair D m ρ ψ a z t e ∧ a ≠ 0 ∧ v010796 ρ ψ z y
  w051283 : ∀ c : w427199 m ℚ, c * a = a * c → (∀ i, c * ρ i = ρ i * c) → c ∈ Algebra.adjoin ℚ {a}
  w481399 : ∀ i (c : w427199 m ℚ), c * a = a * c → (∀ x, t i *ᵥ x = x → c * ∑ k, x k • ρ k = (∑ k, x k • ρ k) * c) → c * e i = e i * c
  den : (∀ k, w921278 X (ρ k)) ∧ w921278 X ψ ∧ w921278 X ψ⁻¹ ∧ w921278 1 a ∧ -(a * a).trace ≤ X ∧ ∀ i, w921278 X (t i) ∧ w921278 X (e i)
  w033404 : 0 < q ∧ (∀ i, ∀ v ∈ D.pp y, w039537 (t i) v = v → (v647467 ρ v ^ 2 * w093127 (e i)).trace = q * w770535 D y v) ∧
    ∀ v, |(v647467 ρ v ^ 2).trace| ≤ X * w770535 D y v
def w528174 {D₀ : w063846} {m₀ : ℕ} (ι : Matrix (Fin D.n) (Fin D₀.n) ℚ) (ρ₀ : Fin D₀.n → w427199 m₀ ℚ) (w652736 a₀ : w427199 m₀ ℚ) (z₀ : w427199 m₀ ℝ)
    (e₀ : Fin 2 → w427199 m₀ ℚ) (e : Fin 2 → w427199 m ℚ) (X : ℕ) : Prop := ∃ (κ : Algebra.adjoin ℚ (insert a₀ (Set.range ρ₀)) →ₐ[ℚ] w427199 m ℚ),
  (∀ b, κ b * a = a * κ b ∧ (w921278 1 b.1 → w921278 X (κ b)) ∧ (∀ k, b.1 = ρ₀ k → κ b = ∑ i, ι i k • ρ i) ∧ (∀ i, b.1 = e₀ i → κ b = e i) ∧
    (∀ b', b.1ᵀ * w652736 = w652736 * b'.1 → (κ b)ᵀ * ψ = ψ * κ b') ∧ (b.1 = a₀ → κ b ∈ Algebra.adjoin ℚ {a} ∧
      ∀ P : Polynomial ℝ, z₀ = Polynomial.aeval (w093127 a₀) P → z = Polynomial.aeval (w093127 (κ b)) P)) ∧ m * D₀.n = m₀ * D.n
def w062698 (h : w427199 D.n ℝ) (e e' : w427199 m ℚ) : Prop := ∃ A, Lift ρ ψ a h A ∧ w093127 e' * A = A * w093127 e
def w269734 (y : w295602 D.n ℝ) : w427199 m ℝ := (2 : ℝ) • v647467 ρ y + z
def w094395 {k : ℕ} (φ : Matrix (Fin D.n) (Fin k) ℚ) (e : w427199 m ℚ) (d : ℕ) : Prop := ∀ (N : ℕ) (g : w427199 m ℤ), 0 < N → 3 ∣ N →
  w217210 (d * N) g 1 → (w692049.w277309 g)ᵀ * ψ * w692049.w277309 g = ψ → w692049.w277309 g * (1 - e) = 1 - e →
  (∀ c, w871141 c ∈ w697109 ρ a φ → e * c * e * w692049.w277309 g = w692049.w277309 g * (e * c * e)) → ∃ (G : w427199 m ℤ) (γ : w473129 D.n), w217210 N G 1 ∧ w217210 N γ.1 1 ∧
    Lift ρ ψ a (w093127 (w277309 γ)) (w093127 (w692049.w277309 G)) ∧ w692049.w277309 G * e = w692049.w277309 g * e ∧ (∀ c ∈ w697109 ρ a φ, c * w871141 (w692049.w277309 G) = w871141 (w692049.w277309 G) * c) ∧
      ∃ γ', w277309 γ * φ = φ * γ'
end
def w317678 (P : ℕ → ∀ (D : w063846) {m : ℕ}, (Fin D.n → w427199 m ℚ) → w427199 m ℚ → w427199 m ℚ → w427199 m ℝ → w295602 D.n ℝ → (Fin 2 → w427199 D.n ℚ) →
    (Fin 2 → w427199 m ℚ) → ℕ → ℚ → Prop) : Prop := ∀ n m, ∃ c : ℕ, ∀ (D : w063846) ρ ψ a z y t e X q, D.n ≤ n →
  w765278 (m := m) ρ ψ a z y t e X q → P c D ρ ψ a z y t e X q

def w506671 : Prop := ∀ D₀ m₀ ρ₀ w652736 a₀ z₀ y₀ t₀ e₀, w704127 (D := D₀) (m := m₀) ρ₀ w652736 a₀ y₀ z₀ t₀ e₀ → v010796 ρ₀ w652736 z₀ y₀ → ∀ n, ∃ (c : ℕ) (q : ℚ),
  ∀ D ι X t, v699051 D → D.n ≤ n → w748115 D₀ D ι X X → w213904 D ι t₀ t → ∃ m ρ ψ a z e, w765278 (m := m) ρ ψ a z (w039537 ι y₀) t e ((X + 2) ^ c) q ∧
    w528174 ρ ψ a z ι ρ₀ w652736 a₀ z₀ e₀ e ((X + 2) ^ c)
def w496632 : Prop := w317678 fun c D m ρ ψ a z _ t e X _ => (∀ h ∈ w997872 D, ∃ A, Lift ρ ψ a h A) ∧ (∀ y ∈ D.X, v010796 ρ ψ z y) ∧
  (∀ B α i, w300119 D B α → ∃ e', w062698 ρ ψ a (w093127 α) (e i) e' ∧ w921278 ((X + B + 2) ^ c) e' ∧ ∀ γ ∈ D.w499190 3,
    w277309 γ * α * t i * α⁻¹ = α * t i * α⁻¹ * w277309 γ → w062698 ρ ψ a (w093127 (w277309 γ * α)) (e i) e') ∧
  ∀ γ ∈ D.w499190 3, ∃ A : w427199 m ℤ, A.det ≠ 0 ∧ (ψ⁻¹ * (w692049.w277309 A)ᵀ * ψ * w692049.w277309 A).trace ≤ (X + 2) ^ c ∧ w692049.w277309 A * a = a * w692049.w277309 A ∧
    ∀ x, w093127 (w692049.w277309 A) * v647467 ρ x = v647467 ρ (v089970 γ x) * w093127 (w692049.w277309 A)
def w416192 : Prop := v508713 → w181703 → w264673 → w047011 → w335350 → w260610 → w496632
def w001044 : Prop := ∀ D₀ m₀ ρ₀ w652736 a₀ z₀ y₀ t₀ e₀, w704127 (D := D₀) (m := m₀) ρ₀ w652736 a₀ y₀ z₀ t₀ e₀ → ∃ η > 0, ∀ D ι X t m ρ ψ a z e q,
  w748115 D₀ D ι X X → w213904 D ι t₀ t → w765278 (m := m) ρ ψ a z (w039537 ι y₀) t e X q → w528174 ρ ψ a z ι ρ₀ w652736 a₀ z₀ e₀ e X →
  ∀ B T (α l : Fin 2 → _) (e' : Fin 2 → _) x, (∀ i, w300119 D B (α i) ∧ l i * α i = α i * t i ∧ w062698 ρ ψ a (w093127 (α i)) (e i) (e' i)) →
    w783655 D (w039537 ι y₀) t η T l x → (e' 0).rank ≤ (e' 1 * e' 0).rank + (minpoly ℚ a).natDegree
def w551981 : Prop := v508713 → w584338 → w496632 → w001044
def w568236 {m : ℕ} (a : w427199 m ℚ) (u : Fin 2 → w427199 m ℝ) (j : w427199 m ℝ) (e : Fin 2 → w427199 m ℚ) : Prop :=
  (u 0 = u 1 ∧ ∀ b ∈ Algebra.adjoin ℚ {a}, (w093127 (b * (e 0 - e 1)) * j).trace = 0) ∨ (e 1 * e 0).rank < (e 0).rank ∧
    ∀ i v, w093127 (e i) *ᵥ v = v → w093127 (e (i + 1)) *ᵥ v = 0 → j *ᵥ v = u (i + 1) *ᵥ v
def w512857 : Prop := w317678 fun _ D m ρ ψ a z y t e _ _ => (∀ v ∈ D.pp y, (∀ i, w039537 (t i) v = -v) → v = 0) → ∃ u : Fin 2 → w427199 m ℝ,
  (∀ i, u i ∈ Algebra.adjoin ℝ {w093127 a} ∧ u i ^ 2 = -1) ∧ ∀ (h : Fin 2 → _) (e' : Fin 2 → _) x, (∀ i, h i ∈ w997872 D ∧ h i *ᵥ y = x ∧
    w062698 ρ ψ a (h i) (e i) (e' i)) → (e' 0).rank ≤ (e' 1 * e' 0).rank + (minpoly ℚ a).natDegree → w568236 a u (w269734 ρ z x) e'
def w913640 : Prop := v508713 → w496632 → w512857
def w769723 : Prop := ∀ m, ∃ c : ℕ, ∀ (ψ a : w427199 m ℚ) (X : ℕ) (u : Fin 2 → w427199 m ℝ), ψᵀ = -ψ → ψ.det ≠ 0 → aᵀ * ψ + ψ * a = 0 →
  Irreducible (minpoly ℚ a) → w921278 X ψ → w921278 X ψ⁻¹ → w921278 1 a → -(a * a).trace ≤ X →
  (∀ i, u i ∈ Algebra.adjoin ℝ {w093127 a} ∧ u i ^ 2 = -1) → (∃ Q : w427199 m ℝ, Q.PosDef ∧ (w093127 a)ᵀ * Q = -(Q * w093127 a)) →
  ∃ g ≤ m, ∃ (τ : Fin 2 → w300491 g) (Z : Fin 2 → Set (v460876 g ℤ)), (∀ i, τ i ∈ w810138.w499241 g ∧
    w810138.w040329 (τ i) ∈ Submodule.span ℝ (w810138.w163463 '' Z i) ∧ ∀ A ∈ Z i, w576462 A ≤ (X + 2) ^ c ∧ w810138.w238469 A ∧ ∀ A' ∈ Z i, A * A' = A' * A) ∧
    ∀ (Q j : w427199 m ℝ) (e : Fin 2 → w427199 m ℚ) (B : ℕ), Q.PosDef → j * w093127 a = w093127 a * j → jᵀ * w093127 ψ + w093127 ψ * j = 0 →
      (∀ i, e i * e i = e i ∧ (e i)ᵀ * ψ = ψ * e i ∧ a * e i = e i * a ∧ w921278 B (e i) ∧ j * w093127 (e i) = w093127 (e i) * j ∧
        j ^ 2 * w093127 (e i) = -w093127 (e i) ∧ Q * w093127 (e i) = w093127 ψ * j * w093127 (e i)) → (e 0).rank = (e 1).rank →
      (e 0).rank ≤ (e 1 * e 0).rank + (minpoly ℚ a).natDegree → w568236 a u j e →
      ∃ φ φ' : Matrix (Fin m ⊕ w810138.w613553 g) (Fin m ⊕ w810138.w613553 g) ℚ, w806956 ((X + B + 2) ^ c) φ ∧ φ' * φ = fromBlocks (e 0) 0 0 1 ∧
        φ = fromBlocks (e 1) 0 0 1 * φ * fromBlocks (e 0) 0 0 1 ∧ φ.map Rat.cast * fromBlocks j 0 0 (w810138.w040329 (τ 0)) =
          fromBlocks j 0 0 (w810138.w040329 (τ 1)) * φ.map Rat.cast ∧ ((fromBlocks ψ 0 0 (-J (Fin g) ℚ))⁻¹ * φᵀ *
            fromBlocks ψ 0 0 (-J (Fin g) ℚ) * φ).trace ≤ (X + B + 2) ^ c
def w745613 : Prop := ∀ D₀ m₀ ρ₀ w652736 a₀ z₀ y₀ t₀ e₀ i H₀ φ₀ c₀ y' s₀ j H₁ φ₁ c₁ e₁, w704127 (D := D₀) (m := m₀) ρ₀ w652736 a₀ y₀ z₀ t₀ e₀ →
  w651324 D₀ (t₀ i) H₀ φ₀ c₀ → v468098 H₀ y' s₀ → w651324 H₀ (s₀ j) H₁ φ₁ c₁ → e₁ * e₀ i = e₁ → (∀ b ∈ w697109 ρ₀ a₀ φ₀, b * w871141 e₁ = w871141 e₁ * b) →
  w055914 ρ₀ w652736 a₀ (w039537 φ₀ y' + c₀) (φ₀ * φ₁) e₁ → ∀ n, ∃ c : ℕ, ∀ D ι X t m ρ ψ a z e q α l e' H φ ι' s l' H' φ' z', D.n ≤ n →
    w748115 D₀ D ι X X → w213904 D ι t₀ t → w765278 (m := m) ρ ψ a z (w039537 ι y₀) t e X q → w528174 ρ ψ a z ι ρ₀ w652736 a₀ z₀ e₀ e X → w300119 D X α →
    l * α = α * t i → w062698 ρ ψ a (w093127 α) (e i) e' → w651324 D l H φ (w039537 (α * ι) c₀) → w921278 1 φ → φ * ι' = α * ι * φ₀ → w748115 H₀ H ι' X X →
    w213904 H ι' s₀ s → w925012 H X (s j) l' → w651324 H l' H' φ' z' → ∃ e'' d, 0 < d ∧ d ≤ (X + 2) ^ c ∧ w921278 d e'' ∧ e'' * e' = e'' ∧
      e'' * e'' = e'' ∧ e''ᵀ * ψ = ψ * e'' ∧ w871141 e'' ∈ w697109 ρ a (φ * φ') ∧ (∀ x, w373212 ρ (w871141 (φ * φ') *ᵥ x) * w871141 e'' = 0 → x = 0) ∧
      w094395 ρ ψ a (φ * φ') e'' d ∧ ∀ x ∈ w409063 H (w093127 l'), ∀ b ∈ w697109 ρ a (φ * φ'), w871141 e'' * b * w871141 e'' * w373212 ρ (v337716 (w039537 φ x + w039537 (α * ι) c₀)) =
        w373212 ρ (v337716 (w039537 φ x + w039537 (α * ι) c₀)) * (w871141 e'' * b * w871141 e'')
def w778481 : Prop := w047011 → w175548 → w496632 → w745613
def w725272 : Prop := v508713 → w181703 → w264673 → w047011 → w335350 → w260610 → w190434 → w184742 → w506671 → w496632 → w001044 → w512857 → w769723 → w570388 → w745613 → w637927

end w581521.w569026
