import P.M50520

set_option autoImplicit false
noncomputable section
namespace w957154.A
open MvPolynomial MeasureTheory Filter Topology Classical
open scoped BoundedContinuousFunction ENNReal
open w848704
def w483981 {g : ℕ} (q : (Fin g → ℂ) → ℝ) : Prop := ∃ (B : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ) (l : (Fin g → ℂ) →ᵃ[ℝ] ℝ), ∀ z, q z = B z z + l z
def w292380 {g : ℕ} (q : (Fin g → ℂ) → ℝ) (v : Fin g → ℂ) : ℝ := q v + q (-v) + q (Complex.I • v) + q (-(Complex.I • v)) - 4 * q 0
section hom
variable {M D : ℕ} {θ : w201436 ℂ M D} {B : Set (Fin (M + 1) → ℂ)} (H : v178736 θ B)
def w502884 : Submodule ℤ (Fin H.g → ℂ) := .span ℤ (Set.range H.basis)
def w005177 (q : (Fin H.g → ℂ) → ℝ) (κ : (Fin H.g → ℂ) → Fin H.t → ℝ) : Prop := w483981 q ∧ (∀ j, w483981 (κ · j)) ∧ (∀ z, κ (H.φ z) = (D : ℝ) • κ z) ∧
  (∀ z u, IsGreatest {x | ∃ i, H.ϑ i z ≠ 0 ∧ x = ∑ j, H.χ i j * ((u j).re - κ z j)} (w779923 θ.F D (H.Φ (z, u)) - q z)) ∧
  (∀ i, H.ϑ i ≠ 0 → ∀ v, 0 ≤ w292380 (fun z => q z - ∑ j, H.χ i j * κ z j) v) ∧ (∀ v, w292380 q (H.φ v) = D * w292380 q v) ∧
  (∀ v ≠ 0, ∃ i, H.ϑ i ≠ 0 ∧ 0 < w292380 (fun z => q z - ∑ j, H.χ i j * κ z j) v) ∧
  ∀ z (w : Fin H.t → ℝ), w ≠ 0 → ∀ i, H.ϑ i ≠ 0 → ∃ i', H.ϑ i' z ≠ 0 ∧ ∑ j, H.χ i j * w j ≤ ∑ j, H.χ i' j * w j ∧ ∃ i'', H.ϑ i'' z ≠ 0 ∧ ∑ j, H.χ i'' j * w j < ∑ j, H.χ i' j * w j
def w085426 (z : Fin H.g → ℂ) : Fin (M + 1) → ℂ := fun i => if H.χ i = 0 then H.ϑ i z else 0
def w301269 (o : Fin H.g → ℂ) : Set (Fin 3 → Fin (M + 1) → ℂ) := {x | ∃ (z z' : _) (c : Fin 3 → ℂ), x = ![c 0 • w085426 H z, c 1 • w085426 H z', c 2 • w085426 H (z - z' + o)]}
def Std : Prop := (∀ i j, 0 ≤ H.χ i j) ∧ (∀ z, w085426 H z ≠ 0 ∧ (∀ z' (c : ℂ), w085426 H z' = c • w085426 H z → z' - z ∈ w502884 H) ∧ ∀ j, ∃ i, H.χ i = Pi.single j 1 ∧ H.ϑ i z ≠ 0) ∧
  (∀ q κ, w005177 H q κ → ∀ z, κ (Complex.I • z) = κ z) ∧ (∀ z v, v ≠ 0 → LinearIndependent ℂ ![w085426 H z, fderiv ℂ (w085426 H) z v]) 
def w534253 : Prop := ∀ τ : v298013, ∃ (θ' : w201436 ℂ M D) (H' : v178736 θ' ((τ ∘ ·) '' B)), θ'.F = w731930 τ θ.F ∧ Std H' ∧ ∀ i, H'.χ i = 0 ↔ H.χ i = 0
def w065886 (T : Set (Fin (M + 1) → ℂ)) : Set (Fin (M + 1) → ℂ) := {x | x ≠ 0 ∧ ∀ P, (∀ y ∈ T, ∀ c : ℂ, eval (c • y) P = 0) → eval x P = 0}
end hom
def w301972 (P : ∀ {M D : ℕ} {θ : w201436 ℂ M D} {B : Set (Fin (M + 1) → ℂ)}, v178736 θ B → Prop) : Prop :=
  ∀ M D (θ : w201436 ℂ M D) B (H : v178736 θ B), 2 ≤ D → P H
def w385834 {g : ℕ} (b : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ)) (β : Fin (2 * g) → (Fin g → ℂ) →ᵃ[ℂ] ℂ) : Set ((Fin g → ℂ) → ℂ) :=
  {η | Differentiable ℂ η ∧ ∀ l z, η (z + b l) = Complex.exp (β l z) * η z}
def w989145 : Prop := ∀ g b β, ∀ η ∈ w385834 (g := g) b β, η ≠ 0 → ∃ q, w483981 q ∧ (∀ l z, q (z + b l) = q z + (β l z).re) ∧ (∀ v, 0 ≤ w292380 q v) ∧
  ∀ v, w292380 q v = 0 → ∃ (a : (Fin g → ℂ) →ᵃ[ℂ] ℂ) (c : ℂ), ∀ η' ∈ w385834 b β, ∀ z (s : ℂ), η' (z + s • v) = Complex.exp (s * a z + c * s ^ 2) * η' z
def w453838 : Prop := ∀ g (b : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ)), ∃ c : ℝ, ∀ β, ∀ η ∈ w385834 b β, ∀ (q : (Fin g → ℂ) → ℝ) (K : ℝ) (m : ℕ), Continuous q →
  (∀ l z, q (z + b l) = q z + (β l z).re) → (∀ z, |q z| ≤ K * (1 + ‖z‖ ^ 2)) → c * K < m → η =O[𝓝 0] (‖·‖ ^ m) → η = 0
def w022348 : Prop := w301972 fun H => ∃ q κ, w005177 H q κ
def w771037 : Prop := w301972 fun H => ∀ p₀ (L : Submodule ℂ ((Fin H.g → ℂ) × (Fin H.t → ℂ))), w667230 (w065886 ((H.Φ <| p₀ + ·) '' L)) ∧ Module.finrank ℂ L + 1 ≤ dim (w065886 ((H.Φ <| p₀ + ·) '' L))
def w384224 : Prop := w301972 fun {_ _ θ _} H => ∃ α : (Fin H.g → ℂ) → Fin H.t → ℂ, (∀ j, w483981 (fun z => (α z j).re) ∧ w483981 fun z => (α z j).im) ∧ α 0 = 0 ∧
  (∀ l ∈ w502884 H, ∃ a : (Fin H.g → ℂ) →ₗ[ℂ] Fin H.t → ℂ, (∀ z u, ∃ c : ℂ, H.Φ (z + l, u + a z + α l) = c • H.Φ (z, u)) ∧
    (∀ j, IsOfFinOrder (Complex.exp ((α l - α (-l)) j))) ∧ ∀ l' ∈ w502884 H, ∀ j, IsOfFinOrder (Complex.exp ((α (l + l') - α l - α l' - a l') j))) ∧
  ∀ z u, H.Φ (z, u) ∈ θ.w946676 ↔ (∃ n : ℕ, 0 < n ∧ n • z ∈ w502884 H) ∧ ∀ j, IsOfFinOrder (Complex.exp (u j - α z j))
def w275580 : Prop := ∀ g (b : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ)) (L : Submodule ℝ (Fin g → ℂ)), let Λ := Submodule.span ℤ (Set.range b)
  L ≤ .span ℝ ((L : Set _) ∩ Λ) ∨ ∃ L', L < L' ∧ (L' : Set (Fin g → ℂ)) ⊆ closure {x | ∃ v ∈ L, x - v ∈ Λ}
def w825489 : Prop := w301972 fun {_ _ θ _} H => ∀ S, H.v502029 S → w486858 θ.w946676 S
def w093517 : Prop := ∀ (A : w574571) (ι κ Ω : Type) [Fintype ι] [Fintype κ] [Field Ω] [Algebra ℂ Ω] (y : ι → Ω) (a b : κ → v921748 ι),
  (∀ k, aeval y (a k) ≠ 0 ∧ aeval y (b k) ≠ 0) → (∀ ε > 0, ∃ᶠ x in gen (w955610.w001567 ℂ y), ∀ k, A.h ![eval x (a k), eval x (b k)] < ε) →
    ∃ Λ : Submodule ℤ (κ → ℤ), w955610.v159054 ℂ (Set.range fun k => aeval y (a k) / aeval y (b k)) + Module.finrank ℤ Λ = Fintype.card κ ∧
      ∀ n ∈ Λ, IsOfFinOrder (∏ k, (aeval y (a k) / aeval y (b k)) ^ n k)
def w832119 : Prop := ∀ g n m (b : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ)) (ϑ : Fin n → (Fin g → ℂ) → Fin m → ℂ), (∀ i, Differentiable ℂ (ϑ i) ∧ (∀ z, ϑ i z ≠ 0) ∧
  ∀ l, ∃ β : (Fin g → ℂ) →ᵃ[ℂ] ℂ, ∀ z, ϑ i (z + b l) = Complex.exp (β z) • ϑ i z) → let E := {x : Fin n × Fin m → ℂ | ∃ (z : _) (c : Fin n → ℂ), ∀ i j, x (i, j) = c i * ϑ i z j}
  dim E ≤ g + n ∧ (dim E = g + n → v556251 Set.univ E)
def w982116 : Prop := w301972 fun {M D θ B} H => Std H → ∀ (τ : v298013) (θ' : w201436 ℂ M D) (H' : v178736 θ' ((τ ∘ ·) '' B)), θ'.F = w731930 τ θ.F → Std H' → (∀ i, H'.χ i = 0 ↔ H.χ i = 0) →
  ∃ o, w301269 H' o = (fun x i => τ ∘ x i) '' w301269 H 0
def w122920 : Prop := w301972 fun {_ _ _ B} H => Std H → ∀ x ∈ B, (∃ i, H.χ i = 0 ∧ x i ≠ 0) → (∀ j, ∃ i, H.χ i = Pi.single j 1 ∧ x i ≠ 0) → ∃ p, ∃ c : ℂ, x = c • H.Φ p
def w439036 : Prop := ∀ (A : w574571) (κ κ' : Type) [Fintype κ] [Fintype κ'] (J : Ideal (v921748 (κ ⊕ κ'))) (J' : Ideal (v921748 κ)),
  (∀ x y (c c' : ℂ), Sum.elim x y ∈ w142202 J → Sum.elim (c • x) (c' • y) ∈ w142202 J) → (∀ x ∉ w142202 J', ∀ k, {y | Sum.elim x y ∈ w142202 J ∧ y k = 1}.Finite) →
    ∃ c : ℝ, ∀ x ∉ w142202 J', ∀ y, x ≠ 0 → y ≠ 0 → Sum.elim x y ∈ w142202 J → A.h y ≤ c * A.h x + c
def v805736 : Prop := w301972 fun {_ _ θ _} H => Std H → w534253 H → ∀ A V, w667230 V → V ⊆ w065886 (Set.range (w085426 H)) → w581559 A θ V → ∃ (z₀ : _) (n : ℕ) (L : Submodule ℂ _), 0 < n ∧ n • z₀ ∈ w502884 H ∧
  L.restrictScalars ℝ ≤ .span ℝ ((L : Set _) ∩ w502884 H) ∧ V = {x | ∃ v ∈ L, ∃ c : ℂ, c ≠ 0 ∧ x = c • w085426 H (z₀ + v)}
def w259524 : Prop := w301972 fun {M _ θ _} H => Std H → w534253 H → ∀ (A : w574571) (Ω : Type) [Field Ω] [Algebra ℂ Ω] (a : Fin (M + 1) → Ω) (c : Ω), a ≠ 0 → c ≠ 0 →
  (∀ P, (∀ x ∈ w065886 (Set.range (w085426 H)), eval x P = 0) → aeval a P = 0) → w851393 (w955610.v343061 a) {c} →
  (∀ ε > 0, ∃ᶠ x in gen (w955610.w001567 ℂ fun o : Option (Fin (M + 1)) => o.elim c a), v674267 A (v990159 θ) (x ∘ some) < ε ∧ A.h ![1, x none] < ε) → IsOfFinOrder c
def w902096 : Prop := w301972 fun {_ _ θ B} H => Std H → w534253 H → ∀ A S, w667230 S → S ⊆ B → (∃ p, H.Φ p ∈ S) → w581559 A θ S → H.v502029 S ∧
  ∃ (p₀ : _) (L : Submodule ℂ ((Fin H.g → ℂ) × (Fin H.t → ℂ))), dim S = Module.finrank ℂ L + 1 ∧ ∀ p, H.Φ p ∈ S ↔ ∃ v ∈ L, ∃ l ∈ w502884 H,
    ∃ a : (Fin H.g → ℂ) →ᵃ[ℂ] Fin H.t → ℂ, (∀ z u, ∃ c : ℂ, H.Φ (z + l, u + a z) = c • H.Φ (z, u)) ∧ p = p₀ + v + (l, a (p₀ + v).1)

end w957154.A
