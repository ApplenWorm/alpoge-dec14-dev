import Mathlib

set_option autoImplicit false
noncomputable section
namespace w848704
open MvPolynomial Filter Topology

section w395860
variable {k : Type} [Field k] {ι : Type}

def v556251 (U Z : Set (ι → k)) : Prop := ∃ T : Set (MvPolynomial ι k), Z = {x ∈ U | ∀ A ∈ T, eval x A = 0}
def w508020 (U Z : Set (ι → k)) : Prop :=
  v556251 U Z ∧ Z.Nonempty ∧ ∀ A B : MvPolynomial ι k, (∀ x ∈ Z, eval x (A * B) = 0) →
    (∀ x ∈ Z, eval x A = 0) ∨ ∀ x ∈ Z, eval x B = 0
def w486858 (P Z : Set (ι → k)) : Prop :=
  ∀ A : MvPolynomial ι k, (∀ x ∈ P ∩ Z, eval x A = 0) → ∀ x ∈ Z, eval x A = 0
def dim (Z : Set (ι → k)) : ℕ :=
  sSup {n | ∃ c : Fin n → ι, ∀ A : MvPolynomial (Fin n) k, (∀ x ∈ Z, eval (x ∘ c) A = 0) → A = 0}
end w395860

structure w201436 (k : Type) [Field k] (N d : ℕ) where
  F : Fin (N + 1) → MvPolynomial (Fin (N + 1)) k
  homogeneous : ∀ i, (F i).IsHomogeneous d
  w721993 : ∀ y : Fin (N + 1) → k, (∀ i, eval y (F i) = 0) → y = 0

section dyn
variable {k : Type} [Field k] {N M d e : ℕ}

def w201436.v987712 (f : w201436 k N d) (x : Fin (N + 1) → k) : Fin (N + 1) → k := fun i => eval x (f.F i)
def w667230 (Y : Set (Fin (N + 1) → k)) : Prop := w508020 {x | x ≠ 0} Y ∧ ∀ x ∈ Y, ∀ c : k, c ≠ 0 → c • x ∈ Y
def w201436.w946676 (f : w201436 k N d) : Set (Fin (N + 1) → k) :=
  {x | ∃ a b : ℕ, a < b ∧ ∃ c : k, f.v987712^[b] x = c • f.v987712^[a] x}
def w140197 (k : Type) [Field k] (N M : ℕ) : Set (Fin (N + 1) ⊕ Fin (M + 1) → k) :=
  {p | p ∘ Sum.inl ≠ 0 ∧ p ∘ Sum.inr ≠ 0}
def w052667 (Γ : Set (Fin (N + 1) ⊕ Fin (M + 1) → k)) : Prop :=
  w508020 (w140197 k N M) Γ ∧ ∀ p ∈ Γ, ∀ a b : k, a ≠ 0 → b ≠ 0 → Sum.elim (a • (p ∘ Sum.inl)) (b • (p ∘ Sum.inr)) ∈ Γ
end dyn

structure v178736 {M D : ℕ} (θ : w201436 ℂ M D) (B : Set (Fin (M + 1) → ℂ)) where
  g : ℕ
  t : ℕ
  basis : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ)
  ϑ : Fin (M + 1) → (Fin g → ℂ) → ℂ
  χ : Fin (M + 1) → Fin t → ℤ
  φ : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ)
  Φ : (Fin g → ℂ) × (Fin t → ℂ) → Fin (M + 1) → ℂ
  w112260 : ∀ i, Differentiable ℂ (ϑ i)
  shape : ∀ z u i, Φ (z, u) i = ϑ i z * Complex.exp (∑ j, (χ i j : ℂ) * u j)
  period : ∀ l, ∃ (a : (Fin g → ℂ) →ᵃ[ℂ] (Fin t → ℂ)) (b : (Fin g → ℂ) →ᵃ[ℂ] ℂ),
    ∀ z u, Φ (z + basis l, u + a z) = Complex.exp (b z) • Φ (z, u)
  w284710 : ∀ l, φ (basis l) ∈ Submodule.span ℤ (Set.range basis)
  lift : ∀ z u, ∃ c : ℂ, θ.v987712 (Φ (z, u)) = c • Φ (φ z, (D : ℂ) • u)
  w023062 : w667230 B
  mem : ∀ p, Φ p ∈ B
  dense : w486858 {x | ∃ p, ∃ c : ℂ, x = c • Φ p} B
  dim_eq : dim B = g + t + 1

def v178736.v502029 {M D : ℕ} {θ : w201436 ℂ M D} {B : Set (Fin (M + 1) → ℂ)} (H : v178736 θ B)
    (S : Set (Fin (M + 1) → ℂ)) : Prop :=
  ∃ (p₀ : (Fin H.g → ℂ) × (Fin H.t → ℂ)) (L : Submodule ℂ ((Fin H.g → ℂ) × (Fin H.t → ℂ))),
    H.Φ p₀ ∈ θ.w946676 ∧ w667230 S ∧ (∀ v ∈ L, H.Φ (p₀ + v) ∈ S) ∧
    w486858 {x | ∃ v ∈ L, ∃ c : ℂ, x = c • H.Φ (p₀ + v)} S ∧ dim S = Module.finrank ℂ L + 1

def w527364 {N d : ℕ} (f : w201436 ℂ N d) (Y : Set (Fin (N + 1) → ℂ)) : Prop :=
  ∃ (n j M : ℕ) (θ : w201436 ℂ M (d ^ j)) (B S : Set (Fin (M + 1) → ℂ)) (H : v178736 θ B)
    (Γ Z : Set (Fin (N + 1) ⊕ Fin (M + 1) → ℂ)),
    1 ≤ j ∧ H.v502029 S ∧ w052667 Γ ∧
    (∀ p ∈ Γ, Sum.elim (f.v987712^[j] (p ∘ Sum.inl)) (θ.v987712 (p ∘ Sum.inr)) ∈ Γ) ∧
    (· ∘ Sum.inr) '' Γ = B ∧ dim Γ = dim ((· ∘ Sum.inl) '' Γ) + 1 ∧
    Maximal (fun Z' => w052667 Z' ∧ Z' ⊆ Γ ∧ ∀ p ∈ Z', p ∘ Sum.inr ∈ S) Z ∧
    (· ∘ Sum.inr) '' Z = S ∧ (· ∘ Sum.inl) '' Z = f.v987712^[n] '' Y ∧ dim Z = dim Y + 1

def w680455 (C : ℕ → ℕ → Prop) : Prop :=
  ∀ (N d : ℕ) (f : w201436 ℂ N d), 2 ≤ d → ∀ Y, w667230 Y → C N (dim Y) → (w486858 f.w946676 Y ↔ w527364 f Y)

abbrev w687479 : Type := AlgebraicClosure ℚ

def w930994 {ι : Type} (x : ι → w687479) : IntermediateField ℚ w687479 := IntermediateField.adjoin ℚ (Set.range x)
instance {ι : Type} [Finite ι] (x : ι → w687479) : FiniteDimensional ℚ (w930994 x) :=
  IntermediateField.finiteDimensional_adjoin fun y _ => ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic y).isIntegral
instance {ι : Type} [Finite ι] (x : ι → w687479) : NumberField (w930994 x) := ⟨⟩
def v319926 {ι : Type} [Finite ι] (x : ι → w687479) : ℝ :=
  Height.logHeight (fun i => (⟨x i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : w930994 x)) /
    (Module.finrank ℚ (w930994 x) : ℝ)
def w201436.small {N d : ℕ} (f : w201436 w687479 N d) (ε : ℝ) : Set (Fin (N + 1) → w687479) :=
  {x | ∃ h < ε, Tendsto (fun n : ℕ => v319926 (f.v987712^[n] x) / (d : ℝ) ^ n) atTop (𝓝 h)}

def w881070 (C : ℕ → ℕ → Prop) : Prop :=
  ∀ (N d : ℕ) (f : w201436 w687479 N d), 2 ≤ d → ∀ Y, w667230 Y → C N (dim Y) →
    ((∀ ε > 0, w486858 (f.small ε) Y) ↔ w486858 f.w946676 Y)

def w828744 : Prop := w680455 fun _ _ => True
def w691679 : Prop := w881070 fun _ _ => True
def w085397 : Prop := w680455 (fun N m => m = N) ∧ w881070 fun N m => m = N

end w848704
