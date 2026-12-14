import P.M64548

noncomputable section
namespace w810138
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def toC (A : v460876 g ℝ) : v460876 g ℂ := A.map ofReal
def v015092 (𝔩 : Lie g) : Submodule ℂ (v460876 g ℂ) := Submodule.span ℂ ((fun A => toC (toR A)) '' (𝔩 : Set (v460876 g ℚ)))
def w814766 (τ : w300491 g) : v460876 g ℝ := -(J (Fin g) ℝ * w040329 τ)
def w199037 (τ : w300491 g) : w300491 g := τ.map (starRingEnd ℂ)
def co (τ₀ τ : w300491 g) : w300491 g := (τ - w199037 τ₀)⁻¹ - (τ₀ - w199037 τ₀)⁻¹
def w840275 (τ₀ s : w300491 g) : w300491 g := w199037 τ₀ + ((τ₀ - w199037 τ₀)⁻¹ + s)⁻¹
def w596062 (τ₀ s : w300491 g) : v460876 g ℂ := w073643 (w199037 τ₀) * s * w805591 (w199037 τ₀)
def w237774 (τ₀ s : w300491 g) : v460876 g ℝ := (w596062 τ₀ s).map fun z => 2 * z.re
open scoped ComplexOrder in
def w739387 (τ₀ : w300491 g) : Set (w300491 g) := {s | s.IsSymm ∧
  ((1 / 4 : ℂ) • ((τ₀.map im)⁻¹).map ofReal - sᴴ * (τ₀.map im).map ofReal * s).PosDef}
def slice (𝔩 : Lie g) (τ₀ : w300491 g) : Submodule ℂ (w300491 g) := Submodule.span ℂ {s | s.IsSymm ∧ w596062 τ₀ s ∈ v015092 𝔩}
def v547096 (𝔩 : Lie g) (N : ℕ) (v : w662671 g ℤ) : Prop := 0 < N ∧
  ∀ A : v460876 g ℤ, v886128 (v987712 v A) ∈ 𝔩 ∧ ∀ Y ∈ 𝔩, (((N : ℚ) • v886128 A - v886128 (v987712 v A)) * Y).trace = 0
def w773707 (α : v460876 g ℚ) (𝔩 w431854 : Lie g) : Prop := ∀ A, A ∈ 𝔩 ↔ α * A * α⁻¹ ∈ w431854
def v509967 (S : Matrix (Fin g) (Fin g) ℝ) : v460876 g ℝ := fromBlocks 0 S 0 0

def v804937 : Prop := ∀ g, (∀ τ ∈ w499241 g, w040329 τ * w040329 τ = -1 ∧ w238469 (w040329 τ) ∧ (w814766 τ).PosDef ∧ (w814766 τ).det = 1 ∧
  ∀ A, w408147 τ A ↔ A = w040329 τ) ∧ Set.InjOn w040329 (w499241 g) ∧ ContinuousOn w040329 (w499241 g) ∧ (w499241 g).Nonempty
def v972529 : Prop := ∀ g, (∀ (γ : v460876 g ℤ) τ, v089970 γ τ = w913766 (v886128 γ) τ) ∧
  (∀ γ : w467740 g, v886128 γ.1 ∈ symplecticGroup (Fin g) ℚ ∧ ∀ τ ∈ w499241 g, (den γ.1 τ).det ≠ 0 ∧
    ∀ δ : w467740 g, den (δ * γ).1 τ = den δ.1 (v089970 γ.1 τ) * den γ.1 τ) ∧
  (∀ τ : w300491 g, w913766 1 τ = τ ∧ w913766 (-1) τ = τ) ∧
  ∀ α ∈ symplecticGroup (Fin g) ℚ, ContinuousOn (w913766 α) (w499241 g) ∧ ∀ τ ∈ w499241 g, w913766 α τ ∈ w499241 g ∧
    w040329 (w913766 α τ) = toR α * w040329 τ * (toR α)⁻¹ ∧
    ∀ β ∈ symplecticGroup (Fin g) ℚ, w913766 (β * α) τ = w913766 β (w913766 α τ)
def w556393 : Prop := ∀ g, (∀ U : Submodule ℚ (v460876 g ℚ), Module.finrank ℝ (w600514 (U : Set (v460876 g ℚ))) = Module.finrank ℚ U ∧
    ∃ T : Finset (v460876 g ℚ), ∀ A, A ∈ U ↔ ∀ B ∈ T, (B * A).trace = 0) ∧
  (∀ (T : Set (v460876 g ℚ)) (Y : v460876 g ℝ), Y ∈ w600514 {A | ∀ B ∈ T, (B * A).trace = 0} ↔
    ∀ B ∈ T, (toR B * Y).trace = 0) ∧
  ∀ (𝔩 : Lie g), (∀ Y Z : v460876 g ℝ, toC Y + I • toC Z ∈ v015092 𝔩 ↔ Y ∈ w398963 𝔩 ∧ Z ∈ w398963 𝔩) ∧
    (∀ A, toR A ∈ w398963 𝔩 ↔ A ∈ 𝔩) ∧ (∀ Y ∈ w398963 𝔩, ∀ Z ∈ w398963 𝔩, Y * Z - Z * Y ∈ w398963 𝔩) ∧
    w398963 𝔩 ≤ (w398963 𝔩).topologicalClosure ∧ (w398963 𝔩 : Set (v460876 g ℝ)) ⊆ closure (toR '' (𝔩 : Set (v460876 g ℚ)))
def w129794 : Prop := ∀ g, (∀ 𝒮 : Set (Lie g), w398963 (sInf 𝒮) = ⨅ 𝔥 ∈ 𝒮, w398963 𝔥) ∧
  (∃ 𝔰 : Lie g, (∀ A, A ∈ 𝔰 ↔ w238469 A) ∧ ∀ Y, Y ∈ w398963 𝔰 ↔ w238469 Y) ∧
  (∀ (𝔩 : Lie g) Y, Y ∈ w398963 𝔩.normalizer ↔ ∀ A ∈ 𝔩, Y * toR A - toR A * Y ∈ w398963 𝔩) ∧
  (∀ T : Set (v460876 g ℚ), ∃ 𝔷 : Lie g, (∀ A, A ∈ 𝔷 ↔ ∀ B ∈ T, A * B = B * A) ∧
    ∀ Y, Y ∈ w398963 𝔷 ↔ ∀ B ∈ T, Y * toR B = toR B * Y) ∧
  ∀ τ ∈ w499241 g, w668408 (v804134 τ) τ ∧ ∀ 𝔥, w040329 τ ∈ w398963 𝔥 → v804134 τ ≤ 𝔥
def w311857 : Prop := ∀ g (𝔩 : Lie g) τ, w496948 𝔩 τ → (∀ Y ∈ w398963 𝔩, w040329 τ * Y * w040329 τ ∈ w398963 𝔩) ∧
  (∀ Y ∈ w398963 𝔩, (∀ Z ∈ w398963 𝔩, (Y * Z).trace = 0) → Y = 0) ∧ (∃ N, v699124 (𝔩 : Set (v460876 g ℚ)) N) ∧
  (∀ N, v699124 (𝔩 : Set (v460876 g ℚ)) N ↔ ∃ v, v547096 𝔩 N v) ∧
  (∃ A ∈ w398963 𝔩, ∀ Y ∈ w398963 𝔩, (w040329 τ - A) * Y = Y * (w040329 τ - A) ∧ ((w040329 τ - A) * Y).trace = 0) ∧
  ∀ N v, v547096 𝔩 N v → let e := v987712 (v.map (Int.cast : ℤ → ℝ))
    (∀ Y, e Y ∈ w398963 𝔩) ∧ (∀ Y ∈ w398963 𝔩, e Y = (N : ℝ) • Y) ∧ (∀ Y Z, (e Y * Z).trace = (Y * e Z).trace) ∧
    ∀ Y, e (w040329 τ * Y - Y * w040329 τ) = w040329 τ * e Y - e Y * w040329 τ
def w939296 : Prop := ∀ g, ∀ τ₀ ∈ w499241 g, (∀ τ ∈ w499241 g, co τ₀ τ ∈ w739387 τ₀ ∧ w840275 τ₀ (co τ₀ τ) = τ) ∧
  (∀ s ∈ w739387 τ₀, w840275 τ₀ s ∈ w499241 g ∧ co τ₀ (w840275 τ₀ s) = s ∧ ((τ₀ - w199037 τ₀)⁻¹ + s).det ≠ 0) ∧
  co τ₀ τ₀ = 0 ∧ Convex ℝ (w739387 τ₀) ∧ (∃ O, IsOpen O ∧ w739387 τ₀ = O ∩ {s | s.IsSymm}) ∧
  ContinuousOn (co τ₀) (w499241 g) ∧ ContinuousOn (w840275 τ₀) (w739387 τ₀)
def w438664 : Prop := ∀ g, ∀ τ₀ ∈ w499241 g, (∀ s : w300491 g, s.IsSymm → w238469 (w237774 τ₀ s) ∧ w237774 τ₀ s ∈ v034485 τ₀) ∧
  (∀ Y ∈ v034485 τ₀, w238469 Y → ∃! s : w300491 g, s.IsSymm ∧ w237774 τ₀ s = Y) ∧
  (∀ s ∈ w739387 τ₀, w040329 (w840275 τ₀ s) * (1 + w237774 τ₀ s) = (1 + w237774 τ₀ s) * w040329 τ₀ ∧
    (w814766 τ₀ * (1 - w237774 τ₀ s * w237774 τ₀ s)).PosDef) ∧
  ∀ 𝔩 : Lie g, w496948 𝔩 τ₀ → (∀ s, s ∈ slice 𝔩 τ₀ ↔ s.IsSymm ∧ w237774 τ₀ s ∈ w398963 𝔩) ∧
    (∀ s, s ∈ slice 𝔩 τ₀ ↔ s.IsSymm ∧ w596062 τ₀ s ∈ v015092 𝔩) ∧
    Module.finrank ℂ (slice 𝔩 τ₀) = w457948 𝔩 τ₀ ∧ Module.finrank ℝ ↥(w398963 𝔩 ⊓ v034485 τ₀) = 2 * w457948 𝔩 τ₀
def w977993 : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (Q Y : Matrix κ κ ℝ), Q.PosDef → (Q * Y).IsSymm →
  (Q * (1 - Y * Y)).PosDef → ∃ q : Polynomial ℝ,
    Y = ((2 : ℝ) • Y * (1 - Y * Y)⁻¹) * Polynomial.aeval ((2 : ℝ) • Y * (1 - Y * Y)⁻¹) q
def w080348 : Prop := ∀ g (𝔩 : Lie g) τ₀, w496948 𝔩 τ₀ → ∀ τ ∈ w499241 g, τ ∈ v460018 𝔩 τ₀ ↔ co τ₀ τ ∈ slice 𝔩 τ₀
def w973823 : Prop := ∀ g (𝔩 : Lie g) τ₀, w496948 𝔩 τ₀ → τ₀ ∈ v460018 𝔩 τ₀ ∧
  (∀ τ ∈ v460018 𝔩 τ₀, w496948 𝔩 τ ∧ v460018 𝔩 τ = v460018 𝔩 τ₀ ∧ w457948 𝔩 τ = w457948 𝔩 τ₀) ∧
  (∀ τ ∈ w499241 g, τ ∈ closure (v460018 𝔩 τ₀) → τ ∈ v460018 𝔩 τ₀) ∧
  (∀ w431854, w496948 w431854 τ₀ → (v460018 𝔩 τ₀ ⊆ v460018 w431854 τ₀ ↔ w398963 𝔩 ⊓ v034485 τ₀ ≤ w398963 w431854) ∧
    (v460018 𝔩 τ₀ ⊆ v460018 w431854 τ₀ → w457948 𝔩 τ₀ ≤ w457948 w431854 τ₀ ∧ (w457948 w431854 τ₀ ≤ w457948 𝔩 τ₀ → v460018 𝔩 τ₀ = v460018 w431854 τ₀))) ∧
  ∀ (O : Set (w300491 g)) (𝒳 : Set (Set (w300491 g))), IsOpen O → τ₀ ∈ O → 𝒳.Finite →
    (∀ X ∈ 𝒳, ∃ w431854 τ', w496948 w431854 τ' ∧ X = v460018 w431854 τ') → O ∩ v460018 𝔩 τ₀ ⊆ ⋃₀ 𝒳 → ∃ X ∈ 𝒳, v460018 𝔩 τ₀ ⊆ X
def w814132 : Prop := ∀ g (𝔩 : Lie g) τ, (w496948 𝔩 τ → ∃ w368453 ≤ 𝔩, v970510 w368453 τ ∧ v460018 w368453 τ = v460018 𝔩 τ ∧ 𝔩 ≤ w368453.normalizer) ∧
  (v970510 𝔩 τ → (∀ τ₁ ∈ v460018 𝔩 τ, v970510 𝔩 τ₁) ∧
    (∀ A ∈ 𝔩, A ∈ Submodule.span ℚ {C | ∃ A ∈ 𝔩, ∃ B ∈ 𝔩, C = A * B - B * A}) ∧
    ∀ w431854 τ', w496948 w431854 τ' → v460018 𝔩 τ ⊆ v460018 w431854 τ' → 𝔩 ≤ w431854)
def w753698 : Prop := ∀ g (τ : w300491 g), (∀ 𝔥 : Lie g, τ ∈ v232593 𝔥 → ∃ w643958, w668408 w643958 τ ∧ v232593 w643958 = v232593 𝔥) ∧
  (∀ 𝔥 : Lie g, w668408 𝔥 τ → w496948 𝔥 τ ∧ v232593 𝔥 = v460018 𝔥 τ ∧ (∀ τ', τ' ∈ v232593 𝔥 ↔ w496948 𝔥 τ') ∧
    (∀ τ', τ' ∈ v232593 𝔥 ↔ w668408 𝔥 τ') ∧ sd τ ≤ w457948 𝔥 τ ∧ (w457948 𝔥 τ ≤ sd τ → slice 𝔥 τ = slice (v804134 τ) τ)) ∧
  (∀ 𝔩 : Lie g, w496948 𝔩 τ → ∃ 𝔥, w668408 𝔥 τ ∧ v460018 𝔩 τ ⊆ v232593 𝔥 ∧ v804134 τ ≤ 𝔥 ∧
    w457948 𝔥 τ + Module.finrank ℂ ↥(slice 𝔩 τ ⊓ slice (v804134 τ) τ) = sd τ + w457948 𝔩 τ) ∧
  (τ ∈ w499241 g → w496948 ⊥ τ ∧ v460018 ⊥ τ = {τ} ∧ ∃ 𝔰, w668408 𝔰 τ ∧ v232593 𝔰 = w499241 g ∧ w457948 𝔰 τ = g * (g + 1) / 2)
def w997614 : Prop := ∀ g, ∀ α ∈ symplecticGroup (Fin g) ℚ, (∀ 𝔩, ∃ w431854, w773707 α 𝔩 w431854) ∧
  (∀ τ ∈ w499241 g, w773707 α (v804134 τ) (v804134 (w913766 α τ)) ∧ sd (w913766 α τ) = sd τ ∧ (w296332 τ → w296332 (w913766 α τ))) ∧
  ∀ 𝔩 w431854, w773707 α 𝔩 w431854 → Module.finrank ℚ w431854 = Module.finrank ℚ 𝔩 ∧
    (∀ γ : w467740 g, α = v886128 γ.1 → ∀ N, v699124 (𝔩 : Set (v460876 g ℚ)) N → v699124 (w431854 : Set (v460876 g ℚ)) N) ∧
    ∀ τ ∈ w499241 g, (w496948 𝔩 τ → w496948 w431854 (w913766 α τ)) ∧ (v970510 𝔩 τ → v970510 w431854 (w913766 α τ)) ∧
      (w668408 𝔩 τ → w668408 w431854 (w913766 α τ)) ∧ w913766 α '' v460018 𝔩 τ = v460018 w431854 (w913766 α τ) ∧ w457948 w431854 (w913766 α τ) = w457948 𝔩 τ
def w502810 : Prop := ∀ g (𝔩 : Lie g) N v τ₀, w496948 𝔩 τ₀ → v547096 𝔩 N v → ∀ τ ∈ w499241 g,
  (w746031 (v.map (Int.cast : ℤ → ℂ)) τ ↔ w496948 𝔩 τ)
def w406144 : Prop := ∀ g (𝔩 : Lie g) τ (S : Matrix (Fin g) (Fin g) ℝ), w496948 𝔩 τ → v509967 S ∈ w398963 𝔩 →
  ∀ z : ℂ, τ + z • S.map ofReal ∈ w499241 g → τ + z • S.map ofReal ∈ v460018 𝔩 τ
def w406020 : Prop := ∀ g (𝔥 : Lie g) τ, w668408 𝔥 τ → τ ∈ closure {x ∈ v232593 𝔥 | w296332 x}
def w467448 : Prop := ∀ g, {τ : w300491 g | w296332 τ}.Countable ∧ ∀ τ : w300491 g, w296332 τ → sd τ = 0

end w810138
