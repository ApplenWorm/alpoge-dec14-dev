import P.M74127
import P.M94773

set_option autoImplicit false
noncomputable section
namespace w810138.w645496
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

abbrev w870640 := IntermediateField ℚ ℂ
abbrev v512875 (𝔩 : Lie g) : Set (v460876 g ℚ) := (𝔩 : Set (v460876 g ℚ))
def w309952 (τ : w300491 g) (y : w613553 g → ℝ) : ℂ :=
  ∑' n : Fin g → ℤ, let a : Fin g → ℂ := fun j => -(y (.inr j) : ℂ)
    let u : Fin g → ℂ := fun j => n j + a j
    let b : Fin g → ℂ := fun j => (y (.inl j) : ℂ)
    ex (u ⬝ᵥ τ *ᵥ u / 2 + u ⬝ᵥ b - a ⬝ᵥ b / 2)
def w231743 (M : ℕ) (k : w870640) (τ : w300491 g) : Prop := τ ∈ w499241 g ∧ FiniteDimensional ℚ k ∧
  ex (1 / (8 * M ^ 2)) ∈ k ∧ ∀ c₀ c, v455516 M c₀ τ c ∈ k
def v489348 (M : ℕ) (k : w870640) (τ : w300491 g) (η : ℝ) : Prop := 0 ≤ η ∧ ∃ s : ℂ, s ≠ 0 ∧ ∀ i,
  s * w814753 M τ i ∈ k ∧ IsIntegral ℤ (s * w814753 M τ i) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (s * w814753 M τ i)‖ ≤ Real.exp η
def v050344 (k : w870640) (σ : ℂ ≃+* ℂ) : Prop := ∀ a ∈ k, σ a = a
def w033072 (𝔥 : Lie g) (τ : w300491 g) : Prop := w668408 𝔥 τ ∧ ∀ A ∈ 𝔥, ∀ B ∈ 𝔥, A * B - B * A ∈ v804134 τ
def w632472 (τ : w300491 g) (N : ℕ) : Prop := ∃ 𝔥, w033072 𝔥 τ ∧ v699124 (v512875 𝔥) N
def v212767 (𝔩 : Lie g) (τ : w300491 g) : Prop := v970510 𝔩 τ ∧ 𝔩 ≤ v804134 τ ∧ v460018 𝔩 τ = v460018 (v804134 τ) τ
def w290982 (𝔫 : Lie g) (t : v460876 g ℤ) (τ : w300491 g) : Prop := v886128 t ∈ 𝔫 ∧
  ∀ A ∈ 𝔫, A * v886128 t = v886128 t * A → w040329 τ * toR A = toR A * w040329 τ

def v116446 : Prop := ∀ g, w143928 fun M => ∃ c : ℕ, ∀ (τ : w300491 g) k η, w231743 M k τ → v489348 M k τ η →
  ∃ N, w632472 τ N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def w927362 : Prop := ∀ g, w143928 fun M => ∃ c : ℕ, ∀ (τ : w300491 g) k 𝔫 X, w231743 M k τ → v970510 𝔫 τ → 𝔫 ≤ v804134 τ → 𝔫 ≠ ⊥ →
  v699124 (v512875 𝔫) X → ∃ (τ₁ : w300491 g) (k₁ : w870640), w231743 M k₁ τ₁ ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * (X + 2) ^ c ∧
    Module.finrank ℚ (v804134 τ₁) < Module.finrank ℚ (v804134 τ) ∧ ∀ N₁, w632472 τ₁ N₁ → ∃ N, w632472 τ N ∧ N ≤ (X + N₁ + 2) ^ c
def w527224 : Prop := ∀ g, w143928 fun M => ∃ c : ℕ, ∀ (τ : w300491 g) k N, w231743 M k τ → w632472 τ N →
  v489348 M k τ ((Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c) ∨ ∃ (𝔫 : Lie g) (X : ℕ), 𝔫 ≠ ⊥ ∧
    w230523.v940485 (v512875 𝔫) ∧ 𝔫 ≤ v804134 τ ∧ w496948 𝔫 τ ∧ v699124 (v512875 𝔫) X ∧
      (X : ℝ) ≤ (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c

def v634011 : Prop := ∀ g, ∀ τ ∈ w499241 g, w230523.w750543 (-J (Fin g) ℤ) (-w040329 τ) (w309952 τ)
def w514288 : Prop := ∀ g, w230523.Std (-J (Fin g) ℤ) ∧ ∀ τ ∈ w499241 g, w230523.w385834 (-J (Fin g) ℤ) (-w040329 τ) (w309952 τ) ∧
  ∀ y : w613553 g → ℚ, w309952 τ (fun i => (y i : ℝ)) = w456816 τ y
def v601280 : Prop := ∀ g, ∀ τ ∈ w499241 g, w230523.w971331 g (-J (Fin g) ℤ) (w309952 τ)
def w979360 : Prop := ∀ g, w143928 fun M => ∀ (τ : w300491 g) k σ, w231743 M k τ → v050344 k σ →
  ∃ u, w180751 σ τ τ u ∧ (w217070 4 (u 4) 1 ∨ w217070 4 (u 4) (-1))
def v511044 : Prop := ∀ g σ (τ : w300491 g) u, w180751 σ τ τ u → (w217070 4 (u 4) 1 ∨ w217070 4 (u 4) (-1)) →
  ∀ N : ℕ, 0 < N → w230523.w404323 (-w040329 τ) N (u N)
def w792351 : Prop := ∀ g σ (τ : w300491 g) u (N : ℕ), w180751 σ τ τ u → 0 < N →
  w230523.v874542 (-J (Fin g) ℤ) (w309952 τ) N σ (u (2 * N ^ 2)) ∧ ∀ 𝔩, v212767 𝔩 τ → w230523.w264209 (v512875 𝔩) N (u N)
def w172155 : Prop := ∀ g (γ : w467740 g) (τ : w300491 g), (∀ N, w632472 τ N → w632472 (v089970 γ.1 τ) N) ∧ ∀ M c 𝒯 k, Base g M c 𝒯 → 0 < M →
  w231743 M k τ → w231743 M k (v089970 γ.1 τ) ∧ ∀ η, v489348 M k τ η → v489348 M k (v089970 γ.1 τ) η
def w557516 : Prop := ∀ g M c 𝒯, Base g M c 𝒯 → 0 < c → ∃ C : ℝ, ∀ (τ : w300491 g) k η, v354052 c τ → w231743 M k τ →
  v489348 M k τ η → ∀ i j, |w040329 τ i j| ≤ C * ((Module.finrank ℚ k + 1) * η + 1)
def w167404 : Prop := ∀ g (c : ℝ), 0 < c → ∃ κ : ℕ, ∀ (𝔩 : Lie g) τ, w496948 𝔩 τ →
  (∀ N, v354052 c τ → v699124 (v512875 𝔩) N → w230523.v721114 (v512875 𝔩) ((N + 2) ^ κ)) ∧
  ∀ X : ℝ, 0 ≤ X → w230523.v721114 (v512875 𝔩) X → ∃ N : ℕ, v699124 (v512875 𝔩) N ∧ (N : ℝ) ≤ (X + 2) ^ κ
def w914779 : Prop := ∀ g, ∀ τ ∈ w499241 g, (∃ N, w632472 τ N) ∧ (∀ 𝔥, w033072 𝔥 τ → w457948 𝔥 τ = sd τ) ∧ (∃ 𝔩, v212767 𝔩 τ) ∧
  (∀ 𝔩, v212767 𝔩 τ → ∀ A ∈ v804134 τ, ∃ B ∈ 𝔩, w040329 τ * toR (A - B) = toR (A - B) * w040329 τ) ∧
  ∀ 𝔫 : Lie g, w230523.v940485 (v512875 𝔫) → 𝔫 ≤ v804134 τ → w496948 𝔫 τ → v970510 𝔫 τ
def w772326 : Prop := ∀ g (c : ℝ), 0 < c → ∃ κ : ℕ, ∀ (𝔩 : Lie g) τ (N : ℕ) (X : ℝ), v354052 c τ → v212767 𝔩 τ →
  v699124 (v512875 𝔩) N → N ≤ X → w230523.v721114 (w230523.w707904 (-w040329 τ)) X → ∃ N', w632472 τ N' ∧ (N' : ℝ) ≤ (X + 2) ^ κ
def w860021 : Prop := w006228 → w883958 → v972529 → w311857 → w814132 → w514288 → v601280 → w230523.w109557 → w230523.w033410 → w230523.w248003 →
  w979360 → v511044 → w792351 → w172155 → w557516 → w914779 → w772326 → v116446

def v999912 : Prop := ∀ g (𝔫 : Lie g) τ (X : ℕ) (t : v460876 g ℤ), w496948 𝔫 τ → 0 < X → v886128 t ∈ 𝔫 →
  (∀ Y ∈ 𝔫, (((X : ℚ) • v886128 (J (Fin g) ℤ) - v886128 t) * Y).trace = 0) → ∃ τ₁ ∈ v460018 𝔫 τ, w290982 𝔫 t τ₁
def v575289 : Prop := ∀ g (u u' : ℕ → v460876 g ℤ) (𝔩 w431854 : Lie g), (∀ N, 0 < N → w217070 N (u' N * u N) 1) →
  v743419 u (v512875 𝔩) (v512875 w431854) → Module.finrank ℚ w431854 = Module.finrank ℚ 𝔩 →
  v743419 u' (v512875 w431854) (v512875 𝔩) ∧ ∀ X D, v699124 (v512875 𝔩) X → v699124 (v512875 w431854) D → v699124 (v512875 w431854) X
def w074002 : Prop := ∀ g σ (τ τ₁ : w300491 g) u 𝔫 t X, w180751 σ τ τ u → v970510 𝔫 τ → v699124 (v512875 𝔫) X → τ₁ ∈ v460018 𝔫 τ →
  w290982 𝔫 t τ₁ → ∃ w557982 t' τ₁' u₁, v970510 w557982 τ ∧ v699124 (v512875 w557982) X ∧ τ₁' ∈ v460018 w557982 τ ∧ w180751 σ τ₁ τ₁' u₁ ∧
    w290982 w557982 t' τ₁' ∧ (t' * t').trace = (t * t).trace
def w574342 : Prop := ∀ g (c : ℝ), 0 < c → ∃ C : ℝ, ∀ (𝔫 𝔷 : Lie g) τ τ' (γ : w467740 g) D v, v354052 c τ → w496948 𝔫 τ →
  w496948 𝔷 τ → (∀ A ∈ 𝔫, ∀ B ∈ 𝔷, A * B = B * A) → τ' ∈ v460018 𝔫 τ → v354052 c (v089970 γ.1 τ') → v547096 𝔷 D v →
  ∀ a b i j, |((γ.1 * v987712 v (single a b 1) * γ⁻¹.1) i j : ℝ)| ≤ C * D ^ 2
def w617873 : Prop := ∀ g (𝔫 : Lie g) t τ₁ τ₂, w496948 𝔫 τ₁ → τ₂ ∈ v460018 𝔫 τ₁ → w290982 𝔫 t τ₁ → w290982 𝔫 t τ₂ → τ₂ = τ₁
def w561525 : Prop := ∀ g (c : ℝ), 0 < c → ∃ κ : ℕ, ∀ (τ : w300491 g) (X Y : ℕ), v354052 c τ → ∃ S : Finset (w300491 g),
  S.card ≤ (X + Y + 2) ^ κ ∧ ∀ 𝔫 t τ' (γ : w467740 g), v970510 𝔫 τ → v699124 (v512875 𝔫) X → τ' ∈ v460018 𝔫 τ → w290982 𝔫 t τ' →
    |(t * t).trace| ≤ Y → v354052 c (v089970 γ.1 τ') → v089970 γ.1 τ' ∈ S
def w276988 : Prop := ∀ g M c 𝒯, Base g M c 𝒯 → 0 < M → ∃ C : ℕ, ∀ (τ : w300491 g) (k : w870640) (S : Finset (w300491 g)),
  FiniteDimensional ℚ k → ex (1 / (8 * M ^ 2)) ∈ k →
  (∀ σ, v050344 k σ → ∃ (τ' : w300491 g) (u : _) (γ : w467740 g), w180751 σ τ τ' u ∧ v089970 γ.1 τ' ∈ S) →
  ∃ k₁, w231743 M k₁ τ ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * (C * S.card)
def v206540 : Prop := ∀ g (𝔫 : Lie g) t τ τ₁, v970510 𝔫 τ → 𝔫 ≤ v804134 τ → 𝔫 ≠ ⊥ → τ₁ ∈ v460018 𝔫 τ → w290982 𝔫 t τ₁ → v804134 τ₁ < v804134 τ
def w811975 : Prop := ∀ g, ∃ κ : ℕ, ∀ (𝔫 : Lie g) τ τ₁ X N₁, w496948 𝔫 τ → 𝔫 ≤ v804134 τ → τ₁ ∈ v460018 𝔫 τ → v699124 (v512875 𝔫) X →
  w632472 τ₁ N₁ → ∃ N, w632472 τ N ∧ N ≤ (X + N₁ + 2) ^ κ
def w270490 : Prop := w006228 → w883958 → v972529 → w997614 → w112019 → w979360 → w172155 → v999912 → w074002 → w561525 → w276988 → v206540 → w811975 → w927362
def w206792 : Prop := (∀ g M d (τ : w300491 g), 0 < M → τ ∈ w499241 g → (w047238 ⊥ M d τ → 0 < d ∧ ∃ k, w231743 M k τ ∧
    Module.finrank ℚ k ≤ 8 * M ^ 2 * d)) ∧
  ∀ a : ℕ, ∃ b : ℕ, ∀ d N : ℕ, (N : ℝ) ≤ (d * Real.log (3 * N) + 2) ^ a → N ≤ (d + 2) ^ b
def w213610 : Prop := w914779 → w206792 → v116446 → w927362 → w527224 → w650551

end w810138.w645496
