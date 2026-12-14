import P.M58032
import P.M17692

set_option autoImplicit false
noncomputable section
namespace w228282
open Matrix Complex w810138 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

abbrev w570889 (r : ℕ) := Option {p : Fin r × Fin r // p.1 ≤ p.2}
def w309952 (τ : w300491 g) (y : w613553 g → ℝ) : ℂ :=
  ∑' n : Fin g → ℤ, let a : Fin g → ℂ := fun j => -(y (.inr j) : ℂ)
    let u : Fin g → ℂ := fun j => n j + a j
    let b : Fin g → ℂ := fun j => (y (.inl j) : ℂ)
    ex (u ⬝ᵥ τ *ᵥ u / 2 + u ⬝ᵥ b - a ⬝ᵥ b / 2)
def v269580 (τ : w300491 g) (x y : w613553 g → ℝ) : ℂ := ex (-((x ⬝ᵥ J (Fin g) ℝ *ᵥ y : ℝ) : ℂ) / 2) * w309952 τ (x + y)
def v892529 (M : ℕ) (τ : w300491 g) (y : w613553 g → ℝ) (c : w529675 g M) : ℂ := v269580 τ (fun i => ((c i : ℕ) : ℝ) / M) y
def w397363 {κ : Type} (K : Subfield ℂ) (x : κ → ℂ) : Subfield ℂ := K ⊔ Subfield.closure {t | ∃ c₀ c, t = x c / x c₀}
def w854883 {κ κ' : Type} (K : Subfield ℂ) (x : κ → ℂ) (y : κ' → ℂ) : Prop := ∀ c₀ c, IsAlgebraic (w397363 K x) (y c / y c₀)
def v857391 {κ : Type} (K : Subfield ℂ) (x : κ → ℂ) : ℕ :=
  sSup {n | ∃ (c₀ : κ) (j : Fin n → κ), AlgebraicIndependent K fun i => x (j i) / x c₀}
def w932892 {M : ℕ} (𝒯 : Finset (Finset (w529675 g M))) (x : w247873 g r M → ℂ) : Prop :=
  (∃ T ∈ 𝒯, ∏ c ∈ T, x (none, c) ≠ 0) ∧ ∀ o, ∃ c, x (o, c) ≠ 0
def w690287 (g M : ℕ) (c : ℝ) : Prop := ∃ C : ℝ, 0 < C ∧ ∀ τ : w300491 g, v354052 c τ → ∀ y,
  Real.exp (-(C * (1 + w893002 τ))) ≤ ‖v892529 M τ y‖ ∧ ‖v892529 M τ y‖ ≤ C
structure w767388 (g M : ℕ) (c : ℝ) (𝒯 : Finset (Finset (w529675 g M))) : Prop where
  w441847 : w816164 g M 𝒯
  red : 0 < c ∧ ∀ τ ∈ w499241 g, ∃ γ : w467740 g, v354052 c (v089970 γ.1 τ)
  base : Base g M c 𝒯
  low : w690287 g M c
  w670872 : w818897 g M
structure w521616 (g r M : ℕ) (𝒯 : Finset (Finset (w529675 g M))) : Prop where
  off : ∀ T ∈ w982834 g r, w932892 𝒯 (co M T)
  mono : ∃ e : ℕ, 0 < e ∧ ∀ γ : w467740 (g + r), w419489 γ → ∃ (π : w570889 r → w529675 g M ≃ w529675 g M) (ζ : w247873 g r M → ℂ),
    (∀ k, ζ k ^ e = 1) ∧ (∀ o, π o = π none) ∧ ∀ T ∈ w982834 g r, ∃ s : ℂ,
      s ^ (2 * e) = (den γ.1 T).det ^ e ∧ ∀ k, co M (v089970 γ.1 T) (k.1, π k.1 k.2) = s * ζ k * co M T k
  mem : ∀ γ, γ ∈ w457624 g r M ↔ w419489 γ ∧ ∀ T ∈ w982834 g r, w478944 (co M T) (co M (v089970 γ.1 T))
  fin : ∃ G : Finset (w467740 (g + r)), ∀ γ, w419489 γ → (∀ δ ∈ w457624 g r M, γ * δ * γ⁻¹ ∈ w457624 g r M) ∧
    ∃ γ' ∈ G, w419489 γ' ∧ γ'⁻¹ * γ ∈ w457624 g r M
  w602365 : ∀ γ ∈ w457624 g r M, (w217070 (2 * M) (w769232 γ.1) 1 ∨ r = 0 ∧ w217070 (2 * M) (w769232 γ.1) (-1)) ∧
    ∀ i j, (M : ℤ) ∣ γ.1 (w694113 g r (.inl i)) (.inr (Fin.natAdd g j))
  sep : ∀ T ∈ w982834 g r, ∀ T' ∈ w982834 g r, w478944 (co M T) (co M T') → ∃ γ ∈ w457624 g r M, T' = v089970 γ.1 T
  w729444 : ∀ T ∈ w982834 g r, ∀ (Δ : w300491 (g + r)) (s : ℂ), Δ.IsSymm →
    (∀ k, deriv (fun t : ℂ => co M (T + t • Δ) k) 0 = s * co M T k) → Δ = 0
  w609506 : ∃ C : ℝ, ∀ T ∈ w982834 g r, ∀ U ∈ 𝒯, ∀ X : ℝ, 2 ≤ X → ‖co M T‖ ^ 4 ^ g ≤ X * ‖∏ c ∈ U, co M T (none, c)‖ →
    (∀ o, ‖co M T‖ ≤ X * ‖fun c => co M T (o, c)‖) → ∀ i j, |(w833695 T i j).im| ≤ C * Real.log X
  proper : ∀ K : Set (w247873 g r M → ℂ), IsCompact K → (∀ x ∈ K, w932892 𝒯 x) → ∃ K' ⊆ w982834 g r, IsCompact K' ∧
    ∀ T ∈ w982834 g r, ∀ s : ℂ, s • co M T ∈ K → T ∈ w059429 (w457624 g r M) K'
structure w380327 (g r M : ℕ) (𝔲 : Sub r) where
  β : Fin (Module.finrank ℚ 𝔲) → w247873 g r M →₀ ℕ
  β' : Fin (Module.finrank ℚ 𝔲) → w247873 g r M →₀ ℕ
  deg : ∀ i, (β i).degree = (β' i).degree
  ind : ∀ S ∈ 𝔲, (∀ i, w843587 (Submodule.span ℚ {S}) (β i) (β' i)) → S = 0
def w380327.v129527 {M : ℕ} {𝔲 : Sub r} (Z : w380327 g r M 𝔲) : Set (w300491 (g + r)) :=
  {T ∈ w982834 g r | ∀ i, v454453 Z.β (co M T) i ≠ 0 ∧ v454453 Z.β' (co M T) i ≠ 0}
def w380327.Z {M : ℕ} {𝔲 : Sub r} (Z : w380327 g r M 𝔲) : Set (w300491 (g + r)) :=
  {T ∈ w982834 g r | v454453 Z.β (co M T) = v454453 Z.β' (co M T)}

def w811979 : Prop := ∀ g M, 0 < M → 2 ∣ M → ∀ τ ∈ w499241 g, (∀ y, v892529 M τ y ≠ 0) ∧
  (∀ y y', w478944 (v892529 M τ y) (v892529 M τ y') → ∃ l : w613553 g → ℤ, y' = y + fun i => (M : ℝ) * l i) ∧
  (∀ (y η : w613553 g → ℝ) (s : ℂ), (∀ c, HasDerivAt (fun t : ℝ => v892529 M τ (y + t • η) c) (s * v892529 M τ y c) 0) → η = 0) ∧
  ∀ x : w529675 g M → ℂ, x ≠ 0 → (∀ k (P : MvPolynomial (w529675 g M) ℂ), P.IsHomogeneous k →
    (∀ y, eval (v892529 M τ y) P = 0) → eval x P = 0) → ∃ y, w478944 (v892529 M τ y) x
def w971503 : Prop := ∀ g r, (∀ T ∈ w982834 g r, (∀ (x : w613553 g → ℚ) (b m : Fin r → ℚ),
    v956908 T (Sum.elim x (Sum.elim b (-m)) ∘ (w694113 g r).symm) = v269580 (v918804 T) (fun i => x i) (w340883 T *ᵥ fun j => m j) *
      ex ((fun j => (m j : ℂ)) ⬝ᵥ (w833695 T *ᵥ (fun j => (m j : ℂ)) + fun j => (b j : ℂ)) / 2)) ∧
    (∀ y b c, c.IsSymm → v956908 (w913766 (v453658 1 b c) T) (v453658 1 b c *ᵥ y) = v956908 T y) ∧
    (∀ y, AnalyticAt ℂ (fun T' : Fin (g + r) → Fin (g + r) → ℂ => v956908 (Matrix.of T') y) T) ∧
    ∀ M k, co M T k = v892529 M (v918804 T) (w340883 T *ᵥ fun j => v821038 k.1 j) k.2 *
      ex ((fun j => (v821038 k.1 j : ℂ)) ⬝ᵥ w833695 T *ᵥ (fun j => (v821038 k.1 j : ℂ)) / 2) ∧ co M T (none, k.2) = w814753 M (v918804 T) k.2) ∧
  ∀ g₁ r₁ M, ∃ (π₁ : w247873 (g₁ + g) (r₁ + r) M → w247873 g₁ r₁ M) (π₂ : w247873 (g₁ + g) (r₁ + r) M → w247873 g r M),
    (∀ s ∈ w982834 g₁ r₁, ∀ T ∈ w982834 g r, ∀ k, co M (w228578 s T) k = co M s (π₁ k) * co M T (π₂ k)) ∧
    ∀ k₁ k₂, k₁.1 = none ∨ k₂.1 = none → ∃ k, π₁ k = k₁ ∧ π₂ k = k₂
def w687506 : Prop := ∀ g (c : ℝ), 0 < c → w143928 fun M => w690287 g M c
def w101002 : Prop := ∀ g, w143928 fun M => ∃ c 𝒯, w767388 g M c 𝒯
def w874812 : Prop := ∀ g (γ : w467740 g), ∃ e : w613553 g → ℤ, (w217070 2 γ.1 1 → e = 0) ∧ ∀ τ ∈ w499241 g, ∃ s : ℂ, s ≠ 0 ∧
  ∀ y, w309952 (v089970 γ.1 τ) (toR (v886128 γ.1) *ᵥ y) = s * v269580 τ (fun i => (e i : ℝ) / 2) y
def w701186 : Prop := ∀ g r M c 𝒯, w767388 g M c 𝒯 → w521616 g r M 𝒯

def w493547 : Prop := ∀ g r σ (T T' T'' : w300491 (g + r)) u u'' α, v879467 α → w219914 σ T T' u → w219914 σ (w913766 α T) T'' u'' →
  ∃ β, v879467 β ∧ w502244 u u'' α β ∧ T'' = w913766 β T'
def w445206 : Prop := ∀ g r, (∀ σ (T T' : w300491 (g + r)) u, w219914 σ T T' u →
    (∃ u', w219914 σ.symm T' T u' ∧ ∀ N, 0 < N → w217070 N (u' N * u N) 1) ∧
    (∀ σ' T'' u', w219914 σ' T' T'' u' → w219914 (σ.trans σ') T T'' fun N => u' N * u N) ∧
    (∀ g₁ r₁ (s s' : w300491 (g₁ + r₁)) u₁, w219914 σ s s' u₁ → w219914 σ (w228578 s T) (w228578 s' T') fun N => w496204 (u₁ N) (u N)) ∧
    ∀ r' (D : Matrix (Fin r) (Fin r') ℤ), ∃ u', w219914 σ (pull (D.map Int.cast) T) (pull (D.map Int.cast) T') u' ∧
      ∀ N, w769232 (u' N) = w769232 (u N) ∧ (u' N).submatrix (w694113 g r' ∘ .inl) (w694113 g r' ∘ .inr ∘ .inr) =
        (u N).submatrix (w694113 g r ∘ .inl) (w694113 g r ∘ .inr ∘ .inr) * D) ∧
  ∀ γ : w467740 (g + r), w419489 γ → w217070 4 (w769232 γ.1) 1 → ∀ T ∈ w982834 g r, w219914 (RingEquiv.refl ℂ) T (v089970 γ.1 T) fun _ => γ.1
def w475022 : Prop := ∀ g r M, 0 < M → w818897 g M → ∀ σ : ℂ ≃+* ℂ, σ (w882505 M) = w882505 M → ∀ T ∈ w982834 g r,
  ∃ T' u, w219914 σ T T' u ∧ F.v089376 (w982834 g r) (co M) σ T T'

def w606974 : Prop := ∀ (κ : Type) [Fintype κ] (D : Set (κ → ℂ)) (𝓕 : Set ((κ → ℂ) → ℂ)), IsOpen D → IsConnected D →
  𝓕.Countable → (∀ f ∈ 𝓕, AnalyticOnNhd ℂ f D) → ∃ w ∈ D, ∀ f ∈ 𝓕, f w = 0 → ∀ w' ∈ D, f w' = 0
def w446063 : Prop := ∀ (K : Subfield ℂ) (e f : ℕ) (𝒴 : Set (Set (Fin e → ℂ))), Countable K → 𝒴.Countable →
  (∀ Y ∈ 𝒴, ∃ f' ≤ f, ∃ (D : Set (Fin f' → ℂ)) (φ : (Fin f' → ℂ) → Fin e → ℂ), AnalyticOnNhd ℂ φ D ∧ Y = φ '' D) →
  (∀ t, AlgebraicIndependent K t → t ∈ ⋃₀ 𝒴) → e ≤ f
def w771037 : Prop := ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] (K : Subfield ℂ) (x : κ → ℂ) (y : κ' → ℂ), x ≠ 0 → y ≠ 0 →
  (∀ c₀, x c₀ ≠ 0 → ∀ n, n ≤ v857391 K x ↔ ∃ j : Fin n → κ, AlgebraicIndependent K fun i => x (j i) / x c₀) ∧
  v857391 K x + v857391 (w397363 K x) y = v857391 K y + v857391 (w397363 K y) x ∧ (w854883 K x y ↔ v857391 (w397363 K x) y = 0) ∧
  ∀ K', K ≤ K' → v857391 K' x ≤ v857391 K x ∧ ((∀ t ∈ K', IsAlgebraic K t) → v857391 K' x = v857391 K x)
def w214664 : Prop := ∀ g r M c 𝒯, w767388 g M c 𝒯 → ∀ T ∈ w982834 g r,
  v857391 (w397363 F.w340002 (w814753 M (v918804 T))) (co M T) + sd (v918804 T) ≤ w457948 (v804134 T) T
def w775030 : Prop := ∀ g r M c 𝒯, w767388 g M c 𝒯 → ∀ (𝔥 : Lie (g + r)) T, w668408 𝔥 T →
  T ∈ closure {T' ∈ v460018 𝔥 T | ∀ c₀ k, co M T' k / co M T' c₀ ∈ F.w340002}
def w473844 : Prop := ∀ g r M c 𝒯, w767388 g M c 𝒯 → ∀ (𝔥 : Lie (g + r)) T, w668408 𝔥 T →
  (∀ T' ∈ v460018 𝔥 T, v857391 F.w340002 (co M T') ≤ w457948 𝔥 T) ∧ (∃ T' ∈ v460018 𝔥 T, v857391 F.w340002 (co M T') = w457948 𝔥 T ∧
    v460018 𝔥 T ⊆ F.v807956 (w982834 g r) (co M) F.w340002 T') ∧ F.w174506 (co M) F.w340002 (v460018 𝔥 T) ∧
  ∀ x, w932892 𝒯 x → (∀ k (P : MvPolynomial (w247873 g r M) ℂ), P.IsHomogeneous k →
    (∀ T' ∈ v460018 𝔥 T, eval (co M T') P = 0) → eval x P = 0) → ∃ T' ∈ v460018 𝔥 T, w478944 (co M T') x
def v824674 : Prop := ∀ g r M c 𝒯, w767388 g M c 𝒯 → (∃ w942810, F.v827334 (w982834 g r) (co M) w942810) ∧ F.w174506 (co M) F.w340002 (w982834 g r)
def w283504 : Prop := ∀ g r M c 𝒯, w767388 g M c 𝒯 → ∀ (𝔲 : Sub r) (D : v974137 g r M 𝔲),
  (∃ 𝒮 : Set (w380327 g r M 𝔲), 𝒮.Finite ∧ ∀ T ∈ w982834 g r, ∃ Z ∈ 𝒮, T ∈ Z.v129527) ∧ ∀ Z : w380327 g r M 𝔲, ∀ T ∈ Z.v129527,
    v460018 (v482476 g 𝔲) T ⊆ Z.v129527 ∧ (v460018 (v482476 g 𝔲) T ∩ Z.Z).Countable ∧ (T ∈ Z.Z → w854883 ⊥ (D.θ T) (co M T)) ∧
    ∃ S : (Fin (g + r) → Fin (g + r) → ℂ) → Fin r → Fin r → ℂ, AnalyticAt ℂ S T ∧
      ∀ᶠ T' : w300491 (g + r) in 𝓝[w982834 g r] T, Matrix.of (S T') ∈ w821985 ℂ 𝔲 ∧ T' + v394629 g (Matrix.of (S T')) ∈ Z.Z
def w665054 : Prop := ∀ g r M c 𝒯, w767388 g M c 𝒯 → ∀ (𝔲 : Sub r) (D : v974137 g r M 𝔲), F.w174506 D.θ F.w340002 (w982834 g r) ∧
  (∀ (K : Subfield ℂ), F.w704162 D.θ K ⊆ F.w704162 (co M) K ∧ (∀ W, F.v556251 (w982834 g r) (F.w704162 D.θ K) W ↔
    F.v556251 (w982834 g r) (F.w704162 (co M) K) W ∧ ∀ T ∈ W, v460018 (v482476 g 𝔲) T ⊆ W) ∧
    ∀ T ∈ w982834 g r, v857391 K (D.θ T) ≤ v857391 K (co M T) ∧ v857391 K (co M T) ≤ v857391 K (D.θ T) + Module.finrank ℚ 𝔲 ∧
      (IsAlgClosed K → F.dim (w982834 g r) D.w357546 (D.v807956 K T) = v857391 K (D.θ T)) ∧
      (v460018 (v482476 g 𝔲) T ⊆ F.v807956 (w982834 g r) (co M) K T → v857391 K (co M T) = v857391 K (D.θ T) + Module.finrank ℚ 𝔲)) ∧
  ∀ γ, w419489 γ → F.w003027 (w982834 g r) D.w357546 fun T T' => T ∈ w982834 g r ∧ T' = v089970 γ.1 T
def w188776 : Prop := ∀ g, w143928 fun M => ∀ r (𝔮 𝔟 w271382 : Lie (g + r)) w200115 (a a' : w300491 (g + r)), v811615 𝔮 𝔟 w271382 w200115 → w668408 𝔮 a →
  a' ∈ v460018 𝔟 a → w668408 w271382 a' →
    (∀ 𝔲 (D : v974137 g r M 𝔲) (D₁ : v974137 g r M w200115), v482476 g 𝔲 ≤ 𝔟 → w854883 F.w340002 (D.θ a) (D₁.θ a')) ∧
    ∃ 𝒬 : Finset (MvPolynomial (w247873 g r M × w247873 g r M) ℂ), (∀ P ∈ 𝒬, (∀ m, P.coeff m ∈ F.w340002) ∧ ∃ k, P.IsHomogeneous k) ∧
      ∀ p ∈ w982834 g r, ∀ p' ∈ w982834 g r, (∀ P ∈ 𝒬, eval (fun k => co M p k.1 * co M p' k.2) P = 0) ↔
        ∃ γ ∈ w457624 g r M, ∃ γ' ∈ w457624 g r M, w668408 𝔮 (v089970 γ.1 p) ∧ w668408 w271382 (v089970 γ'.1 p') ∧ v089970 γ'.1 p' ∈ v460018 𝔟 (v089970 γ.1 p)
end w228282
