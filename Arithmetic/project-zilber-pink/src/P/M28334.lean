import P.M02963
import P.M16108

set_option autoImplicit false
noncomputable section
namespace w228282.w580425
open Matrix Complex w810138
open w228282.w642562 (w870640 w958879 w851393 w022064 w886607 w775760 w908730 w794536 v019152 w941953)
open w228282.w205746 (w816339 w236842 Ext v998734 w524528 w502376 w362267 w707241)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

def w962158 {m n : Type} (D : ℕ) (α : Matrix m n ℚ) : Prop := 0 < D ∧ ∃ A : Matrix m n ℤ, A.map (Int.cast : ℤ → ℚ) = (D : ℚ) • α
def w943200 {m n : Type} (X : ℕ) (α : Matrix m n ℚ) : Prop := ∃ (D : ℕ) (A : Matrix m n ℤ), 0 < D ∧ D ≤ X ∧
  (∀ i j, |A i j| ≤ X) ∧ A.map (Int.cast : ℤ → ℚ) = (D : ℚ) • α
def v201174 (r : ℕ) : Matrix (Fin (r + r)) (Fin r) ℤ := (1 : Matrix (Fin r) (Fin r) ℤ).submatrix (Fin.addCases id id) id
def w398810 (T₀ : w300491 (g₀ + r)) (T₁ : w300491 (g₁ + r)) : w300491 ((g₀ + g₁) + r) := pull ((v201174 r).map Int.cast) (w228578 T₀ T₁)
def ih (r : ℕ) (f : Fin g₀ → Fin g) : Fin (g₀ + r) → Fin (g + r) :=
  Fin.addCases (fun i => Fin.castAdd r (f i)) (Fin.natAdd g)
def v133105 (R : Type) [CommRing R] (f : Fin g₀ → Fin g) : Matrix (w613553 g) (w613553 g₀) R := (1 : v460876 g R).submatrix id (Sum.map f f)
def up {R : Type} [CommRing R] (f : Fin g₀ → Fin g) (A : v460876 g₀ R) : v460876 g R := v133105 R f * A * (v133105 R f)ᵀ
def w860810 (f : Fin g₀ → Fin g) (𝔩 : Lie g₀) : Lie g := LieSubalgebra.lieSpan ℚ _ (up f '' (𝔩 : Set (v460876 g₀ ℚ)))
def w427383 {R : Type} (w : w228282.w772616 g r R) : w613553 g × Fin r → R := fun p => w p.1 p.2
def v162158 (τ : w300491 g) (D : ℕ) (P : Matrix (w613553 g × Fin r) (w613553 g × Fin r) ℤ) : Prop := 0 < D ∧ P * P = (D : ℤ) • P ∧
  Pᵀ * w236842 (Fin r) (J (Fin g) ℤ) = w236842 (Fin r) (J (Fin g) ℤ) * P ∧ w230523.w277309 P ∈ w230523.w707904 (w236842 (Fin r) (w040329 τ))
def w409063 (D : ℕ) (P : Matrix (w613553 g × Fin r) (w613553 g × Fin r) ℤ) (w : w228282.w772616 g r ℚ) : Prop := w230523.w277309 P *ᵥ w427383 w = (D : ℚ) • w427383 w
def w313887 (M : ℕ) (T : w300491 (g + r)) (k : w870640) : Prop := T ∈ w982834 g r ∧ FiniteDimensional ℚ k ∧ w642562.w882505 M ∈ k ∧ w816339 k (co M T)
def w632594 (Y : ℕ) (𝔨 : Lie g) (B : Submodule ℚ (w228282.w772616 g r ℚ)) (L : Sub r) : Prop :=
  w279396 𝔨 B L ∧ w591806 𝔨.toSubmodule Y ∧ w591806 B Y ∧ w591806 L Y
def w293591 (𝔨 : Lie g₁) (B : Submodule ℚ (w228282.w772616 g₁ r ℚ)) (L : Sub r) (T : w300491 ((g₀ + g₁) + r)) : Prop :=
  w228282.v460018 (w860810 (ih r (Fin.natAdd g₀)) (mk false 𝔨 B L)) T ⊆ w228282.v460018 (w228282.v804134 T) T
def w555584 (Y : ℕ) (T : w300491 ((g₀ + g₁) + r)) : Prop := ∃ (α : v460876 ((g₀ + g₁) + r) ℚ) (D : ℕ), ∃ T₀ ∈ w982834 g₀ r,
  ∃ T₁ ∈ w982834 g₁ r, ∃ 𝔨 B L, v879467 α ∧ w962158 D α ∧ D ≤ Y ∧ w913766 α T = w398810 T₀ T₁ ∧ w632594 Y 𝔨 B L ∧ w810138.w668408 𝔨 (v918804 T₁) ∧
    w340883 T₁ ∈ w821985 ℝ B ∧ w293591 𝔨 B L (w398810 T₀ T₁)

def w792789 : Prop := ∀ g, ∃ c : ℕ, ∀ (X : ℕ) (ε : v460876 g ℚ), w943200 X ε → ε * ε = ε → εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε →
  ∃ k ≤ g, ∃ α ∈ symplecticGroup (Fin g) ℚ, w943200 ((X + 2) ^ c) α ∧
    α * ε = diagonal (fun i : w613553 g => if k ≤ ((Sum.elim id id i : Fin g) : ℕ) then 1 else 0) * α
def w506137 : Prop := ∀ g r, ∃ c : ℕ, ∀ (α : v460876 (g + r) ℚ) D, v879467 α → w962158 D α → ∃ γ, w419489 γ ∧ w943200 ((D + 2) ^ c) (v886128 γ.1 * α)
def w754846 : Prop := ∀ g r, ∃ c : ℕ, ∀ (α α' : v460876 (g + r) ℚ) (D : ℕ) (𝔲 : Sub r) (Y : ℝ) T T', v879467 α → v879467 α' → w962158 D α →
  w962158 D α' → w886607 𝔲 → w775760 𝔲 Y T T' → w775760 𝔲 ((D + Y + 2) ^ c) (w913766 α T) (w913766 α' T')
def w280151 : Prop := ∀ r, ∃ c : ℕ, ∀ (L : Sub r) (Y : ℕ), w886607 L → w591806 L Y → ∃ (D : ℕ) (χ : Fin r → Fin r → w599178 r ℤ), 0 < D ∧
  D ≤ (Y + 2) ^ c ∧ (∀ i j, (χ i j).IsSymm ∧ χ i j = χ j i ∧ (∀ a b, |χ i j a b| ≤ (Y + 2) ^ c) ∧
    ∀ S ∈ L, ((χ i j).map (Int.cast : ℤ → ℚ) * S).trace = 0) ∧ ∀ (K : Type) [Field K] [CharZero K] (s : w599178 r K), s.IsSymm →
      (D : K) • s - (of fun i j => ((χ i j).map (Int.cast : ℤ → K) * s).trace) ∈ w821985 K L
def w191386 : Prop := ∀ g r, ∃ c : ℕ, ∀ τ ∈ w499241 g, ∀ (B : Submodule ℚ (w228282.w772616 g r ℚ)) (Y : ℕ), w591806 B Y →
  (∀ w ∈ B, w040329 τ * w343542 w ∈ w821985 ℝ B) → ∃ D P, D ≤ (Y + 2) ^ c ∧ v162158 τ D P ∧ ∀ w, w ∈ B ↔ w409063 D P w
def w296086 : Prop := ∀ g r, ∃ c : ℕ, ∀ τ ∈ w499241 g, ∀ D (P : Matrix (w613553 g × Fin r) (w613553 g × Fin r) ℤ), v162158 τ D P →
  ∃ (γ : w467740 g) (𝔨 : Lie g) (B : Submodule ℚ (w228282.w772616 g r ℚ)), w810138.w668408 𝔨 (v089970 γ.1 τ) ∧ (∀ a ∈ 𝔨, ∀ w ∈ B, a * w ∈ B) ∧
    w591806 𝔨.toSubmodule ((D + 2) ^ c) ∧ w591806 B ((D + 2) ^ c) ∧ ∀ w : w228282.w772616 g r ℚ, v886128 γ.1 * w ∈ B ↔ w409063 D P w
def w655085 : Prop := ∀ g r σ (τ τ' : w300491 g) u D (P : Matrix (w613553 g × Fin r) (w613553 g × Fin r) ℤ), w180751 σ τ τ' u → v162158 τ D P →
  ∃ P', v162158 τ' D P' ∧ ∀ N : ℕ, 0 < N → w527224.w385141 N (w236842 (Fin r) (u N) * P - P' * w236842 (Fin r) (u N))
def w870567 : Prop := ∀ g r, ∃ c : ℕ, ∀ σ (T T' : w300491 (g + r)) u (Y : ℕ) 𝔨 B L, w219914 σ T T' u → w632594 Y 𝔨 B L →
  w228282.w668408 (mk true 𝔨 B L) T → ∃ β D w395336 B', v879467 β ∧ w962158 D β ∧ D ≤ (Y + 2) ^ c ∧ w632594 ((Y + 2) ^ c) w395336 B' L ∧
    w228282.w668408 (mk true w395336 B' L) (w913766 β T')
def w956105 : Prop := ∀ g₀ g₁, ∀ τ₀ ∈ w499241 g₀, ∀ τ₁ ∈ w499241 g₁, ∀ y : w613553 (g₀ + g₁) → ℝ,
  w309952 (reindex finSumFinEquiv finSumFinEquiv (fromBlocks τ₀ 0 0 τ₁)) y =
    w309952 τ₀ (y ∘ Sum.map (Fin.castAdd g₁) (Fin.castAdd g₁)) * w309952 τ₁ (y ∘ Sum.map (Fin.natAdd g₀) (Fin.natAdd g₀))
def w335341 : Prop := ∀ g₀ g r (f : Fin g₀ → Fin g), Function.Injective f → Function.Injective (ih r f) ∧
  (∀ (R : Type) [CommRing R], (v133105 R f)ᵀ * v133105 R f = 1 ∧ J (Fin g) R * v133105 R f = v133105 R f * J (Fin g₀) R ∧
    ∀ j, v133105 R (ih r f) *ᵥ low R g₀ j = low R g j) ∧
  (∀ (R : Type) [Field R] c a (v : w228282.w772616 g₀ r R) S, up (ih r f) (v602622 c a v S) = v602622 c (up f a) (v133105 R f * v) S) ∧
  ∀ 𝔩 : Lie g₀, (∀ A, A ∈ w860810 f 𝔩 ↔ ∃ A₀ ∈ 𝔩, A = up f A₀) ∧ ∀ Y, Y ∈ w228282.v015092 (w860810 f 𝔩) ↔ ∃ Y₀ ∈ w228282.v015092 𝔩, Y = up f Y₀
def w557457 : Prop := ∀ g₀ g₁ r, (∀ T₀ ∈ w982834 g₀ r, ∀ T₁ ∈ w982834 g₁ r, w398810 T₀ T₁ ∈ w982834 (g₀ + g₁) r ∧
    w040329 (v918804 (w398810 T₀ T₁)) = up (Fin.castAdd g₁) (w040329 (v918804 T₀)) + up (Fin.natAdd g₀) (w040329 (v918804 T₁)) ∧
    w340883 (w398810 T₀ T₁) = v133105 ℝ (Fin.castAdd g₁) * w340883 T₀ + v133105 ℝ (Fin.natAdd g₀) * w340883 T₁ ∧ w833695 (w398810 T₀ T₁) = w833695 T₀ + w833695 T₁ ∧
    w779923 (w398810 T₀ T₁) = up (ih r (Fin.castAdd g₁)) (w779923 T₀) + up (ih r (Fin.natAdd g₀)) (w779923 T₁) - I • w228282.toC (v599993 (g₀ + g₁) r) ∧
    (∀ S : w300491 r, S.IsSymm → w398810 (T₀ + v394629 g₀ S) (T₁ + v394629 g₁ (-S)) = w398810 T₀ T₁) ∧
    (∀ M o (c : w529675 (g₀ + g₁) M), co M (w398810 T₀ T₁) (o, c) = co M T₀ (o, c ∘ Sum.map (Fin.castAdd g₁) (Fin.castAdd g₁)) *
      co M T₁ (o, c ∘ Sum.map (Fin.natAdd g₀) (Fin.natAdd g₀))) ∧
    ∀ β D, v879467 β → w962158 D β → ∃ β', v879467 β' ∧ w962158 D β' ∧ w913766 β' (w398810 T₀ T₁) = w398810 T₀ (w913766 β T₁)) ∧
  ∀ T ∈ w982834 (g₀ + g₁) r, w040329 (v918804 T) * up (Fin.natAdd g₀) 1 = up (Fin.natAdd g₀) 1 * w040329 (v918804 T) →
    ∃ T₀ ∈ w982834 g₀ r, ∃ T₁ ∈ w982834 g₁ r, T = w398810 T₀ T₁
def w873694 : Prop := ∀ g r (T : w300491 (g + r)) 𝔨 B L, w279396 𝔨 B L → w228282.w496948 (mk false 𝔨 B L) T →
  L ≤ Submodule.span ℚ {S | ∃ b ∈ B, ∃ b' ∈ B, S = w601501 b b'} → (∀ b ∈ B, v602622 0 0 b 0 ∈ w240665 (w941953 r) T) →
  w810138.v460018 𝔨 (v918804 T) ⊆ w810138.v460018 (w810138.v804134 (v918804 T)) (v918804 T) → w228282.v460018 (mk false 𝔨 B L) T ⊆ w228282.v460018 (w228282.v804134 T) T
def v896959 : Prop := ∀ g r, ∃ c : ℕ, ∀ X : ℝ, ∀ T ∈ w982834 g r, w908730 X T → ∃ (g₀ g₁ Y : ℕ) (h : g = g₀ + g₁), 0 < g₁ ∧
  (Y : ℝ) ≤ (X + 2) ^ c ∧ w555584 Y (h ▸ T : w300491 ((g₀ + g₁) + r))
def w077166 : Prop := ∀ g, w143928 fun M => ∀ r (T : w300491 (g + r)) k σ, w313887 M T k → w205746.w409063 k σ → ∃ u, w219914 σ T T u
def w686478 : Prop := ∀ g, w143928 fun M => ∀ r, ∃ c : ℕ, ∀ (T : w300491 (g + r)) k α D, w313887 M T k → v879467 α → w962158 D α → ∃ k', k ≤ k' ∧
  Module.finrank ℚ k' ≤ Module.finrank ℚ k * (D + 2) ^ c ∧ w313887 M (w913766 α T) k' ∧
    w958879 (co M (w913766 α T)) ≤ (D + 2) ^ c * (w958879 (co M T) + 1)
def w554994 : Prop := ∀ g₁, w143928 fun M => ∀ g₀ r, ∃ c : ℕ, ∀ T₀ ∈ w982834 g₀ r, ∀ T₁ ∈ w982834 g₁ r, ∀ k (Y : ℕ) 𝔨 B L,
  w313887 M (w398810 T₀ T₁) k → w632594 Y 𝔨 B L → w810138.w668408 𝔨 (v918804 T₁) → w340883 T₁ ∈ w821985 ℝ B → ∃ (S : w300491 r) (k' : w870640), S.IsSymm ∧
    w833695 T₁ - S ∈ w821985 ℂ L ∧ k ≤ k' ∧ Module.finrank ℚ k' ≤ Module.finrank ℚ k * (Y + 2) ^ c ∧ w313887 M (T₀ + v394629 g₀ S) k' ∧
    w958879 (co M (T₀ + v394629 g₀ S)) ≤ (Y + 2) ^ c * (w958879 (co M (w398810 T₀ T₁)) + 1)
def w114901 : Prop := ∀ g₀ g₁ r (T₀ w284486 : w300491 (g₀ + r)) (T₁ T₁' : w300491 (g₁ + r)) (N : ℕ) (Y : ℝ) 𝔨 B w395336 B' (L 𝔲 : Sub r),
  w632594 N 𝔨 B L → w632594 N w395336 B' L → w228282.w668408 (mk true 𝔨 B L) T₁ → w228282.w668408 (mk true w395336 B' L) T₁' → w886607 𝔲 →
  w293591 𝔨 B L (w398810 T₀ T₁) → w775760 (𝔲 ⊔ L) Y w284486 T₀ → w775760 𝔲 (N + Y) (w398810 w284486 T₁') (w398810 T₀ T₁)

def w752838 : Prop := Ext → w506137
def w964211 : Prop := Ext → w363719 → w506137 → w754846
def w517491 : Prop := Ext → w280151
def w878653 : Prop := Ext → w191386
def w352068 : Prop := Ext → w296086
def w870956 : Prop := Ext → w655085
def w250451 : Prop := Ext → w280151 → w191386 → w296086 → w655085 → w870567
def w524600 : Prop := Ext → w335341
def w149732 : Prop := Ext → w363719 → w956105 → w335341 → w557457
def w739074 : Prop := Ext → w873694
def w573199 : Prop := Ext → w792789 → w335341 → w557457 → w873694 → v896959
def w648139 : Prop := Ext → w077166
def w307635 : Prop := Ext → v019152 → v998734 → w524528 → w502376 → w077166 → w362267 → w686478
def w087860 : Prop := Ext → v019152 → v998734 → w524528 → w191386 → w502376 → w077166 → w362267 → w707241
def w983989 : Prop := Ext → v019152 → v998734 → w280151 → w557457 → w707241 → w554994
def w152454 : Prop := Ext → w149117 → w363719 → w335341 → w557457 → w114901
def w611387 : Prop := Ext → w493547 → v019152 → w754846 → w870567 → w557457 → v896959 → w686478 → w554994 → w114901 → w794536
end w228282.w580425
