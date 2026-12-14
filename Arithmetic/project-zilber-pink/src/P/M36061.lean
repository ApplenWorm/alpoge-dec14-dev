import P.M35809
import P.M28334
set_option autoImplicit false
noncomputable section
namespace w228282.w580425
open w810138
def w161820 (g M : ℕ) : Prop := ∃ c 𝒯, w228282.w767388 g M c 𝒯
def w299075 : Prop := ∀ g R₀ : ℕ, w299695.w524132 R₀ → g ≤ R₀ → ∃ c : ℝ, c⁻¹ ≤ w299695.E 1 R₀ ∧ 0 < c ∧
  ∀ τ ∈ w499241 g, ∃ γ : w467740 g, v354052 c (v089970 γ.1 τ)
end w228282.w580425
section
namespace w228282
open Matrix Complex w810138 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
def w580425.w453536 : Prop := ∀ (κ : Type) [Fintype κ], ∀ R₀ : ℕ, w299695.w524132 R₀ → Fintype.card κ ≤ R₀ → ∃ e : ℕ, e ≤ w299695.E 1 R₀ ∧
  ∀ (ι : Type) (N : ℕ) (A : ι → κ → ℤ) (b : ι → ℤ),
  (∀ i, |b i| ≤ N ∧ ∀ k, |A i k| ≤ N) →
  (∀ x : κ → ℚ, (∀ i, ∑ k, (A i k : ℚ) * x k = 0) → x ∈ Submodule.span ℚ
    {y | ∃ z : κ → ℤ, (∀ k, |z k| ≤ (N + 2) ^ e) ∧ (∀ i, ∑ k, A i k * z k = 0) ∧ y = fun k => (z k : ℚ)}) ∧
  ((∃ x : κ → ℝ, ∀ i, ∑ k, (A i k : ℝ) * x k = b i) → ∃ (q : ℕ) (z : κ → ℤ), 0 < q ∧ q ≤ (N + 2) ^ e ∧
    (∀ k, |z k| ≤ (N + 2) ^ e) ∧ ∀ i, ∑ k, A i k * z k = q * b i)
end w228282
end
section
namespace w228282.w642562
open Matrix Complex NumberField
open w230523 (w221971 v407895 w142498 w011396 v099498 w062698 w385834 w750543 w971331 w755921 w470615 Dual)
def w644423 : Prop := ∃ e : ℕ, e ≤ 6 ∧ ∀ (𝔸 Λ Γ : Type) [AddCommGroup 𝔸] [AddCommGroup Λ] [LinearOrderedCommGroupWithZero Γ]
  (j : Λ →+ 𝔸) (H : ℤ) (K lam : Γ) (φ ψ : 𝔸 → Γ), w812906 j H K lam φ ψ → (∀ a, ψ a ≠ 0) →
  (∀ P Q, ψ (P + Q) * ψ (P - Q) ≤ (K * lam) ^ e * (ψ P * ψ Q) ^ 2 ∧
    (ψ P * ψ Q) ^ 2 ≤ (K * lam) ^ e * (ψ (P + Q) * ψ (P - Q))) ∧
  (∀ P x (n : ℕ), 0 < n → n • x ∈ j.range → ψ (P + x) ≤ (K * lam) ^ e * ψ P) ∧
  (∀ P (n : ℕ), ψ P ^ n ^ 2 ≤ (K * lam) ^ (e * (n ^ 2 + 1)) * ψ (n • P) ∧
    ψ (n • P) ≤ (K * lam) ^ (e * (n ^ 2 + 1)) * ψ P ^ n ^ 2) ∧
  ∀ (r : ℕ) (p : Fin r → 𝔸) (B : Γ) (m : Fin r → ℤ) (n : ℕ), 1 ≤ B → (∀ i, ψ (p i) ≤ B ∧ 1 ≤ B * ψ (p i)) →
    (∀ i i', i ≠ i' → ψ (p i + p i') ≤ B ∧ 1 ≤ B * ψ (p i + p i')) → ∑ i, |m i| ≤ n →
      ψ (∑ i, m i • p i) ≤ (B * K * lam) ^ (e * (n ^ 2 + 1)) ∧ 1 ≤ (B * K * lam) ^ (e * (n ^ 2 + 1)) * ψ (∑ i, m i • p i)
end w228282.w642562
end
section
namespace w228282.w205746
open Matrix Complex NumberField w810138
open w228282.w642562 (w870640 w958879 w851393 w022064 v510590 w902915 w886607 w110939 w460226 v019152 w975152 w966260 w243048)
open w810138.w645496 (w231743 v489348 v212767)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
def w559384 : Prop := ∀ g, ∀ R₀ : ℕ, w299695.w524132 R₀ → g ≤ R₀ → ∃ e : ℕ, e ≤ w299695.E 1 R₀ ∧
  ∀ r M, 4 ∣ M → 0 < M → ∀ T ∈ w982834 g r, ∀ c₀, w814753 M (v918804 T) c₀ ≠ 0 →
  ∀ (N n : ℕ) (x : w613553 g → ℤ) (m : Fin r → ℤ), 0 < N → ∑ j, |m j| ≤ n → Le (e * (n ^ 2 + 1))
    ![w161593 T (w230523.v099498 N x) m / w814753 M (v918804 T) c₀] ((fun p : Fin 2 × _ => ![1, 1 / 2] p.1 * w022064 (co M T) p.2) ^ (e * (n ^ 2 + 1)))
def w683777 : Prop := ∀ g r M, 0 < M → ∀ R₀ : ℕ, w299695.w524132 R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → ∃ c : ℕ, c ≤ w299695.E 1 R₀ ∧
  ∀ (T : w300491 (g + r)) (k : w870640) [NumberField k] (N : ℕ) (𝓜 : Finset (Fin r → ℤ)),
  0 < N → (∀ σ, w409063 k σ → ∃ u, w219914 σ T T u) → ∃ k' : w870640, FiniteDimensional ℚ k' ∧ k ≤ k' ∧
    Module.finrank ℚ k' ≤ Module.finrank ℚ k * (N + 2) ^ c ∧ ex (1 / (2 * N ^ 2 : ℕ)) ∈ k' ∧
    ∀ c₀ x, ∀ m ∈ 𝓜, w161593 T (w230523.v099498 N x) m / w814753 M (v918804 T) c₀ ∈ k'
def w280337 : Prop := ∀ g, ∀ M, w580425.w161820 g M → ∀ r, ∀ R₀ : ℕ, w299695.w524132 R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → ∃ c : ℕ, c ≤ w299695.E 3 R₀ ∧
  ∀ (T : w300491 (g + r)) k (X : ℝ) (Y q : ℕ) v₀ U, w322564 M T k X →
  0 < q → q ≤ Y → w591806 U Y → (∀ w ∈ U, w040329 (v918804 T) * w343542 w ∈ w821985 ℝ U) → w340883 T + w343542 (w733864 q v₀) ∈ w821985 ℝ U → ∃ n : ℕ, 0 < n ∧ n ≤ (Y + 2) ^ c ∧
  ∀ χ : w599178 r ℤ, w280460 χ U → (∀ i j, |χ i j| ≤ Y) → let β := ex (n * (χ.map Int.cast * v873229 T (w733864 q v₀)).trace)
  ∃ k' : w870640, FiniteDimensional ℚ k' ∧ k ≤ k' ∧ Module.finrank ℚ k' ≤ Module.finrank ℚ k * (Y + 2) ^ c ∧ β ∈ k' ∧
    w958879 ![1, β] ≤ (Y + 2) ^ c * (w958879 (w022064 (co M T)) + 1)
end w228282.w205746
end
section
namespace w228282.w580425
open Matrix Complex w810138
open w228282.w642562 (w870640 w958879 w851393 w022064 w886607 w775760 w908730 w794536 v019152 w941953)
open w228282.w205746 (w816339 w236842 Ext v998734 w524528 w502376 w362267 w707241)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}
def w893247 : Prop := ∀ g, ∀ R₀ : ℕ, w299695.w524132 R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ w299695.E 1 R₀ ∧
  ∀ (X : ℕ) (ε : v460876 g ℚ), w943200 X ε → ε * ε = ε → εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε →
  ∃ k ≤ g, ∃ α ∈ symplecticGroup (Fin g) ℚ, w943200 ((X + 2) ^ c) α ∧
    α * ε = diagonal (fun i : w613553 g => if k ≤ ((Sum.elim id id i : Fin g) : ℕ) then 1 else 0) * α
def w995855 : Prop := ∀ g r, ∀ R₀ : ℕ, w299695.w524132 R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ w299695.E 5 R₀ ∧
  ∀ (α : v460876 (g + r) ℚ) D, v879467 α → w962158 D α → ∃ γ, w419489 γ ∧ w943200 ((D + 2) ^ c) (v886128 γ.1 * α)
def w257351 : Prop := ∀ g r, ∀ R₀ : ℕ, w299695.w524132 R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ w299695.E 7 R₀ ∧
  ∀ (α α' : v460876 (g + r) ℚ) (D : ℕ) (𝔲 : Sub r) (Y : ℝ) T T', v879467 α → v879467 α' → w962158 D α →
  w962158 D α' → w886607 𝔲 → w775760 𝔲 Y T T' → w775760 𝔲 ((D + Y + 2) ^ c) (w913766 α T) (w913766 α' T')
def w525094 : Prop := ∀ r, ∀ R₀ : ℕ, w299695.w524132 R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ w299695.E 4 R₀ ∧
  ∀ (L : Sub r) (Y : ℕ), w886607 L → w591806 L Y → ∃ (D : ℕ) (χ : Fin r → Fin r → w599178 r ℤ), 0 < D ∧
  D ≤ (Y + 2) ^ c ∧ (∀ i j, (χ i j).IsSymm ∧ χ i j = χ j i ∧ (∀ a b, |χ i j a b| ≤ (Y + 2) ^ c) ∧
    ∀ S ∈ L, ((χ i j).map (Int.cast : ℤ → ℚ) * S).trace = 0) ∧ ∀ (K : Type) [Field K] [CharZero K] (s : w599178 r K), s.IsSymm →
      (D : K) • s - (of fun i j => ((χ i j).map (Int.cast : ℤ → K) * s).trace) ∈ w821985 K L
def w477125 : Prop := ∀ g r, ∀ R₀ : ℕ, w299695.w524132 R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ w299695.E 1 R₀ ∧
  ∀ τ ∈ w499241 g, ∀ (B : Submodule ℚ (w228282.w772616 g r ℚ)) (Y : ℕ), w591806 B Y →
  (∀ w ∈ B, w040329 τ * w343542 w ∈ w821985 ℝ B) → ∃ D P, D ≤ (Y + 2) ^ c ∧ v162158 τ D P ∧ ∀ w, w ∈ B ↔ w409063 D P w
def w628892 : Prop := ∀ g r, ∀ R₀ : ℕ, w299695.w524132 R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ w299695.E 11 R₀ ∧
  ∀ τ ∈ w499241 g, ∀ D (P : Matrix (w613553 g × Fin r) (w613553 g × Fin r) ℤ), v162158 τ D P →
  ∃ (γ : w467740 g) (𝔨 : Lie g) (B : Submodule ℚ (w228282.w772616 g r ℚ)), w810138.w668408 𝔨 (v089970 γ.1 τ) ∧ (∀ a ∈ 𝔨, ∀ w ∈ B, a * w ∈ B) ∧
    w591806 𝔨.toSubmodule ((D + 2) ^ c) ∧ w591806 B ((D + 2) ^ c) ∧ ∀ w : w228282.w772616 g r ℚ, v886128 γ.1 * w ∈ B ↔ w409063 D P w
def w999038 : Prop := ∀ g r, ∀ R₀ : ℕ, w299695.w524132 R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ w299695.E 12 R₀ ∧
  ∀ σ (T T' : w300491 (g + r)) u (Y : ℕ) 𝔨 B L, w219914 σ T T' u → w632594 Y 𝔨 B L →
  w228282.w668408 (mk true 𝔨 B L) T → ∃ β D w395336 B', v879467 β ∧ w962158 D β ∧ D ≤ (Y + 2) ^ c ∧ w632594 ((Y + 2) ^ c) w395336 B' L ∧
    w228282.w668408 (mk true w395336 B' L) (w913766 β T')
def w092158 : Prop := ∀ g r, ∀ R₀ : ℕ, w299695.w524132 R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ w299695.E 2 R₀ ∧
  ∀ X : ℝ, ∀ T ∈ w982834 g r, w908730 X T → ∃ (g₀ g₁ Y : ℕ) (h : g = g₀ + g₁), 0 < g₁ ∧
  (Y : ℝ) ≤ (X + 2) ^ c ∧ w555584 Y (h ▸ T : w300491 ((g₀ + g₁) + r))
def w610694 : Prop := ∀ g, ∀ M, w580425.w161820 g M → ∀ r (T : w300491 (g + r)) k σ, w313887 M T k → w205746.w409063 k σ → ∃ u, w219914 σ T T u
def w386141 : Prop := ∀ g, ∀ M, w580425.w161820 g M → ∀ r, ∀ R₀ : ℕ, w299695.w524132 R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → ∃ c : ℕ, c ≤ w299695.E 3 R₀ ∧
  ∀ (T : w300491 (g + r)) k α D, w313887 M T k → v879467 α → w962158 D α → ∃ k', k ≤ k' ∧
  Module.finrank ℚ k' ≤ Module.finrank ℚ k * (D + 2) ^ c ∧ w313887 M (w913766 α T) k' ∧
    w958879 (co M (w913766 α T)) ≤ (D + 2) ^ c * (w958879 (co M T) + 1)
def w477947 : Prop := ∀ g₁, ∀ M, w580425.w161820 g₁ M → ∀ g₀ r, ∀ R₀ : ℕ, w299695.w524132 R₀ → g₀ ≤ R₀ → g₁ ≤ R₀ → r ≤ R₀ → M ≤ R₀ → ∃ c : ℕ, c ≤ w299695.E 5 R₀ ∧
  ∀ T₀ ∈ w982834 g₀ r, ∀ T₁ ∈ w982834 g₁ r, ∀ k (Y : ℕ) 𝔨 B L,
  w313887 M (w398810 T₀ T₁) k → w632594 Y 𝔨 B L → w810138.w668408 𝔨 (v918804 T₁) → w340883 T₁ ∈ w821985 ℝ B → ∃ (S : w300491 r) (k' : w870640), S.IsSymm ∧
    w833695 T₁ - S ∈ w821985 ℂ L ∧ k ≤ k' ∧ Module.finrank ℚ k' ≤ Module.finrank ℚ k * (Y + 2) ^ c ∧ w313887 M (T₀ + v394629 g₀ S) k' ∧
    w958879 (co M (T₀ + v394629 g₀ S)) ≤ (Y + 2) ^ c * (w958879 (co M (w398810 T₀ T₁)) + 1)
end w228282.w580425
end
section
namespace w228282.w642562
open Matrix Complex w810138 NumberField Filter Topology
open w810138.w468798 (w541248 sym w052118 v996760 w925139 v017302 w468274)
open w810138.w250134 (w455416 w377109 v436134 val w059768 v827334 v405171 v795985 w357067 w418758)
open w810138.w527224 (v574918 v657442 v458770 v229546 w977481 w590911 w385141 w488775 v074912 w965520 v132272 w364621 w080832 v782116 w617739 w022443 w046834 v163401 v132842 w889322 v968609 w688599 w849500 w383030 v166931)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M m : ℕ}
def w335363 : Prop := ∀ g, ∀ M, (∀ a ≤ g, w580425.w161820 a M) → ∀ r, ∀ R₀ : ℕ, w299695.w524132 R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → ∃ c : ℕ, c ≤ w299695.E 14 R₀ ∧
  ∀ (X : ℝ) (T : w300491 (g + r)) (k : w870640) [NumberField k] y, 2 ≤ X →
  w703009 M T k y → w908730 X T → ∃ g₀ < g, ∃ (T₀ : w300491 (g₀ + r)) (w200115 : Sub r) (k₀ : w870640) (_ : NumberField k₀) (y₀ : _ → k₀), k ≤ k₀ ∧
    (Module.finrank ℚ k₀ : ℝ) ≤ X ^ c * Module.finrank ℚ k ∧ w703009 M T₀ k₀ y₀ ∧ ht y₀ ≤ X ^ c * (ht y + 1) ∧ w886607 w200115 ∧
    ∀ (σ : ℂ ≃+* ℂ) T' w284486 𝔲 (Y : ℝ), w886607 𝔲 → σ (w642562.w882505 M) = w642562.w882505 M → F.v089376 (w982834 g r) (w228282.co M) σ T T' →
      F.v089376 (w982834 g₀ r) (w228282.co M) σ T₀ w284486 → w775760 (𝔲 ⊔ w200115) Y w284486 T₀ → w775760 𝔲 ((X + Y) ^ c) T' T
end w228282.w642562
end
