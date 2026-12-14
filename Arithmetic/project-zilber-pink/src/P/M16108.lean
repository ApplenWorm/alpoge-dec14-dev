import P.M33543
import P.M85226

set_option autoImplicit false
noncomputable section
namespace w228282.w642562
open Matrix Complex w810138 NumberField Filter Topology
open w810138.w468798 (w541248 sym w052118 v996760 w925139 v017302 w468274)
open w810138.w250134 (w455416 w377109 v436134 val w059768 v827334 v405171 v795985 w357067 w418758)
open w810138.w527224 (v574918 v657442 v458770 v229546 w977481 w590911 w385141 w488775 v074912 w965520 v132272 w364621 w080832 v782116 w617739 w022443 w046834 v163401 v132842 w889322 v968609 w688599 w849500 w383030 v166931)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M m : ℕ}

def w297924 : Prop := ∀ (p : Type) [Fintype p], ∃ c : ℕ, ∀ (G : Type) [Group G] (y : G → p → ℤ) (A : Set G) (K : ℕ) (B : ℝ),
  Submonoid.closure A = ⊤ → w810138.w527224.w619806 y → 2 ≤ B → (∀ k γ, v968609 A k γ → ∀ i, |(y γ i : ℝ)| ≤ B ^ (k + 1)) →
  ∃ w219439 : ℕ, 0 < w219439 ∧ (w219439 : ℝ) ≤ B ^ (K + 2) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ w219439 → ∀ φ : (p → ℤ) →+ ℤ, (∀ γ, φ (y γ) = 0) ∨
    ∃ j : ℕ, w046834 K c fun γ => ∃ γ', ∃ s : ℤ, (∀ i, (l : ℤ) ∣ y γ i - s * y γ' i) ∧ (l : ℤ) ^ (j + 1) ∣ φ (y γ')
structure w029817 {G : Type} [Group G] (ρ : Bool → G →* w467740 (g + r)) (π : Bool → G →* w467740 g) (𝒯 : Set (Bool → w300491 (g + r))) : Prop where
  mem : ∀ T ∈ 𝒯, ∀ j, T j ∈ w982834 g r
  w462907 : ∀ j γ, w419489 (ρ j γ) ∧ (π j γ).1 = w769232 (ρ j γ).1
  w006465 : ∀ γ, ∀ T ∈ 𝒯, (fun j => v089970 (ρ j γ).1 (T j)) ∈ 𝒯
  pure : w889322 π ((fun T j => v918804 (T j)) '' 𝒯)
  mon : ∀ T ∈ 𝒯, ∀ T' ∈ 𝒯, ∃ (n : ℕ) (c : Fin n → ℂ) (γ : Fin n → G), ∀ Y : v460876 (w354531 g r) ℚ, w155687 Y →
    let D := w779923 (w228578 (T false) (T true)) - w779923 (w228578 (T' false) (T' true))
    D * toC Y - toC Y * D = ∑ i, c i • toC (v886128 (w496204 (ρ false (γ i)).1 (ρ true (γ i)).1) * Y *
      v886128 (w496204 (ρ false (γ i))⁻¹.1 (ρ true (γ i))⁻¹.1) - Y)
def w753542 : Prop := ∀ g r (G : Type) [Group G] (ρ : Bool → G →* w467740 (g + r)) π 𝒯 (𝔲 : Sub r), w029817 ρ π 𝒯 → w886607 𝔲 → ∀ s ∈ 𝒯,
  ∃ 𝔞 : Lie (g + r), (∀ A, A ∈ 𝔞 ↔ ∀ γ, v886128 (ρ true γ).1 * A * v886128 (ρ true γ)⁻¹.1 ∈ w902915 𝔲 (s true)) ∧
    (∀ T ∈ 𝒯, w228282.w496948 𝔞 (T true)) ∧ w228282.v460018 𝔞 (s true) ⊆ w228282.v460018 (w240665 𝔲 (s true)) (s true) ∧
    ∀ A, w155687 A → A ∈ (w902915 𝔲 (s true)).normalizer → A ∈ w902915 𝔲 (s true)
def w811198 : Prop := ∀ g r (G : Type) [Group G] (ρ : Bool → G →* w467740 (g + r)) π 𝒯 (𝔲 : Sub r) b, w029817 ρ π 𝒯 → w886607 𝔲 →
  b ∈ w982834 g r → (fun _ => b) ∈ closure 𝒯 → ∀ s ∈ 𝒯,
  (∀ γ, w810138.w773707 (v886128 (ρ true γ * (ρ false γ)⁻¹).1) (w902915 𝔲 (s true)) (w902915 𝔲 (s true))) →
    ∀ T ∈ 𝒯, w779923 (T true) - w779923 (T false) ∈ v015092 (w902915 𝔲 (s true))
def w337528 : Prop := ∀ g r M (Y : ℕ), ∃ B : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* w467740 (g + r)) π 𝒯 (𝔲 : Sub r) b
  (κ : w467740 (g + r)) (N : ℕ) t, w029817 ρ π 𝒯 → w886607 𝔲 → w419489 κ → w488775 Y κ.1 → b ∈ w982834 g r →
  (fun j => cond j (v089970 κ.1 b) b) ∈ closure 𝒯 → ∀ a ∈ 𝒯, w117227 (w902915 ⊥ (w228578 (a false) (a true))) N →
  w591806 (w902915 ⊥ (w228578 (a false) (a true))).toSubmodule Y → (∀ T ∈ 𝒯, w228282.w668408 (w902915 ⊥ (w228578 (a false) (a true))) (w228578 (T false) (T true))) →
  ∀ s ∈ 𝒯, (∀ γ, w810138.w773707 (v886128 (ρ true γ * κ * (ρ false γ)⁻¹).1) (w902915 𝔲 (s false)) (w902915 𝔲 (s true))) →
    ∀ α : Bool → w467740 (g + r), (∀ j, w419489 (α j)) → (α true)⁻¹ * κ * α false ∈ w457624 g r M →
      v426013 (M := M) 𝔲 N B (v089970 (α false)⁻¹.1 (s false)) (v089970 (α true)⁻¹.1 (s true)) (.inl t)
def w854589 : Prop := ∀ g (𝔥 : Lie g) (τ : w300491 g) (ν : v460876 g ℚ), w810138.w668408 𝔥 τ → ν ∈ 𝔥.normalizer → w238469 ν → IsNilpotent ν → ν ≠ 0 →
  ∃ (𝔰 : Lie g) (ε : v460876 g ℚ), (∀ 𝔞 : Lie g, ν ∈ 𝔞 → w810138.v804134 τ ≤ 𝔞.normalizer → w810138.w457948 𝔥 τ = w810138.sd τ → 𝔰 ≤ 𝔞) ∧ 𝔰 ≤ 𝔥 ∧
    ε * ε = ε ∧ εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε ∧ ε ∈ Algebra.adjoin ℚ (𝔰 : Set (v460876 g ℚ)) ∧
    (∀ A ∈ 𝔥, A * ε = ε * A) ∧ (∀ A ∈ 𝔰, ε * A = A) ∧
    (∀ (κ : Type) (U : Submodule ℚ (Matrix (w613553 g) κ ℚ)), (∀ A ∈ 𝔰, ∀ v ∈ U, A * v ∈ U) → ∀ v ∈ U,
      ε * v ∈ Submodule.span ℚ {x | ∃ A ∈ 𝔰, ∃ w ∈ U, x = A * w}) ∧
    ∀ τ', w810138.w668408 𝔥 τ' → 0 < w810138.w457948 𝔰 τ' ∧ ∀ Y ∈ w398963 𝔥 ⊓ v034485 τ', toR ε * Y ∈ w398963 𝔰
def w576479 : Prop := ∀ g r, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* w467740 (g + r)) π 𝒯 (R : G) (N : ℕ), w029817 ρ π 𝒯 →
  ((ρ true R).1 - 1) * ((ρ true R).1 - 1) = 0 → w238469 ((ρ true R).1 - 1) → w769232 (ρ true R).1 ≠ 1 →
  ∀ a ∈ 𝒯, w117227 (w902915 ⊥ (w228578 (a false) (a true))) N → (∀ T ∈ 𝒯, w228282.w668408 (w902915 ⊥ (w228578 (a false) (a true))) (w228578 (T false) (T true))) →
  ∀ s ∈ 𝒯, (∀ γ, v886128 ((ρ true (γ * R * γ⁻¹)).1 - 1) ∈ (w902915 (w941953 r) (s true)).normalizer) → w908730 ((N + 2) ^ c) (s true)
def w844389 {d e : Type} (S : Set (w052118 (w354531 g r) d e)) : Set (Bool → w300491 (g + r)) := (fun p j => w210497 j p.2.1) '' S
def w483164 : Prop := ∀ (g r c₀ : ℕ) (d : Type) [Fintype d], ∃ c : ℕ, ∀ (X : ℕ) (e : Type) [Fintype e]
  (h : MvPolynomial (Option d) ℤ) (S : Set (w052118 (w354531 g r) (Option d) e)) Γ ρ, 2 ≤ X → MvPolynomial.X none ∣ h →
  w775528 c₀ X h S Γ ρ → ∃ s y n β w443008 T π, ∃ (A : Set Γ) (α : Bool → w467740 (g + r)), w369169 (w965520 h) S Γ ρ X s y n β w443008 T ∧
    w029817 ρ π (w844389 S) ∧ Submonoid.closure A = ⊤ ∧ (∀ j, w419489 (α j) ∧ ∀ γ ∈ A ∪ Set.range T,
      w488775 (2 ^ X ^ c) (α j * ρ j γ * (α j)⁻¹).1 ∧ w488775 (2 ^ X ^ c) (α j * (ρ j γ)⁻¹ * (α j)⁻¹).1) ∧
    (∀ i (κ : w467740 (g + r)) b, w419489 κ → w113782 (fun u => w210497 false (β i u).1) b → w113782 (fun u => w210497 true (β i u).1) (v089970 κ.1 b) →
      w488775 (2 ^ X ^ c) (α true * κ * (α false)⁻¹).1) ∧ ∃ a ∈ w844389 S, w117227 (w902915 ⊥ (w228578 (a false) (a true))) (X ^ c) ∧
      w591806 (w902915 ⊥ (w228578 (v089970 (α false).1 (a false)) (v089970 (α true).1 (a true)))).toSubmodule (2 ^ X ^ c) ∧
      ∀ P ∈ w844389 S, w228282.w668408 (w902915 ⊥ (w228578 (a false) (a true))) (w228578 (P false) (P true))
def w317388 : Prop := w810138.w527224.w700457 → w810138.w527224.w864606 → w573018 → w363719 → w297924 → w337528 → w576479 → w483164 → w520961

def w930260 : Prop := ∀ (k : w870640) [NumberField k], (∀ (ι : Type) (s : Finset ι) (P : ι → ValuationSubring ℂ → Prop) (t : ι → ℝ) Q,
    (∀ i ∈ s, w654877 k (P i) (t i)) → (∀ O, (∃ p : ℕ, p.Prime ∧ O.valuation (p : ℂ) < 1) → Q O → ∃ i ∈ s, P i O) →
      w654877 k Q (∑ i ∈ s, t i)) ∧
  (∀ N : ℕ, 0 < N → w654877 k (fun O => O.valuation (N : ℂ) < 1) (Real.log N)) ∧
  (∀ (x : k) (A : ℕ), x ≠ 0 → 0 < A → w654877 k (fun O => ∃ π : k, O.valuation (π : ℂ) < 1 ∧
    O.valuation (x : ℂ) ≤ O.valuation (π : ℂ) ^ A) (Height.logHeight₁ x / Module.finrank ℚ k / A)) ∧
  ∀ (k' : w870640) [NumberField k'] P t (e : ℕ), k ≤ k' → (w654877 k P t → w654877 k' P t) ∧
    (Module.finrank ℚ k' ≤ e * Module.finrank ℚ k → w654877 k' P t → w654877 k P (e * t))
def w404009 : Prop := ∀ (k : w870640) [NumberField k] (κ : Type) [Fintype κ] (y : κ → k) (z : k) (x : ℂ) (D M₀ : ℕ) (B : ℝ),
  x ≠ 0 → IsAlgebraic ℚ x → 1 ≤ B → 0 < M₀ →
  (∀ (O : ValuationSubring ℂ) (γ : O.ValueGroup), 1 ≤ γ → (∀ i, O.valuation (y i : ℂ) ≤ γ) → O.valuation x ≤ γ ^ D) →
  (∀ (σ : ℂ ≃+* ℂ) (ρ : ℝ), 1 ≤ ρ → (∀ i, ‖σ (y i)‖ ≤ ρ) → ‖σ x‖ ≤ B * ρ ^ D) →
  w654877 k (fun O => O.valuation (z : ℂ) < 1 ∧ ∀ O' : ValuationSubring ℂ, O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ) →
    O'.valuation x ≤ O'.valuation (z : ℂ) ^ M₀) ((Real.log B + D * ht y) / M₀)
def w861704 : Prop := ∀ g M, Lw g M → ∀ r (T : w300491 (g + r)) (k : w870640) [NumberField k] y (O : ValuationSubring ℂ) (π : k)
  (c : w570889 r → w529675 g M) (κ : w599178 r ℚ) (a : w892880 r → ℤ), w703009 M T k y → O.valuation (M : ℂ) = 1 → w704813 M T O →
  O.valuation (π : ℂ) < 1 → π ≠ 0 → κ.IsSymm → (∀ o c', O.valuation (w228282.co M T (o, c')) ≤ O.valuation (w228282.co M T (o, c o))) →
  (∀ o, w693447 κ o = a o ∧ O.valuation (w228282.co M T (some o, c (some o)) / w228282.co M T (none, c none)) = O.valuation (π : ℂ) ^ a o) →
    v602622 0 0 0 κ ∈ w228282.v804134 T
def w997940 : Prop := ∀ g r, ∃ c : ℕ, ∀ (X : ℝ) (𝔲 : Sub r), w886607 𝔲 → ∀ T ∈ w982834 g r, w908730 X T → w903345 𝔲 (⌊(X + 2) ^ c⌋₊) T
def w794536 : Prop := ∀ g, w143928 fun M => ∀ r, ∃ c : ℕ, ∀ (X : ℝ) (T : w300491 (g + r)) (k : w870640) [NumberField k] y, 2 ≤ X →
  w703009 M T k y → w908730 X T → ∃ g₀ < g, ∃ (T₀ : w300491 (g₀ + r)) (w200115 : Sub r) (k₀ : w870640) (_ : NumberField k₀) (y₀ : _ → k₀), k ≤ k₀ ∧
    (Module.finrank ℚ k₀ : ℝ) ≤ X ^ c * Module.finrank ℚ k ∧ w703009 M T₀ k₀ y₀ ∧ ht y₀ ≤ X ^ c * (ht y + 1) ∧ w886607 w200115 ∧
    ∀ (σ : ℂ ≃+* ℂ) T' w284486 𝔲 (Y : ℝ), w886607 𝔲 → σ (w642562.w882505 M) = w642562.w882505 M → F.v089376 (w982834 g r) (w228282.co M) σ T T' →
      F.v089376 (w982834 g₀ r) (w228282.co M) σ T₀ w284486 → w775760 (𝔲 ⊔ w200115) Y w284486 T₀ → w775760 𝔲 ((X + Y) ^ c) T' T
def w380013 : Prop := ∀ g, w143928 (Lw g)
def w731021 : Prop := w380013 → w930260 → w861704 → w971503 → w701186 → w907858 → w008834 → w537219 → w363719 → w690693 → w962156 → w805654
def w190361 : Prop := w380013 → w930260 → w475022 → w101002 → w997940 → w794536 → w805654 → w294783 → w217989
end w228282.w642562
