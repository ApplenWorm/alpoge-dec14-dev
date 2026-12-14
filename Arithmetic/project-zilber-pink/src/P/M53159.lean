import P.M58304
import P.M18356
set_option autoImplicit false
noncomputable section
namespace w228282.w642562
open Matrix Complex w810138 NumberField Filter Topology
open w810138.w468798 (w541248 sym w052118 v996760 w925139 v017302 w468274)
open w810138.w250134 (w455416 w377109 v436134 val w059768 v827334 v405171 v795985 w357067 w418758)
open w810138.w527224 (v574918 v657442 v458770 v229546 w977481 w590911 w385141 w488775 v074912 w965520 v132272 w364621 w080832 v782116 w617739 w022443 w046834 v163401 w889322 v968609 w688599 w849500 w383030 v166931)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M m : ℕ}
open w299695 (E w524132)

def w634713 (j b : ℕ) (g r M : ℕ) (P : w300491 (g + r) → w300491 (g + r) → ValuationSubring ℂ → Prop) : Prop :=
  ∃ c : ℕ, c ≤ b ∧ ∀ A : ℝ, 2 ≤ A → ∃ B : ℕ, B ≤ E j (b + ⌈A⌉₊) ∧
  ∀ (𝔲 : Sub r) (T T' : w300491 (g + r)) (k : w870640) [NumberField k] y y', w886607 𝔲 →
    w703009 M T k y → w703009 M T' k y' →
    (w654877 k (fun O => w337852 (w022064 (w228282.co M T)) (w022064 (w228282.co M T')) O ∧ P T T' O) (ht y / A + A ^ c) ∨ w775760 𝔲 (A ^ c) T T') ∧
    (w654877 k (fun O => w337852 (w022064 (w228282.co M T)) (w022064 (w228282.co M T')) O ∧ P T T' O ∧
      (T' ∉ w059429 (w457624 g r M) (w228282.v460018 (v482476 g 𝔲) T) ∨ v261831 M 𝔲 T' O)) (ht y / A + A ^ c) ∨ w903345 𝔲 B T')
def w293906 (g r M b : ℕ) : Prop := ∀ m n, ∀ R₀ : ℕ, w524132 R₀ → b ≤ R₀ → m ≤ R₀ → n ≤ R₀ → ∃ C c : ℕ, C ≤ E 10 R₀ ∧ c ≤ E 10 R₀ ∧
  ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : w611616 g r M m) c₀ t T₁ T₂ S X Z (T : Fin (n + 1) → 𝕃) ξ ev N,
  w063846 I C t S X Z T ξ ev N → w588642 I c₀ T₁ T₂ S → X ^ c ≤ Z → ∃ J 𝒮 Γ ρ, w351293 I c₀ T ξ c (X ^ c) J 𝒮 Γ ρ ∧
    ∃ p ∈ 𝒮, p.1 = w364621 (fun i => val ev (T i)) ∧ w210497 false p.2.1 = T₁ ∧ w210497 true p.2.1 = T₂ ∧ p.2.2 = S
def w137806 : Prop := ∀ g r M (Y : ℕ), ∀ R₀ : ℕ, w524132 R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → Y ≤ R₀ → ∃ B : ℕ, B ≤ E 20 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* w467740 (g + r)) π 𝒯 (𝔲 : Sub r) b
  (κ : w467740 (g + r)) (N : ℕ) t, w029817 ρ π 𝒯 → w886607 𝔲 → w419489 κ → w488775 Y κ.1 → b ∈ w982834 g r →
  (fun j => cond j (v089970 κ.1 b) b) ∈ closure 𝒯 → ∀ a ∈ 𝒯, w117227 (w902915 ⊥ (w228578 (a false) (a true))) N →
  w591806 (w902915 ⊥ (w228578 (a false) (a true))).toSubmodule Y → (∀ T ∈ 𝒯, w228282.w668408 (w902915 ⊥ (w228578 (a false) (a true))) (w228578 (T false) (T true))) →
  ∀ s ∈ 𝒯, (∀ γ, w810138.w773707 (v886128 (ρ true γ * κ * (ρ false γ)⁻¹).1) (w902915 𝔲 (s false)) (w902915 𝔲 (s true))) →
    ∀ α : Bool → w467740 (g + r), (∀ j, w419489 (α j)) → (α true)⁻¹ * κ * α false ∈ w457624 g r M →
      v426013 (M := M) 𝔲 N B (v089970 (α false)⁻¹.1 (s false)) (v089970 (α true)⁻¹.1 (s true)) (.inl t)
def w941161 : Prop := ∀ (p : Type) [Fintype p], ∀ R₀ : ℕ, w524132 R₀ → Fintype.card p ≤ R₀ → ∃ c : ℕ, c ≤ E 3 R₀ ∧
  ∀ (G : Type) [Group G] (y : G → p → ℤ) (A : Set G) (K : ℕ) (B : ℝ),
  Submonoid.closure A = ⊤ → w810138.w527224.w619806 y → 2 ≤ B → (∀ k γ, v968609 A k γ → ∀ i, |(y γ i : ℝ)| ≤ B ^ (k + 1)) →
  ∃ w219439 : ℕ, 0 < w219439 ∧ (w219439 : ℝ) ≤ B ^ (K + 2) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ w219439 → ∀ φ : (p → ℤ) →+ ℤ, (∀ γ, φ (y γ) = 0) ∨
    ∃ j : ℕ, w046834 K c fun γ => ∃ γ', ∃ s : ℤ, (∀ i, (l : ℤ) ∣ y γ i - s * y γ' i) ∧ (l : ℤ) ^ (j + 1) ∣ φ (y γ')
def w063459 : Prop := ∀ g r, ∀ R₀ : ℕ, w524132 R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ E 20 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* w467740 (g + r)) π 𝒯 (R : G) (N : ℕ), w029817 ρ π 𝒯 →
  ((ρ true R).1 - 1) * ((ρ true R).1 - 1) = 0 → w238469 ((ρ true R).1 - 1) → w769232 (ρ true R).1 ≠ 1 →
  ∀ a ∈ 𝒯, w117227 (w902915 ⊥ (w228578 (a false) (a true))) N → (∀ T ∈ 𝒯, w228282.w668408 (w902915 ⊥ (w228578 (a false) (a true))) (w228578 (T false) (T true))) →
  ∀ s ∈ 𝒯, (∀ γ, v886128 ((ρ true (γ * R * γ⁻¹)).1 - 1) ∈ (w902915 (w941953 r) (s true)).normalizer) → w908730 ((N + 2) ^ c) (s true)
def w299911 : Prop := ∀ (g r c₀ : ℕ) (d : Type) [Fintype d], ∀ R₀ : ℕ, w524132 R₀ → g ≤ R₀ → r ≤ R₀ → c₀ ≤ R₀ → Fintype.card d ≤ R₀ → ∃ c : ℕ, c ≤ E 40 R₀ ∧
  ∀ (X : ℕ) (e : Type) [Fintype e]
  (h : MvPolynomial (Option d) ℤ) (S : Set (w052118 (w354531 g r) (Option d) e)) Γ ρ, 2 ≤ X → MvPolynomial.X none ∣ h →
  w775528 c₀ X h S Γ ρ → ∃ s y n β w443008 T π, ∃ (A : Set Γ) (α : Bool → w467740 (g + r)), w369169 (w965520 h) S Γ ρ X s y n β w443008 T ∧
    w029817 ρ π (w844389 S) ∧ Submonoid.closure A = ⊤ ∧ (∀ j, w419489 (α j) ∧ ∀ γ ∈ A ∪ Set.range T,
      w488775 (2 ^ X ^ c) (α j * ρ j γ * (α j)⁻¹).1 ∧ w488775 (2 ^ X ^ c) (α j * (ρ j γ)⁻¹ * (α j)⁻¹).1) ∧
    (∀ i (κ : w467740 (g + r)) b, w419489 κ → w113782 (fun u => w210497 false (β i u).1) b → w113782 (fun u => w210497 true (β i u).1) (v089970 κ.1 b) →
      w488775 (2 ^ X ^ c) (α true * κ * (α false)⁻¹).1) ∧ ∃ a ∈ w844389 S, w117227 (w902915 ⊥ (w228578 (a false) (a true))) (X ^ c) ∧
      w591806 (w902915 ⊥ (w228578 (v089970 (α false).1 (a false)) (v089970 (α true).1 (a true)))).toSubmodule (2 ^ X ^ c) ∧
      ∀ P ∈ w844389 S, w228282.w668408 (w902915 ⊥ (w228578 (a false) (a true))) (w228578 (P false) (P true))
def w096828 : Prop := ∀ g r, ∀ R₀ : ℕ, w524132 R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ E 2 R₀ ∧
  ∀ (X : ℝ) (𝔲 : Sub r), w886607 𝔲 → ∀ T ∈ w982834 g r, w908730 X T → w903345 𝔲 (⌊(X + 2) ^ c⌋₊) T
def w347178 : Prop := ∀ (g r M c₀ : ℕ) (d : Type) [Fintype d], ∀ R₀ : ℕ, w524132 R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → c₀ ≤ R₀ → Fintype.card d ≤ R₀ → ∃ c : ℕ, c ≤ E 42 R₀ ∧
  ∀ X : ℕ, 2 ≤ X → ∃ B : ℕ, B ≤ E 21 (E 42 R₀ + X) ∧ ∀ (e : Type) [Fintype e]
  (h : MvPolynomial (Option d) ℤ) (S : Set (w052118 (w354531 g r) (Option d) e)) Γ ρ, MvPolynomial.X none ∣ h → w775528 c₀ X h S Γ ρ →
  ∃ s y n β w443008 T, w369169 (w965520 h) S Γ ρ X s y n β w443008 T ∧ ∀ (K : ℕ) (κ : Fin n → w467740 (g + r)) (t : w642718 g r M), ∃ w219439 : ℕ, 0 < w219439 ∧
    (w219439 : ℝ) ≤ Real.exp ((X + K) ^ c) ∧ ∀ p ∈ S, ∀ 𝔲 : Sub r, w886607 𝔲 →
      Module.finrank ℚ (w902915 𝔲 (w210497 false p.2.1)) = Module.finrank ℚ (w902915 𝔲 (w210497 true p.2.1)) →
      v426013 𝔲 (X ^ c) B (w210497 false p.2.1) (w210497 true p.2.1) t ∨ ∀ l : ℕ, l.Prime → ¬ l ∣ w219439 → ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ i,
        w931005 ρ (fun u => (β i u).1) (κ i) (T i) t → w046834 K c fun γ : Γ => ∃ γ', w249114 l t.isLeft (w691979 ρ (κ i) (T i) γ t)
          (w691979 ρ (κ i) (T i) γ' t) ∧ v549765 (l ^ n₀) 𝔲 (w210497 false p.2.1) (w210497 true p.2.1) t (w691979 ρ (κ i) (T i) γ' t)
def w566166 : Prop := ∀ g r M m n, Lw g M → ∀ R₀ : ℕ, w524132 R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → m ≤ R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ E 3 R₀ ∧
  ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : w611616 g r M m) c₀ C t S X Z (T : Fin (n + 1) → 𝕃) ξ ev N
  (G : w892023 g r 𝕃) (L : ℕ), w063846 I C t S X Z T ξ ev N → Odd L → G.v364617 I c₀ ξ → (∀ k, G.ζ L k ∈ w455416 T) ∧
  (∀ a, w720778 L a → ∀ e, (t.isLeft ∨ X ^ c ≤ e) → (2 * N) ^ X ^ c * T 0 ^ e * G.U L a ∈ w455416 T ∧
    (2 * N) ^ X ^ c * T 0 ^ e * G.U' L a ∈ w455416 T) ∧ FiniteDimensional (v436134 T) (G.K L T ξ) ∧
  Module.finrank (v436134 T) (G.K L T ξ) ≤ (X + L) ^ c ∧ (∀ l, l ∣ L → G.K l T ξ ≤ G.K L T ξ) ∧
  ∃ (κ : Type) (_ : Fintype κ) (x : κ → 𝕃), Fintype.card κ ≤ (X + L) ^ c ∧
    G.K L T ξ = IntermediateField.adjoin (v436134 T) (Set.range x) ∧ ∀ i, w357067 T (x i) (X ^ c) (2 ^ X ^ c)
def w634937 : Prop := ∀ g r M m n, Lw g M → ∀ R₀ : ℕ, w524132 R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → m ≤ R₀ → n ≤ R₀ → w293906 g r M R₀ →
  ∃ C c : ℕ, C ≤ E 10 R₀ ∧ c ≤ E 54 R₀ ∧ ∀ X : ℕ, ∃ B : ℕ, B ≤ E 22 (E 54 R₀ + X) ∧
  ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : w611616 g r M m) c₀ t T₁ T₂ S Z
  (T : Fin (n + 1) → 𝕃) ξ ev N 𝔲 (K : ℕ), w063846 I C t S X Z T ξ ev N → w588642 I c₀ T₁ T₂ S → X ^ c ≤ Z → w886607 𝔲 →
  Module.finrank ℚ (w902915 𝔲 T₁) = Module.finrank ℚ (w902915 𝔲 T₂) → v426013 𝔲 (X ^ c) B T₁ T₂ t ∨
  ∃ (J : MvPolynomial (Fin (n + 1)) ℤ) (w219439 : ℕ), ¬ MvPolynomial.X 0 ∣ J ∧ J.totalDegree ≤ X ^ c ∧ 0 < w219439 ∧
    w219439 ≤ 2 ^ (X + K) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ w219439 → X ^ c < l → ∃ (n₀ e : ℕ) (G : w892023 g r 𝕃) (w521630 : w377109 T →+* ℂ)
      (O : ValuationSubring 𝕃) (𝓑 : Finset (G.K l T ξ →ₐ[v436134 T] 𝕃)), 0 < n₀ ∧ w063846 I C t S X Z T ξ w521630 N ∧ G.v364617 I c₀ ξ ∧
      G.w186797 c₀ (T 0) e (l ^ n₀) (val w521630) T₁ T₂ ∧
      (∀ a, w720778 (l ^ n₀) a → T 0 ^ e * G.U (l ^ n₀) a ∈ w377109 T ∧ T 0 ^ e * G.U' (l ^ n₀) a ∈ w377109 T) ∧
      v405171 T (G.K l T ξ) (T 0 * MvPolynomial.aeval T J) ∧ w250134.Over (w059768 T) (MvPolynomial.X 0) O ∧
      𝓑.card * K ≤ X ^ c * Module.finrank (v436134 T) (G.K l T ξ) ∧ v795985 O 𝓑 ∧ ∀ σ : 𝕃 ≃ₐ[v436134 T] 𝕃, O.valuation (σ (ξ I.z)) < 1 →
        (t.isLeft → w870515 (l ^ n₀) (ξ I.ζ) (G.U (l ^ n₀)) (G.U' (l ^ n₀)) (w810138.w527224.v132842 O σ) M) ∧
        (v747052 (l ^ n₀) (v549765 (l ^ n₀) 𝔲 T₁ T₂ t) (ξ I.ζ) (ξ I.z) (G.U (l ^ n₀)) (G.U' (l ^ n₀)) (w810138.w527224.v132842 O σ) t → v163401 (G.K l T ξ) σ ∈ 𝓑)
def w002197 : Prop := ∀ g r M m, Lw g M → ∀ R₀ : ℕ, w524132 R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → m ≤ R₀ → w293906 g r M R₀ →
  ∃ C c : ℕ, C ≤ E 11 R₀ ∧ c ≤ E 66 R₀ ∧ ∀ P : ℕ, 2 ≤ P → ∃ B : ℕ, B ≤ E 25 (E 66 R₀ + P) ∧
  ∀ (I : w611616 g r M m) (c₀ : w529675 g M) t
  (T T' : w300491 (g + r)) (𝔲 : Sub r) (k : w870640) [NumberField k] (y : Fin m → k), w588642 I c₀ T T' (fun i => y i) → Is I C P y t →
  y I.z ≠ 0 → w886607 𝔲 → Module.finrank ℚ (w902915 𝔲 T) = Module.finrank ℚ (w902915 𝔲 T') → v426013 𝔲 (P ^ c) B T T' t ∨
    w654877 k (fun O => (∀ i, (y i : ℂ) ∈ O) ∧ O.valuation (y I.z : ℂ) < 1 ∧ ∀ O' : ValuationSubring ℂ,
      O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ) → ∀ l n : ℕ, l.Prime → P + M + 2 * (g + r) < l → 0 < n →
        O'.valuation (l : ℂ) = 1 → w902096 (l ^ n) (v549765 (l ^ n) 𝔲 T T' t) (y I.ζ : ℂ) (y I.z : ℂ) (w204465 (l ^ n) c₀ T)
          (w204465 (l ^ n) c₀ T') O' t) (ht y / P + P ^ c)
def w376138 : Prop := ∀ g M, Lw g M → ∀ r, ∀ R₀ : ℕ, w524132 R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → w293906 g r M R₀ → ∃ c : ℕ, c ≤ E 70 R₀ ∧
  ∀ A : ℝ, 2 ≤ A → ∀ (T : w300491 (g + r)) (k : w870640) [NumberField k] y,
  w703009 M T k y → w654877 k (fun O => ¬ w704813 M T O) (ht y / A + A ^ c) ∨ w908730 (A ^ c) T
def w339482 : Prop := ∀ g M, Lw g M → ∀ r, ∀ R₀ : ℕ, w524132 R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → w293906 g r M R₀ →
  w634713 27 (E 70 R₀) g r M fun _ T' O => w704813 M T' O ∧ ¬ v261831 M ⊥ T' O
end w228282.w642562
