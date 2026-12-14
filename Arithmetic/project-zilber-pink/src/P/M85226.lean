import P.M17130
import P.M20087
import P.M88753

set_option autoImplicit false
noncomputable section
namespace w228282.w642562
open Matrix Complex w810138 NumberField Filter Topology
open w810138.w468798 (w541248 sym w052118 v996760 w925139 v017302 w468274)
open w810138.w250134 (w455416 w377109 v436134 val w059768 v827334 v405171 v795985)
open w810138.w527224 (v574918 v657442 w977481 w590911 w385141 w488775 v074912 w965520 v132272 w364621 w080832 v782116 w617739 w022443 w046834 v163401 v132842 w889322)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M m : ℕ}

def w941953 (r : ℕ) : Sub r := Submodule.span ℚ {S | S.IsSymm}
def w902915 (𝔲 : Sub r) (T : w300491 (g + r)) : Lie (g + r) := (w240665 𝔲 T).normalizer ⊓ LieSubalgebra.lieSpan ℚ _ {A | w155687 A}
def w603488 (g M : ℕ) : Prop := ∀ r, ∃ c : ℕ, ∀ (T : w300491 (g + r)) (k : w870640) [NumberField k] y, w703009 M T k y →
  ∃ N : ℕ, w117227 (w902915 ⊥ T) N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + ht y + 2) ^ c
def w110939 : Prop := ∀ g, w143928 (w603488 g)
def Lw (g M : ℕ) : Prop := 64 ∣ M ∧ (∀ G, G = g ∨ G = g + g → ∃ c 𝒯, w767388 G M c 𝒯 ∧ ∀ U, U ∈ 𝒯 ↔ w590911 U) ∧ w603488 (g + g) M
def w661643 {G : ℕ} (L : ℕ) (𝔥 w643958 : Lie G) (u : v460876 G ℤ) : Prop :=
  ∀ A, v886128 A ∈ 𝔥 → ∃ B, v886128 B ∈ w643958 ∧ w217070 L (u * A) (B * u)
def w761908 {G : ℕ} (L : ℕ) (𝔥 : Lie G) (N : v460876 G ℤ) : Prop := ∀ A, v886128 A ∈ 𝔥 → ∃ B, v886128 B ∈ 𝔥 ∧ w217070 L (N * A - A * N) B
def w460226 : Prop := ∀ g r σ (T T' : w300491 (g + r)) u (𝔲 : Sub r), w219914 σ T T' u → w886607 𝔲 →
  Module.finrank ℚ (w902915 𝔲 T) = Module.finrank ℚ (w902915 𝔲 T') ∧ ∀ L, 0 < L → w661643 L (w902915 𝔲 T) (w902915 𝔲 T') (u L)
def v468098 (N : ℕ) (T : w300491 (g + r)) : Prop := ∃ (e : v460876 g ℤ) (𝔨 : Lie g) (B : Submodule ℚ (w228282.w772616 g r ℚ)) (v₀ : w228282.w772616 g r ℤ),
  0 < N ∧ e * e = N • e ∧ eᵀ * J (Fin g) ℤ = J (Fin g) ℤ * e ∧ w488775 (N ^ 2) e ∧ w488775 (N ^ 2) v₀ ∧ w522554 𝔨 ∧
  w591806 𝔨.toSubmodule N ∧ w591806 B N ∧ (∀ A ∈ 𝔨, v886128 e * A = N • A ∧ ∀ b ∈ B, A * b ∈ B) ∧
  (∀ b ∈ B, v886128 e * b = N • b ∧ v602622 0 0 b 0 ∈ w240665 (w941953 r) T) ∧ toR (v886128 e) * w040329 (v918804 T) ∈ w398963 𝔨 ∧
  toR (v886128 e) * w340883 T - v₀.map Int.cast ∈ w821985 ℝ B ∧ w810138.v460018 𝔨 (v918804 T) ⊆ w810138.v460018 (w810138.v804134 (v918804 T)) (v918804 T) ∧
  ∃ τ' ∈ w810138.v460018 𝔨 (v918804 T), τ' ≠ v918804 T
def w908730 (X : ℝ) (T : w300491 (g + r)) : Prop := ∃ (γ : w467740 (g + r)) (N : ℕ), w419489 γ ∧ (N : ℝ) ≤ X ∧ v468098 N (v089970 γ.1 T)
def w294783 : Prop := ∀ g M, Lw g M → ∀ r, ∃ c : ℕ, ∀ A : ℝ, 2 ≤ A → ∀ (T : w300491 (g + r)) (k : w870640) [NumberField k] y,
  w703009 M T k y → w654877 k (fun O => ¬ w704813 M T O) (ht y / A + A ^ c) ∨ w908730 (A ^ c) T

def w204465 (L : ℕ) (c₀ : w529675 g M) (T : w300491 (g + r)) (y : v574918 (g + r)) : ℂ :=
  v956908 T (fun i => (y i : ℚ) / (4 * L)) / w228282.co M T (none, c₀)
def w433119 (L : ℕ) (y : v574918 (g + r)) : Prop := ∃ (o : w570889 r) (μ : ℤ), |μ| ≤ L ∧ ∀ j, (y (.inr (Fin.natAdd g j)) : ℚ) = μ * v821038 o j
def w720778 (L : ℕ) (y : v574918 (g + r)) : Prop := ∃ a, w433119 L a ∧ ∀ j, y (.inr (Fin.natAdd g j)) = 4 * a (.inr (Fin.natAdd g j))
def v504839 (η : v574918 g) : v574918 (g + r) := Sum.elim η 0 ∘ (w694113 g r).symm
structure w611616 (g r M m : ℕ) where
  (z ζ χ χ' : Fin m)
  (u u' ρ ρ' : w247873 g r M → Fin m)
abbrev w642718 (g r M : ℕ) := (Finset (w247873 g r M) × w247873 g r M) ⊕ (Finset (w247873 g r M) × (w247873 g r M → ℕ) × w529675 g M)
def w161086 (U : Finset (w247873 g r M)) : Prop := (∃ U₀, w590911 U₀ ∧ ∀ c ∈ U₀, (none, c) ∈ U) ∧ ∀ o, ∃ c, (o, c) ∈ U
def Is {F : Type} [CommRing F] (I : w611616 g r M m) (C X : ℕ) (ξ : Fin m → F) : w642718 g r M → Prop
  | .inl (U, c₁) => w161086 U ∧ ξ I.χ * ∏ c ∈ U, ξ (I.u c) = 1 ∧ ξ I.χ' * ∏ c ∈ U, ξ (I.u' c) = 1 ∧
      ξ I.z = ξ (I.u c₁) - ξ (I.u' c₁) ∧ ∀ c, ξ (I.u c) - ξ (I.u' c) = ξ I.z * ξ (I.ρ c)
  | .inr (Z, a, c₁) => (none, c₁) ∉ Z ∧ 0 < a (none, c₁) ∧ (∀ c, a c ≤ X) ∧ ξ I.z = ξ (I.u (none, c₁)) ∧
      (∀ c, ξ (I.u' c) = ξ (I.u c)) ∧ (∀ c ∈ Z, ξ (I.u c) = 0) ∧
      (∀ c ∉ Z, ξ (I.u c) ^ a (none, c₁) = ξ I.z ^ a c * ξ (I.ρ c) ∧ ξ (I.ρ c) * ξ (I.ρ' c) = 1) ∧
      (∃ U, w161086 U ∧ Disjoint U Z) ∧ (∃ b : v574918 g, ∀ c, w810138.w527224.w263970 b c → (none, c) ∈ Z ∨ 0 < a (none, c)) ∧
      ∃ N₀ : ℕ, ∀ c ∉ Z, C * |(a c : ℚ) - N₀ * a (none, c₁) * (v821038 c.1 ⬝ᵥ v821038 c.1)| ≤ N₀
def w588642 (I : w611616 g r M m) (c₀ : w529675 g M) (T T' : w300491 (g + r)) (ξ : Fin m → ℂ) : Prop :=
  T ∈ w982834 g r ∧ T' ∈ w982834 g r ∧ w228282.co M T (none, c₀) ≠ 0 ∧ w228282.co M T' (none, c₀) ≠ 0 ∧ ξ I.ζ = w642562.w882505 M ∧
    ∀ c, ξ (I.u c) = F.v343061 (w228282.co M) (none, c₀) T c ∧ ξ (I.u' c) = F.v343061 (w228282.co M) (none, c₀) T' c
section
variable {F : Type} [Field F] (L : ℕ) (𝓗 : v460876 (g + r) ℤ → Prop) (ω z : F) (U U' : v574918 (g + r) → F) (O : ValuationSubring F)
def v667774 (a : v460876 (g + r) ℤ) : Prop := ∃ k : ℕ, ∀ x, w720778 L x → O.valuation (U x - ω ^ k * U' (a *ᵥ x)) < 1
def v568754 (M : ℕ) (γ : w467740 (g + r)) : Prop := γ ∈ w457624 g r M ∧ w217070 32 (w769232 γ.1) 1
def w870515 (M : ℕ) : Prop := ∃ γ, v568754 M γ ∧ v667774 L ω U U' O γ.1
def w685173 (N : v460876 (g + r) ℤ) : Prop :=
  w385141 L (Nᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * N) ∧ ∀ j i, (L : ℤ) ∣ (N *ᵥ low ℤ g j) i
def w405956 (a : v574918 (g + r)) (η : v574918 g) (D : ℕ) (k : ℤ) : Prop :=
  0 < D ∧ O.valuation (U ((4 : ℤ) • a + (2 * L : ℤ) • v504839 η)) ^ D = O.valuation z ^ k
def w993658 (N : v460876 (g + r) ℤ) (s : ℤ) (a : v574918 (g + r)) (D : ℕ) (k : ℤ) : Prop :=
  ∃ b t : ℤ, IsCoprime t L ∧ t * (s * L ^ 2 * k - D * v657442 (N *ᵥ a) a) = D * L * b
def v747052 : w642718 g r M → Prop
  | .inl _ => ∃ γ, v568754 M γ ∧ v667774 L ω U U' O γ.1 ∧ 𝓗 γ.1
  | .inr _ => ∃ N, ∃ s : ℤ, IsCoprime s L ∧ w685173 L N ∧ 𝓗 N ∧ ∀ a, w433119 L a → ∃ η D k, w405956 L z U' O a η D k ∧ w993658 L N s a D k
def w902096 : w642718 g r M → Prop
  | .inl _ => ∀ γ, v568754 M γ → v667774 L ω U U' O γ.1 → 𝓗 γ.1
  | .inr _ => ∃ N, ∃ s : ℤ, IsCoprime s L ∧ w685173 L N ∧ 𝓗 N ∧ ∀ a η D k, w433119 L a → w405956 L z U' O a η D k → w993658 L N s a D k
end
def v549765 (L : ℕ) (𝔲 : Sub r) (T T' : w300491 (g + r)) : w642718 g r M → v460876 (g + r) ℤ → Prop
  | .inl _ => w661643 L (w902915 𝔲 T) (w902915 𝔲 T')
  | .inr _ => w761908 L (w902915 (w941953 r) T')
def v426013 (𝔲 : Sub r) (Y : ℝ) (B : ℕ) (T T' : w300491 (g + r)) : w642718 g r M → Prop
  | .inl _ => w775760 𝔲 Y T T' ∧ ∃ 𝔫, w228282.w496948 𝔫 T' ∧ (∀ A ∈ 𝔫, ∀ j, A *ᵥ low ℚ g j = 0) ∧ w117227 𝔫 B ∧
      w228282.v460018 𝔫 T' ⊆ w228282.v460018 (w240665 𝔲 T') T' ∧ T ∈ w059429 (w457624 g r M) (w228282.v460018 𝔫 T')
  | .inr _ => w908730 Y T'
def w510955 : Prop := ∀ g r M m, Lw g M → ∃ C c : ℕ, ∀ P : ℕ, 2 ≤ P → ∃ B : ℕ, ∀ (I : w611616 g r M m) (c₀ : w529675 g M) t
  (T T' : w300491 (g + r)) (𝔲 : Sub r) (k : w870640) [NumberField k] (y : Fin m → k), w588642 I c₀ T T' (fun i => y i) → Is I C P y t →
  y I.z ≠ 0 → w886607 𝔲 → Module.finrank ℚ (w902915 𝔲 T) = Module.finrank ℚ (w902915 𝔲 T') → v426013 𝔲 (P ^ c) B T T' t ∨
    w654877 k (fun O => (∀ i, (y i : ℂ) ∈ O) ∧ O.valuation (y I.z : ℂ) < 1 ∧ ∀ O' : ValuationSubring ℂ,
      O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ) → ∀ l n : ℕ, l.Prime → P + M + 2 * (g + r) < l → 0 < n →
        O'.valuation (l : ℂ) = 1 → w902096 (l ^ n) (v549765 (l ^ n) 𝔲 T T' t) (y I.ζ : ℂ) (y I.z : ℂ) (w204465 (l ^ n) c₀ T)
          (w204465 (l ^ n) c₀ T') O' t) (ht y / P + P ^ c)

abbrev w354531 (g r : ℕ) := (g + g) + (r + r)
def w899098 (j : Bool) (i : Fin (g + r)) : Fin (w354531 g r) := w573246 g r g r (cond j (.inr i) (.inl i))
def w210497 (j : Bool) (v : w541248 (w354531 g r)) : w300491 (g + r) := (sym v).submatrix (w899098 j) (w899098 j)
structure w775528 {d e : Type} [Fintype d] [Fintype e] (c₀ : ℕ) (X : ℝ) (h : MvPolynomial d ℤ) (S : Set (w052118 (w354531 g r) d e))
    (Γ : Subgroup (w467740 (w354531 g r))) (ρ : Bool → Γ →* w467740 (g + r)) : Prop where
  size : v074912 X h
  w511153 : w925139 (w965520 h) S Γ
  conn : IsConnected S
  w683382 : ∀ p ∈ S, sym p.2.1 ∈ w982834 (g + g) (r + r) ∧ sym p.2.1 = w228578 (w210497 false p.2.1) (w210497 true p.2.1)
  grp : ∀ γ : Γ, γ.1.1 = w496204 (ρ false γ).1 (ρ true γ).1 ∧ w217070 4 γ.1.1 1 ∧ ∀ j, w419489 (ρ j γ)
  w312549 : w080832 X S Γ
  low : ∀ p ∈ S, ∀ R : ℝ, 1 ≤ R → ‖p.1‖ ≤ Real.exp R → ∀ j,
    ((w833695 (w210497 j p.2.1)).map im + (X * R) • (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef
  two : ∃ C : ℝ, ∀ p ∈ S, ∀ R : ℝ, 1 ≤ R → ‖p.1‖ ≤ Real.exp R → Real.exp (-R) ≤ ‖MvPolynomial.eval p.1 (w965520 h)‖ →
    ∀ j i i', |(w833695 (w210497 j p.2.1) i i').im| ≤ C * R
  w365333 : ∀ Z : ℝ, 0 ≤ Z → ∀ p ∈ S, w022443 Z p.1 → (∃ N : ℕ, w117227 (w902915 ⊥ (sym p.2.1 : w300491 (w354531 g r))) N ∧ (N : ℝ) ≤ (X + Z) ^ c₀) ∧
    ∀ j, ∃ α : w467740 (g + r), w419489 α ∧ w488775 (Real.exp ((X + Z) ^ c₀)) (w779923 (v089970 α.1 (w210497 j p.2.1)))
def w113782 (β : ℂ → w300491 (g + r)) (b : w300491 (g + r)) : Prop := b ∈ w982834 g r ∧ Tendsto (fun y : ℝ => β (y * I)) atTop (𝓝 b)
def w593665 (β : ℂ → w300491 (g + r)) : Prop :=
  ∃ B : ℝ, ∃ᶠ y : ℝ in atTop, ∃ γ : w467740 (g + r), w419489 γ ∧ w488775 B (w779923 (v089970 γ.1 (β (y * I))))
structure w369169 {d e : Type} [Fintype e] (h : MvPolynomial (Option d) ℂ) (S : Set (w052118 (w354531 g r) (Option d) e))
    (Γ : Subgroup (w467740 (w354531 g r))) (ρ : Bool → Γ →* w467740 (g + r)) (X s : ℝ) (y : d → ℂ) (n : ℕ)
    (β : Fin n → ℂ → v996760 (w354531 g r) e) (w443008 : Fin n → ℕ) (T : Fin n → Γ) : Prop where
  ind : AlgebraicIndependent ℚ y
  pos : 0 < s
  ne : ∀ u ∈ v017302, MvPolynomial.eval (w617739 s y u) h ≠ 0
  card : (n : ℝ) ≤ X
  w059037 : ∀ i, v782116 S s y (β i)
  all : ∀ β', v782116 S s y β' → ∃ i, ∃ γ ∈ Γ, ∀ u ∈ v017302, β' u = w468274 γ (β i u)
  w668957 : ∀ u ∈ v017302, ∀ q, (w617739 s y u, q) ∈ S → ∃ β', v782116 S s y β' ∧ β' u = q
  w443008 : ∀ i, 0 < w443008 i ∧ (w443008 i : ℝ) ≤ X ∧ ∀ u ∈ v017302, β i (u + w443008 i) = w468274 (T i).1 (β i u)
  w317477 : ∀ i j, ((ρ j (T i)).1 - 1) * ((ρ j (T i)).1 - 1) = 0 ∧ w238469 ((ρ j (T i)).1 - 1)
  lim : ∀ i j, (w593665 (fun u => w210497 j (β i u).1) → ∃ b, w113782 (fun u => w210497 j (β i u).1) b) ∧
    (w769232 (ρ j (T i)).1 = 1 → ∃ b ∈ w499241 g, Tendsto (fun y : ℝ => v918804 (w210497 j (β i (y * I)).1)) atTop (𝓝 b))
def w691979 {Γ : Type} [Group Γ] (ρ : Bool → Γ →* w467740 (g + r)) (κ : w467740 (g + r)) (R γ : Γ) : w642718 g r M → v460876 (g + r) ℤ
  | .inl _ => (ρ true γ * κ * (ρ false γ)⁻¹).1
  | .inr _ => (ρ true (γ * R * γ⁻¹)).1 - 1
def w249114 {G : ℕ} (l : ℕ) (b : Bool) (x y : v460876 G ℤ) : Prop := ∃ s : ℤ, IsCoprime s l ∧ (b = true → s = 1) ∧ w217070 l x (s • y)
def w931005 {Γ : Type} [Group Γ] (ρ : Bool → Γ →* w467740 (g + r)) (β : ℂ → w541248 (w354531 g r)) (κ : w467740 (g + r)) (R : Γ) : w642718 g r M → Prop
  | .inl _ => v568754 M κ ∧ ∃ b, w113782 (fun u => w210497 false (β u)) b ∧ w113782 (fun u => w210497 true (β u)) (v089970 κ.1 b)
  | .inr _ => w769232 (ρ true R).1 ≠ 1
def w520961 : Prop := ∀ (g r M c₀ : ℕ) (d : Type) [Fintype d], ∃ c : ℕ, ∀ X : ℕ, 2 ≤ X → ∃ B : ℕ, ∀ (e : Type) [Fintype e]
  (h : MvPolynomial (Option d) ℤ) (S : Set (w052118 (w354531 g r) (Option d) e)) Γ ρ, MvPolynomial.X none ∣ h → w775528 c₀ X h S Γ ρ →
  ∃ s y n β w443008 T, w369169 (w965520 h) S Γ ρ X s y n β w443008 T ∧ ∀ (K : ℕ) (κ : Fin n → w467740 (g + r)) (t : w642718 g r M), ∃ w219439 : ℕ, 0 < w219439 ∧
    (w219439 : ℝ) ≤ Real.exp ((X + K) ^ c) ∧ ∀ p ∈ S, ∀ 𝔲 : Sub r, w886607 𝔲 →
      Module.finrank ℚ (w902915 𝔲 (w210497 false p.2.1)) = Module.finrank ℚ (w902915 𝔲 (w210497 true p.2.1)) →
      v426013 𝔲 (X ^ c) B (w210497 false p.2.1) (w210497 true p.2.1) t ∨ ∀ l : ℕ, l.Prime → ¬ l ∣ w219439 → ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ i,
        w931005 ρ (fun u => (β i u).1) (κ i) (T i) t → w046834 K c fun γ : Γ => ∃ γ', w249114 l t.isLeft (w691979 ρ (κ i) (T i) γ t)
          (w691979 ρ (κ i) (T i) γ' t) ∧ v549765 (l ^ n₀) 𝔲 (w210497 false p.2.1) (w210497 true p.2.1) t (w691979 ρ (κ i) (T i) γ' t)
end w228282.w642562
