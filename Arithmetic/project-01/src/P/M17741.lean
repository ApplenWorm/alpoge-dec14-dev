import P.M96394
import P.M45247
import P.M00896
import P.M20259
import P.M80857
import P.M17692
import P.M59757
set_option autoImplicit false
noncomputable section
namespace w810138.w527224
open Matrix Complex
open w810138.w468798 (w541248 sym w052118 v996760 w925139)
open w810138.w250134 (w455416 w377109 v436134 val w059768 v827334 v405171 v795985)
open w810138.w645496 (w870640 w231743 v489348)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g M m : ℕ}

def w263970 (a : v574918 g) (c : w529675 g M) : Prop := ∀ i, (2 * M : ℤ) ∣ 4 * ((c i : ℕ) : ℤ) - M * a i
def w590911 (T : Finset (w529675 g M)) : Prop := T.card = 4 ^ g ∧ ∀ a : v574918 g, ∃ c ∈ T, w263970 a c
def w988602 (g M : ℕ) : Prop := ∃ c : ℕ, ∀ (τ : w300491 g) k η, w231743 M k τ → v489348 M k τ η →
  ∃ N, w645496.w632472 τ N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def v080436 (g M : ℕ) : Prop :=
  16 ∣ M ∧ (∃ 𝒯, w816164 g M 𝒯 ∧ ∀ T, T ∈ 𝒯 ↔ w590911 T) ∧ w818897 g M ∧ w988602 g M
structure v167553 (g M m : ℕ) where
  (z ζ χ χ' : Fin m)
  (u u' ρ ρ' : w529675 g M → Fin m)
abbrev w568236 (g M : ℕ) := (Finset (w529675 g M) × w529675 g M) ⊕ (Finset (w529675 g M) × (w529675 g M → ℕ) × w529675 g M)
def Is {F : Type} [CommRing F] (I : v167553 g M m) (X : ℕ) (ξ : Fin m → F) : w568236 g M → Prop
  | .inl (T, c₁) => w590911 T ∧ ξ I.χ * ∏ c ∈ T, ξ (I.u c) = 1 ∧ ξ I.χ' * ∏ c ∈ T, ξ (I.u' c) = 1 ∧
      ξ I.z = ξ (I.u c₁) - ξ (I.u' c₁) ∧ ∀ c, ξ (I.u c) - ξ (I.u' c) = ξ I.z * ξ (I.ρ c)
  | .inr (Z, a, c₁) => c₁ ∉ Z ∧ 0 < a c₁ ∧ (∀ c, a c ≤ X) ∧ ξ I.z = ξ (I.u c₁) ∧ (∀ c, ξ (I.u' c) = ξ (I.u c)) ∧
      (∀ c ∈ Z, ξ (I.u c) = 0) ∧
      (∀ c ∉ Z, ξ (I.u c) ^ a c₁ = ξ I.z ^ a c * ξ (I.ρ c) ∧ ξ (I.ρ c) * ξ (I.ρ' c) = 1) ∧
      (∃ T, w590911 T ∧ Disjoint T Z) ∧ ∃ b : v574918 g, ∀ c, w263970 b c → c ∈ Z ∨ 0 < a c
def w588642 (I : v167553 g M m) (c₀ : w529675 g M) (τ τ' : w300491 g) (ξ : Fin m → ℂ) : Prop :=
  τ ∈ w499241 g ∧ τ' ∈ w499241 g ∧ w814753 M τ c₀ ≠ 0 ∧ w814753 M τ' c₀ ≠ 0 ∧ ξ I.ζ = ex (1 / (8 * M ^ 2)) ∧
    ∀ c, ξ (I.u c) = v455516 M c₀ τ c ∧ ξ (I.u' c) = v455516 M c₀ τ' c
def v482476 (l : ℕ) (c₀ : w529675 g M) (τ : w300491 g) (a : v574918 g) : ℂ := w259060 (2 * l) τ a / w814753 M τ c₀
def w508730 (N : ℕ) (a : v460876 g ℤ) : Prop := w217070 N a 1 ∨ w217070 N a (-1)

section
variable {F : Type} [Field F] (l : ℕ) (v v' : w662671 g ℤ) (ω z : F) (U U' : v574918 g → F) (O : ValuationSubring F)
def v667774 (a : v460876 g ℤ) : Prop := ∃ k : ℕ, ∀ x, O.valuation (U x - ω ^ k * U' (a *ᵥ x)) < 1
def w870515 : Prop := ∃ γ : w467740 g, w508730 32 γ.1 ∧ v667774 ω U U' O γ.1
def w685173 (N : v460876 g ℤ) : Prop := w385141 l (Nᵀ * J (Fin g) ℤ + J (Fin g) ℤ * N) ∧ w385141 l (w411305 N * v - v * w411305 N)
def w812906 (a η : v574918 g) (D k : ℕ) : Prop :=
  0 < D ∧ O.valuation (U ((4 : ℤ) • a + (2 * l : ℤ) • η)) ^ D = O.valuation z ^ k
def w993658 (N : v460876 g ℤ) (s : ℤ) (a : v574918 g) (D k : ℕ) : Prop :=
  ∃ b t : ℤ, ¬ (l : ℤ) ∣ t ∧ t * (s * l ^ 2 * k - D * v657442 (N *ᵥ a) a) = D * l * b
def v747052 : w568236 g M → Prop
  | .inl _ => ∃ γ : w467740 g, w508730 32 γ.1 ∧ v667774 ω U U' O γ.1 ∧ w385141 l (w416691 γ * v - v' * w416691 γ)
  | .inr _ => ∃ N s, ¬ (l : ℤ) ∣ s ∧ w685173 l v N ∧ ∀ a, ∃ η D k, w812906 l z U O a η D k ∧ w993658 l N s a D k
def w902096 : w568236 g M → Prop
  | .inl _ => ∀ γ : w467740 g, w508730 32 γ.1 → v667774 ω U U' O γ.1 → w385141 l (w416691 γ * v - v' * w416691 γ)
  | .inr _ => ∃ N s, ¬ (l : ℤ) ∣ s ∧ w685173 l v N ∧ ∀ a η D k, w812906 l z U O a η D k → w993658 l N s a D k
end
def w521768 (O : ValuationSubring ℂ) (σ : ℂ ≃+* ℂ) : Prop :=
  ∀ a, IsAlgebraic ℚ a → a ∈ O → O.valuation (σ a - a) < 1

section
variable {n : ℕ} {L : Type} [Field L] [CharZero L]
structure v893965 (g : ℕ) (L : Type) [Field L] where
  ζ : ℤ → L
  (U U' : v574918 g → L)
  j : L →+* ℂ
  (τ τ' : w300491 g)
structure v893965.v364617 (G : v893965 g L) (I : v167553 g M m) (c₀ : w529675 g M) (l : ℕ) (ξ : Fin m → L) : Prop where
  loc : w588642 I c₀ G.τ G.τ' fun i => G.j (ξ i)
  root : ∀ k, G.j (G.ζ k) = w977481 (2 * l) k
  sys : ∀ a, G.j (G.U a) = v482476 l c₀ G.τ a ∧ G.j (G.U' a) = v482476 l c₀ G.τ' a
def v893965.w186797 (G : v893965 g L) (c₀ : w529675 g M) (l : ℕ) (φ : L → ℂ) (τ τ' : w300491 g) : Prop :=
  (∀ k, φ (G.ζ k) = w977481 (2 * l) k) ∧ ∀ a, φ (G.U a) = v482476 l c₀ τ a ∧ φ (G.U' a) = v482476 l c₀ τ' a
def v893965.K (G : v893965 g L) (T : Fin (n + 1) → L) (ξ : Fin m → L) : IntermediateField (v436134 T) L :=
  IntermediateField.adjoin (v436134 T) (Set.range ξ ∪ Set.range G.ζ ∪ Set.range G.U ∪ Set.range G.U')
def v163401 {K : Type} [Field K] [Algebra K L] (E : IntermediateField K L) (σ : L ≃ₐ[K] L) : E →ₐ[K] L :=
  σ.toAlgHom.comp E.val
def v132842 {K : Type} [Field K] [Algebra K L] (O : ValuationSubring L) (σ : L ≃ₐ[K] L) : ValuationSubring L :=
  O.comap (σ : L →+* L)
def w688599 (T : Fin (n + 1) → L) (E : IntermediateField (v436134 T) L) (ev : w377109 T →+* ℂ) (w : ValuationSubring ℂ)
    (O : ValuationSubring L) : Prop :=
  ∀ a ∈ w455416 T, a ∈ E → O.valuation a < 1 → w.valuation (val ev a) < 1
structure w704127 (I : v167553 g M m) (c₀ : w529675 g M) (t : w568236 g M) (τ τ' : w300491 g) (S : Fin m → ℂ) (X Z : ℕ)
    (T : Fin (n + 1) → L) (ξ : Fin m → L) (ev : w377109 T →+* ℂ) (N : ℕ) : Prop where
  two : 2 ≤ X
  mod : v827334 S X Z T ξ ev N
  div : ∃ Q : MvPolynomial (Fin m) ℤ, w250134.w418758 Q X (2 ^ X) ∧ T 0 = ξ I.z * MvPolynomial.aeval ξ Q
  loc : w588642 I c₀ τ τ' S
  ty : Is I X ξ t
def w364621 (w : Fin (n + 1) → ℂ) : Option (Fin n) → ℂ := fun o => w ((finSuccEquiv n).symm o)
def v132272 (J : MvPolynomial (Fin (n + 1)) ℤ) : MvPolynomial (Option (Fin n)) ℤ :=
  MvPolynomial.rename (finSuccEquiv n) (MvPolynomial.X 0 * J)
abbrev w355979 (g n m : ℕ) := w052118 (g + g) (Option (Fin n)) (Fin m)
def v379739 (q : v996760 (g + g) (Fin m)) : w300491 g := sym (w701003 false q.1)
def v405800 (q : v996760 (g + g) (Fin m)) : w300491 g := sym (w701003 true q.1)
structure w310941 (I : v167553 g M m) (c₀ : w529675 g M) (T : Fin (n + 1) → L) (ξ : Fin m → L) (Y : ℕ)
    (J : MvPolynomial (Fin (n + 1)) ℤ) (S : Set (w355979 g n m)) (Γ : Subgroup (w467740 (g + g)))
    (ρ : Bool → Γ →* w467740 g) : Prop where
  nd : ¬ MvPolynomial.X 0 ∣ J
  size : v074912 Y (v132272 J)
  deg : J.totalDegree ≤ Y
  w511153 : w925139 (w965520 (v132272 J)) S Γ
  hs : ∀ p ∈ S, p.2.1 ∈ w468798.w624951 (g + g)
  w163620 : ∀ γ : Γ, ∀ p ∈ S, v379739 (w468798.w468274 γ.1 p.2) = v089970 (ρ false γ).1 (v379739 p.2) ∧
    v405800 (w468798.w468274 γ.1 p.2) = v089970 (ρ true γ).1 (v405800 p.2)
  conn : IsConnected S
  w683382 : w036615 S Γ ρ
  four : ∀ γ ∈ Γ, w217070 4 γ.1 1
  st : ∀ j γ, ρ j γ ∈ w006465 g M ∧ w217070 4 (ρ j γ).1 1
  w312549 : w080832 Y S Γ
  w715738 : ∀ p ∈ S, w588642 I c₀ (v379739 p.2) (v405800 p.2) p.2.2 ∧ ∃ φ : w377109 T →+* ℂ,
    p.1 = w364621 (fun i => val φ (T i)) ∧ ∀ i, p.2.2 i = val φ (ξ i)
  sep : ∀ (σ : L ≃ₐ[v436134 T] L) i, σ (ξ i) ≠ ξ i → ∃ b ∈ w377109 T, ∃ k : ℕ, (σ (ξ i) - ξ i) * b = (T 0 * w059768 T J) ^ k
end

def w543337 : Prop := ∀ g, w143928 fun M => ∃ 𝒯, w816164 g M 𝒯 ∧ ∀ T, T ∈ 𝒯 ↔ w590911 T
def w621237 : Prop := ∀ g, w143928 fun M => ∃ A B : ℕ, ∀ (τ : w300491 g) (k : w870640) [NumberField k] (c₀ : w529675 g M) (y : w529675 g M → k),
  w231743 M k τ → w814753 M τ c₀ ≠ 0 → (∀ c, (y c : ℂ) = v455516 M c₀ τ c) →
    Height.logHeight y ≤ A * (Module.finrank ℚ k : ℝ) ^ B * (1 + Real.log |(NumberField.discr k : ℝ)|)
def w460792 : Prop := ∀ g M, v080436 g M → ∃ c : ℕ, ∀ (τ : w300491 g) (k : w870640) [NumberField k] (c₀ : w529675 g M) (y : w529675 g M → k)
  (𝔥 : Lie g) (N A P : ℕ) (𝒬 : Finset ℕ), w231743 M k τ → w814753 M τ c₀ ≠ 0 → (∀ c, (y c : ℂ) = v455516 M c₀ τ c) →
  w261936 𝔥 τ → v699124 (𝔥 : Set (v460876 g ℚ)) N → 2 ≤ P → 0 < A → A ≤ P → Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
  (∀ p ∈ 𝒬, p.Prime ∧ ¬ p ∣ M ∧ ∃ O σ, O.valuation (p : ℂ) < 1 ∧ w521768 O σ ∧ ∃ c, σ (y c) ≠ y c) →
  v721114 τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight y / A + P ^ c
def w447711 : Prop := ∀ g M m, v080436 g M → ∃ c : ℕ, ∀ (I : v167553 g M m) (c₀ : w529675 g M) (t : w568236 g M) (τ τ' : w300491 g)
  (k : w870640) [NumberField k] (y : Fin m → k) (𝔥 : Lie g) (N P : ℕ) (v : w662671 g ℤ) (v' : ℕ → w662671 g ℤ) (𝒬 : Finset ℕ),
  w588642 I c₀ τ τ' (fun i => y i) → Is I P y t → y I.z ≠ 0 → w261936 𝔥 τ → v547096 𝔥 N v → 2 ≤ P →
  Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
  (∀ p ∈ 𝒬, p.Prime ∧ p ≠ 2 ∧ ∃ w : ValuationSubring k, w.valuation (p : k) < 1 ∧ (∀ i, y i ∈ w) ∧
    w.valuation (y I.z) < 1 ∧ ∀ O : ValuationSubring ℂ, O.comap (algebraMap k ℂ) = w → ∀ l : ℕ, l.Prime → P < l →
      l ≠ p → w902096 l v (v' l) (y I.ζ : ℂ) (y I.z : ℂ) (v482476 l c₀ τ) (v482476 l c₀ τ') O t) →
  v721114 τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y) / P + P ^ c
def w249175 : Prop := ∀ g M m n, v080436 g M → ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
  (I : v167553 g M m) c₀ t τ τ' S X Z (T : Fin (n + 1) → L) ξ ev N (𝔥 : Lie g) N₀ v (K : ℕ),
  w704127 I c₀ t τ τ' S X Z T ξ ev N → X ^ c ≤ Z → w261936 𝔥 τ → v547096 𝔥 N₀ v → N₀ ≤ 2 ^ X →
  v721114 τ (X ^ c) ∨ ∃ (J : MvPolynomial (Fin (n + 1)) ℤ) (w219439 : ℕ), ¬ MvPolynomial.X 0 ∣ J ∧ J.totalDegree ≤ X ^ c ∧
    0 < w219439 ∧ w219439 ≤ 2 ^ (X + K) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ w219439 → X ^ c < l →
    ∃ (G : v893965 g L) (w521630 : w377109 T →+* ℂ) (O : ValuationSubring L), w704127 I c₀ t τ τ' S X Z T ξ w521630 N ∧
      G.v364617 I c₀ l ξ ∧ G.w186797 c₀ l (val w521630) τ τ' ∧ v405171 T (G.K T ξ) (T 0 * MvPolynomial.aeval T J) ∧
      w250134.Over (w059768 T) (MvPolynomial.X 0) O ∧
      (t.isLeft → ∀ σ : L ≃ₐ[v436134 T] L, O.valuation (σ (ξ I.z)) < 1 → w870515 (ξ I.ζ) G.U G.U' (v132842 O σ)) ∧
      ∀ v', ∃ B : Finset (G.K T ξ →ₐ[v436134 T] L), B.card * K ≤ c * Module.finrank (v436134 T) (G.K T ξ) ∧ v795985 O B ∧
        ∀ σ : L ≃ₐ[v436134 T] L, O.valuation (σ (ξ I.z)) < 1 →
          v747052 l v v' (ξ I.ζ) (ξ I.z) G.U G.U' (v132842 O σ) t → v163401 (G.K T ξ) σ ∈ B
end w810138.w527224
