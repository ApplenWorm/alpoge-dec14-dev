import P.M58304
import P.M17741
set_option autoImplicit false
noncomputable section
namespace w810138.w527224
open Matrix Complex
open w810138.w468798 (w541248 sym w052118 v996760 w925139)
open w810138.w250134 (w455416 w377109 v436134 val w059768 v827334 v405171 v795985)
open w810138.w645496 (w870640 w231743 v489348)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def w788443 : Prop := ∀ g M m n, v080436 g M → ∀ R₀ : ℕ, w299695.w524132 R₀ → w299695.w534818 g M R₀ → m ≤ R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ w299695.E 20 R₀ ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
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
def w891636 : Prop := ∀ g M m, v080436 g M → ∀ R₀ : ℕ, w299695.w524132 R₀ → w299695.w534818 g M R₀ → m ≤ R₀ → ∃ c : ℕ, c ≤ w299695.E 30 R₀ ∧
  ∀ (I : v167553 g M m) (c₀ : w529675 g M) (t : w568236 g M) (τ τ' : w300491 g)
  (k : w870640) [NumberField k] (y : Fin m → k) (𝔥 : Lie g) (N P : ℕ) (v : w662671 g ℤ) (v' : ℕ → w662671 g ℤ) (𝒬 : Finset ℕ),
  w588642 I c₀ τ τ' (fun i => y i) → Is I P y t → y I.z ≠ 0 → w261936 𝔥 τ → v547096 𝔥 N v → 2 ≤ P →
  Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
  (∀ p ∈ 𝒬, p.Prime ∧ p ≠ 2 ∧ ∃ w : ValuationSubring k, w.valuation (p : k) < 1 ∧ (∀ i, y i ∈ w) ∧
    w.valuation (y I.z) < 1 ∧ ∀ O : ValuationSubring ℂ, O.comap (algebraMap k ℂ) = w → ∀ l : ℕ, l.Prime → P < l →
      l ≠ p → w902096 l v (v' l) (y I.ζ : ℂ) (y I.z : ℂ) (v482476 l c₀ τ) (v482476 l c₀ τ') O t) →
  v721114 τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y) / P + P ^ c
def w269973 : Prop := ∀ g M, v080436 g M → ∀ R₀ : ℕ, w299695.w524132 R₀ → w299695.w534818 g M R₀ → ∃ c : ℕ, c ≤ w299695.E 34 R₀ ∧
  ∀ (τ : w300491 g) (k : w870640) [NumberField k] (c₀ : w529675 g M) (y : w529675 g M → k)
  (𝔥 : Lie g) (N A P : ℕ) (𝒬 : Finset ℕ), w231743 M k τ → w814753 M τ c₀ ≠ 0 → (∀ c, (y c : ℂ) = v455516 M c₀ τ c) →
  w261936 𝔥 τ → v699124 (𝔥 : Set (v460876 g ℚ)) N → 2 ≤ P → 0 < A → A ≤ P → Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
  (∀ p ∈ 𝒬, p.Prime ∧ ¬ p ∣ M ∧ ∃ O σ, O.valuation (p : ℂ) < 1 ∧ w521768 O σ ∧ ∃ c, σ (y c) ≠ y c) →
  v721114 τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight y / A + P ^ c

end w810138.w527224
