import P.M80413
import P.M57200
import P.M46262
import P.M57436

set_option autoImplicit false
noncomputable section
namespace w581521.H
open Matrix Complex MvPolynomial w581521.w063846 Filter Topology Metric
open w810138.w250134 (w455416 w377109 v436134 val w059768 w357067 w418758 IC w153745)
open w810138.F (v343061)
open w581521.v783488 (w122178)
open w581521.N (w385834 w231743)
open scoped IntermediateField

abbrev w293067 {n : ℕ} (l : ℕ) (A : w427199 n ℤ) : w427199 n (ZMod l) := A.map Int.cast
variable {D : w063846} (C : D.v410370)
def w182391 (ζ : ℂ) : Prop := IsIntegral ℤ ζ ∧ C.ζ 3 ∈ ℚ⟮ζ⟯
structure w046264 (ζ : ℂ) (m l Y : ℕ) where
  k : ℕ
  j : ℕ
  G : Subgroup (Equiv.Perm (Fin k))
  red : G →* w427199 D.n (ZMod l)
  ι : D.w499190 3 →* G
  b : w295602 D.n ℝ → Fin m × Fin k → ℂ
  card : k ≤ Y ∧ Nat.card G ≤ Y
  w499379 : ∀ a, (fun x => b x a) ∈ D.w414667
  w499190 : ∀ γ, red (ι γ) = w293067 l γ.1.1
  w754151 : ∀ γ, ∀ x ∈ D.X, ∀ a ω i,
    b (v089970 γ.1 x) (a, (ι γ).1 ω) * C.θ 3 x i ^ j = b x (a, ω) * C.θ 3 (v089970 γ.1 x) i ^ j
  w670872 : ∀ σ x x' u, σ ζ = ζ → C.w180751 σ x x' u → ∃ g : G, red g = w293067 l (u l) ∧ ∀ i a ω,
    σ (b x (a, ω) / C.θ 3 x i ^ j) = b x' (a, g.1 ω) / C.θ 3 x' i ^ j
  small : ∀ i, ∃ p, w153745 p Y ∧ ∀ x ∈ D.X, C.θ 3 x i ≠ 0 → ∀ a,
    p.eval₂ (w059768 (v343061 (C.θ 3) i x)) (b x a / C.θ 3 x i ^ j) = 0
  sep : ∀ x ∈ D.X, ∀ ω ω', (∀ a, b x (a, ω) = b x (a, ω')) → ω = ω'
variable {C}
def w046264.U {ζ m l Y} (Λ : w046264 C ζ m l Y) (c₀ : Fin (C.r 3)) (x : w295602 D.n ℝ) (a : Fin m × Fin Λ.k) : ℂ := Λ.b x a / C.θ 3 x c₀ ^ Λ.j
def w046264.w731930 {ζ m l Y} (Λ : w046264 C ζ m l Y) {F : Type} (g : Λ.G) (U : Fin m × Fin Λ.k → F) (a : Fin m × Fin Λ.k) : F := U (a.1, g.1 a.2)
variable (C)
def w790695 (ζ : ℂ) (m : ℕ) : Prop := ∃ c : ℕ, ∀ Z N : ℕ, 2 ≤ Z → 0 < N → N ≤ 2 ^ Z →
  ∃ l : ℕ, l.Prime ∧ Z < l ∧ l ≤ Z ^ c ∧ ¬ l ∣ N ∧ Nonempty (w046264 C ζ m l (Z ^ c))
def w084010 (S : w911996) : Prop := ∀ D : w063846, ∃ ζ m, w182391 (S.C D) ζ ∧ w790695 (S.C D) ζ m

def w934404 : Prop := ∀ (P ι κ : Type) [Fintype ι] [Fintype κ] (e : ι → P → ℂ) (f : κ → P → ℂ) (r : ι → ℂ) (s : κ → ℂ),
  (∀ p, (∀ i, IsAlgebraic ℚ (e i p)) ∧ (∀ i, IsAlgebraic ℚ (f i p)) ∧ (∑ i, r i * e i p) * (∑ i, s i * f i p) ≠ 0 ∧
    IsAlgebraic ℚ ((∑ i, r i * e i p) * ∑ i, s i * f i p)) →
  (∀ (a : ι → ℂ) (b : κ → ℂ), (∀ i, IsAlgebraic ℚ (a i)) → (∀ i, IsAlgebraic ℚ (b i)) →
    (∀ p, (∑ i, a i * e i p) * ∑ i, b i * f i p = 0) → a = 0 ∨ b = 0) → ∀ i j, IsAlgebraic ℚ (r i * s j)
def w453838 : Prop := ∀ (n : ℕ) (κ : Type) [Fintype κ] (φ : κ → MvPowerSeries (Fin n) ℂ),
  (∀ i, IsAlgebraic (MvPolynomial (Fin n) ℂ) (φ i)) → ∃ c : ℕ, ∀ P : MvPolynomial κ ℂ,
    ((c * P.totalDegree : ℕ) : ℕ∞) < (aeval φ P).order → aeval φ P = 0
def v665522 (D : w063846) (y : w295602 D.n ℝ) (a : ℂ) : w427199 D.n ℂ := a • D.v132842 y + a⁻¹ • D.pm y + (1 - D.v132842 y - D.pm y)
def w804198 : Prop := ∀ (D : w063846) y, D.w296332 y → ∃ (K : w870640) (s : List (ℂ ≃+* ℂ)), FiniteDimensional ℚ K ∧ IsGalois ℚ K ∧
  (∀ i j, D.v132842 y i j ∈ K ∧ D.pm y i j ∈ K) ∧ (∀ τ : K ≃ₐ[ℚ] K, ∃! i : Fin s.length, ∀ a : K, s.get i a = τ a) ∧
  (∀ (σ : ℂ ≃+* ℂ) a b, Commute ((v665522 D y a).map σ) (v665522 D y b)) ∧
  ∀ a ∈ K, a ≠ 0 → ∃ g, D.v463352 D g ∧ v481252 D g y = y ∧ g.map Rat.cast = (s.map fun σ : ℂ ≃+* ℂ => (v665522 D y a).map σ).prod
def w811879 : Prop := ∀ (D : w063846), ∀ y ∈ D.X, (∀ i j, IsAlgebraic ℚ (D.v132842 y i j)) → ∃ (N₀ : ℕ) (Δ : Finset (D.w499190 3)), 0 < N₀ ∧
  ∀ (O : ValuationSubring ℂ) (w : w427199 D.n ℤ), O.valuation (N₀ : ℂ) = 1 → O.valuation (w.det : ℂ) = 1 →
    (∀ a i j, O.valuation ((w * ad D.L ℤ a - ad D.L ℤ (w *ᵥ a) * w) i j : ℂ) < 1) →
    (∀ a, (∀ x ∈ D.X, ad D.L ℝ x *ᵥ w729349 (w684624 a) = 0) → ∀ i, O.valuation ((w *ᵥ a - a) i : ℂ) < 1) →
    (∀ δ ∈ Δ, ∀ (σ : ℂ ≃+* ℂ) i j, O.valuation (((1 - (D.v132842 (v089970 δ.1 y)).map σ) * w.map (Int.cast : ℤ → ℂ) *
      (D.v132842 (v089970 δ.1 y)).map σ : w427199 D.n ℂ) i j) < 1) → ∀ i j, O.valuation ((w - 1) i j : ℂ) < 1
def w170018 : Prop := Lie.w725101 → Lie.w264051 → N.w722121 → N.w781405 → w750996 → w811879
def w287713 : Prop := v783488.w832119 → v783488.v824674 → v783488.w580855 → F.v739701 → w365847 → w701412 → w934404 → w876214
def w051967 : Prop := F.w249175 → F.w406020 → F.v739701 → v783488.w832119 → v783488.v824674 → v783488.w580855 → w964983.w388141 → w964983.w731612 → w573373 → w365847 → w876214 → w888092 → w804198 → w811879 → w453838 →
  N.w013658 → N.w826153 → ∀ S, w084010 S

def w435170 : Prop := ∀ n : ℕ, ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin n → L) (κ : Type) [Fintype κ]
  (x : κ → L) (Y : ℕ), IsTranscendenceBasis ℚ T → 2 ≤ Y → Fintype.card κ ≤ Y → (∀ i, w357067 T (x i) Y (2 ^ Y)) →
  Module.finrank (v436134 T) (IntermediateField.adjoin (v436134 T) (Set.range x)) ≤ Y → (∀ φ : w377109 T →+* ℂ, ∃ i, val φ (x i) ≠ 0) →
  ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ Y ^ c ∧ ∀ 𝔪 : Ideal (w455416 T), 𝔪.IsPrime → (∀ i h, ⟨x i, h⟩ ∈ 𝔪) → (N : w455416 T) ∈ 𝔪
def w160960 : Prop := ∀ (σ L F : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] [Field F] (T : σ → L)
  (E : IntermediateField (v436134 T) L) (φ ψ : w455416 T →+* F), IsTranscendenceBasis ℚ T → (∀ a : w455416 T, (a : L) ∈ E → φ a = ψ a) →
    ∃ ρ : L ≃ₐ[v436134 T] L, (∀ a ∈ E, ρ a = a) ∧ ∀ a ∈ w455416 T, val φ (ρ a) = val ψ a
def w581013 {σ L : Type} [Field L] [CharZero L] (T : σ → L) (V : ValuationSubring L) (a : L) : Prop :=
  ∀ O, w385834 (w059768 T) V O → a ∈ O ∧ ∀ g : L ≃ₐ[v436134 T] L, w231743 (w059768 T) O g → g a = a
def w952300 : Prop := w581521.N.v783589 fun σ L _ _ _ T => ∀ (V : ValuationSubring L) (g : L ≃ₐ[v436134 T] L) η (Q : Polynomial (MvPolynomial σ ℤ))
  (ν : σ →₀ ℕ), (∀ i, T i ∈ V) → w231743 (w059768 T) V g → w581013 T V η → Q.eval₂ (w059768 T) (g η - η) = 0 → ν.degree = (Q.coeff 0).totalDegree →
    V.valuation (((∏ i, (ν i).factorial : ℕ) * (Q.coeff 0).coeff ν : ℤ) : L) < 1
def w739881 : Prop := w581521.N.v783589 fun _ L _ _ _ T => ∀ i₀ (V : ValuationSubring L) (φ : L) (A : ℕ), (∀ i, T i ∈ V) → φ ≠ 0 →
  V.valuation (A.factorial : L) = 1 → w581013 T V φ → (∀ O, w385834 (w059768 T) V O → T i₀ ^ A / φ ∈ O) →
    ∃ a ≤ A, ∀ O, w385834 (w059768 T) V O → O.valuation φ = O.valuation (T i₀) ^ a
def w145762 {n : ℕ} {K : Type} [Field K] [CharZero K] (Ψ : Finset K) (N e : ℕ) (a : K → ℕ) (t : Fin n → K) : Prop :=
  AlgebraicIndependent ℚ t ∧ (∀ i, t i ∈ Ψ) ∧ (∀ ψ ∈ Ψ, N * ψ ∈ w455416 t) ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (j : K →+* L),
    (∀ ι : L ≃+* L, (∀ i, ι (j (t i)) = j (t i)) → (∀ ψ ∈ Ψ, (ι ^ e) (j ψ) = j ψ) ∧ ((∀ ψ ∈ Ψ, ι (j ψ) = j ψ) ∨
      ∃ ψ ∈ Ψ, ∃ ψ' ∈ Ψ, ∃ b ∈ w455416 t, (ι (j ψ) - j ψ) * j b = N * j ψ')) ∧
    ∀ (σ : Type) [Fintype σ] (T : σ → L) (i₀ : σ) (f : Fin n ↪ σ) (W : ValuationSubring ℂ) (q : w455416 T →+* ℂ)
      (V : ValuationSubring L) (A E : ℕ), IsTranscendenceBasis ℚ T → 0 < E →
      (∀ i, f i ≠ i₀ ∧ j (t i) = T i₀ ^ (e * E * a (t i)) * T (f i)) → 
      (∀ b, q b ∈ W ∧ b.1 ∈ V ∧ (V.valuation b < 1 ↔ W.valuation (q b) < 1)) →
      val q (T i₀) ≠ 0 → W.valuation (val q (T i₀)) < 1 → W.valuation ((N * (e * E * A).factorial : ℕ) : ℂ) = 1 →
      (∀ ψ ∈ Ψ, a ψ ≤ A ∧ W.valuation (val q (N * j ψ)) = W.valuation (val q (T i₀)) ^ (e * E * a ψ)) →
      ∀ O, w385834 (w059768 T) V O → ∀ ψ ∈ Ψ, O.valuation (j ψ) = O.valuation (T i₀) ^ (e * E * a ψ)
def w550691 : Prop := ∀ (n : ℕ) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : Fin n → K) (Φ : Finset K),
  AlgebraicIndependent ℚ x → (∀ φ ∈ Φ, φ ≠ 0 ∧ φ ∈ w455416 x) → ∃ (Ψ : Finset K) (N e : ℕ), Φ ⊆ Ψ ∧ 0 < N ∧ 0 < e ∧
    (∀ ψ ∈ Ψ, ψ ≠ 0 ∧ ψ ∈ w455416 x) ∧ ∀ a, ∃ t : Fin n → K, w145762 Ψ N e a t
def w605200 : Prop := N.w632331 → w739881 → w810138.w250134.w113473 → w550691
def w193571 : Prop := ∀ (k : w870640) [NumberField k] (O : ValuationSubring ℂ) (z π t : ℂ) (l E j : ℕ), l.Prime → 0 < E → z ∈ k → π ∈ k →
  π ≠ 0 → O.valuation π < 1 → (∀ x ∈ k, O.valuation x < 1 → O.valuation x ≤ O.valuation π) → O.valuation z = O.valuation π ^ j →
  ¬ l ∣ j → O.valuation (E : ℂ) = 1 → t ^ E = z → ∃ σ, w810138.w527224.w521768 O σ ∧ (∀ x ∈ k, σ x = x) ∧
    ∀ (ε : ℂ) (i : ℕ), ε ^ E = 1 → ε ^ l ^ i = 1 → ∃ r : ℕ, ε = (σ t / t) ^ r
def w273120 : Prop := ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (h : Ideal R → R), (∀ P : Ideal R, P.IsPrime → h P ∉ P) →
  ∃ s : Finset (Ideal R), (∀ P ∈ s, P.IsPrime) ∧ ∀ Q : Ideal R, Q.IsPrime → ∃ P ∈ s, P ≤ Q ∧ h P ∉ Q
def w608355 (P : ∀ (D : w063846) (_ : D.v410370), ℂ → Prop) : Prop := ∀ (D : w063846) (C : D.v410370) ζ, w182391 C ζ → P D C ζ
def w932892 {F : Type} [CommRing F] (u : Fin (C.r 3) → F) : Prop := ∃ T ∈ C.𝒯 3, ∏ c ∈ T, u c ≠ 0
def w666396 : Prop := w608355 fun D C ζ => ∀ c₀, ∃ 𝓔 : Finset (MvPolynomial (Option (Fin (C.r 3))) ℤ), ∀ u, w932892 C u →
  ((∀ f ∈ 𝓔, aeval (fun o : Option _ => o.elim ζ u) f = 0) ↔ ∃ x ∈ D.X, C.θ 3 x c₀ ≠ 0 ∧ v343061 (C.θ 3) c₀ x = u)
def w273445 : Prop := w608355 fun D C ζ => ∀ m l Y (Λ : w046264 C ζ m l Y) c₀, ∀ x ∈ D.X, ∀ x' ∈ D.X, ∀ U', C.θ 3 x c₀ ≠ 0 → C.θ 3 x' c₀ ≠ 0 →
  (∀ f : MvPolynomial (Option (Fin (C.r 3)) ⊕ Fin m × Fin Λ.k) ℤ,
    aeval (Sum.elim (fun o : Option _ => o.elim ζ (v343061 (C.θ 3) c₀ x)) (Λ.U c₀ x)) f = 0 →
    aeval (Sum.elim (fun o : Option _ => o.elim ζ (v343061 (C.θ 3) c₀ x')) U') f = 0) → ∃ g, U' = Λ.w731930 g (Λ.U c₀ x')
def w021657 : Prop := w608355 fun D C ζ => ∀ m, ∃ c : ℕ, ∀ l Y (Λ : w046264 C ζ m l Y), 2 ≤ Y → ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ Y ^ c ∧
  ∀ x ∈ D.X, ∀ c₀ (O : ValuationSubring ℂ), C.θ 3 x c₀ ≠ 0 → O.valuation (N : ℂ) = 1 → (∀ c, v343061 (C.θ 3) c₀ x c ∈ O) →
    (∃ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, v343061 (C.θ 3) c₀ x c) = 1) →
    ∀ ω ω', (∀ a, O.valuation (Λ.U c₀ x (a, ω) - Λ.U c₀ x (a, ω')) < 1) → ω = ω'
def w167715 : Prop := w666396 → w273445 → w435170 → w021657
end w581521.H
