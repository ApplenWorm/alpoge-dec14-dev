import P.M65392
import P.M41888

noncomputable section

open MvPolynomial w439130.V w439130.V.w052580 NumberField Module Height IntermediateField
open w439130.w733592 (w788542 w399005)

namespace w439130.w633140

def w562887 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (p m r β : ℕ) (τ : Fin p → K)
  (f : Fin (p + 1) → K) (t : Fin r → k) (D : Fin p → Derivation k K K) (u : Fin β → Fin p → K) (S : Finset k)
  (T₀ : Finset K), (⊤ : IntermediateField ℚ k).FG → IsTranscendenceBasis ℚ t → AlgebraicIndependent k τ → f 0 ≠ 0 →
  AlgebraicIndependent k (fun l : Fin p => f l.succ / f 0) → (∀ i, IsAlgebraic (adjoin k (Set.range τ)) (f i)) →
  (∀ a i, D a (τ i) = if a = i then 1 else 0) →
  (∀ b, w733592.v882934 D (u b) ≠ 0 ∧ ∀ i, u b i ∈ adjoin k (Set.range τ ∪ Set.range f)) →
  (∀ a ∈ T₀, IsAlgebraic (adjoin k (Set.range τ)) a) → ∃ G₀ : Finset K, T₀ ⊆ G₀ ∧
    (∀ a ∈ G₀, a ∈ T₀ ∨ a ∈ adjoin k (Set.range τ ∪ Set.range f)) ∧ ∀ (C₁ : ℝ) (d : ℕ), ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] (z : v294081 K F) (B : ℝ), finrank ℚ F = d → 0 ≤ B → (∀ a ∈ G₀, a ∈ z.A) →
      (∀ q : ℚ, (q : K) ∈ z.A) → (∃ a b, logHeight (fun i => z.val (f i)) ≤
        m * w449595 (fun c => z.val (w733592.v882934 D (u c))) (fun c i => z.val (u c i)) a b +
          C₁ * (finrank ℚ F + ∑ c ∈ S, logHeight₁ (z.val (algebraMap k K c)) + B)) → ∀ a ∈ G₀, logHeight₁ (z.val a) ≤
            C * (1 + Real.log |(discr F : ℝ)| + ∑ i, logHeight₁ (z.val (algebraMap k K (t i))) + B)

def w753812 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : v827334 L K) (Δ : w546665 X)
  (p m : ℕ) (E : IntermediateField L K) (τ : Fin p → E) (f : Fin (p + 1) → E) (T₀ : Finset E), w502629 L E p →
  Δ.w778047 m (fun a => (τ a : K)) (fun i => (f i : K)) → ∃ (r : ℕ) (t : Fin r → L) (G : Finset K) (G₀ : Finset E),
    AlgebraicIndependent ℚ t ∧ T₀ ⊆ G₀ ∧ ∀ d, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (z : v294081 K F)
      (T : Finset F), finrank ℚ F = d → w788542 z G → (∀ a ∈ G₀, (a : K) ∈ z.A) → (∀ q : ℚ, (q : K) ∈ z.A) →
      (∀ w : FinitePlace F, (∀ c ∈ T, w c ≤ 1) → Δ.v684650.v407544 z w) → ∀ a ∈ G₀, logHeight₁ (z.val (a : K)) ≤
        C * (1 + Real.log |(discr F : ℝ)| + ∑ i, logHeight₁ (z.val (algebraMap L K (t i))) + ∑ c ∈ T, logHeight₁ c)

def w652785 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (X : v827334 L K) (Δ : w546665 X) (F N : Type)
  [Field F] [Algebra F L] [Field N] [NumberField N] (s : v294081 K F) (π : v294081 F N) (y : Fin (X.M + 1) → F)
  (T : Finset F) (w : FinitePlace N), w793652 X s.A s.φ y → w653730 Δ T y → w399005 π →
  (∀ j l, aeval X.x (Δ.eqn j l) ∈ w700020 X F) → (∀ c ∈ T, c ∈ π.A ∧ w (π.val c) ≤ 1) →
    Δ.v684650.v407544 (w733592.w254250.comp π s) w

end w439130.w633140
