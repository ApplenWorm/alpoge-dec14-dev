import P.M91941
import P.M33801
import P.M38759

set_option autoImplicit false
noncomputable section
namespace w803620
open IntermediateField GT w955610 w740347.w196953.J Submodule Set
section w395860
variable {k K σ ι : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ]
structure w387038 (z : σ → K) (D : σ → Derivation k K K) : Prop where
  fg : (⊤ : IntermediateField k K).FG
  tb : IsTranscendenceBasis k z
  dual : ∀ a b, D a (z b) = if a = b then 1 else 0
def w588642 (D : σ → Derivation k K K) (O : ValuationSubring K) (m : ℕ) (g : K) (γ : O.ValueGroup) : Prop :=
  ∃ u : σ → K, (∀ i, u i ∈ O) ∧ O.valuation g ≤ γ * O.valuation (w707046 D u) ^ m
variable (k) in
def w927134 (O : ValuationSubring K) : Prop := IsDiscreteValuationRing O ∧ Over k O
def w161820 (D : σ → Derivation k K K) (m : ℕ) (w : ∀ O : ValuationSubring K, O.ValueGroup) (g : K) : Prop := ∀ O, w927134 k O → w588642 D O m g (w O)
def ht [Fintype ι] (b : ι → K) (O : ValuationSubring K) : O.ValueGroup := max 1 (w874281 O b)
variable (k) in
def w220459 (O : ValuationSubring K) (u : σ → K) (i : σ) : Prop := IsTranscendenceBasis k u ∧ O.valuation (u i) < 1 ∧
  ∀ P : MvPolynomial σ k, P ≠ 0 → i ∉ P.vars → O.valuation (MvPolynomial.aeval u P) = 1
def w369767 (O : ValuationSubring K) (π : K) : Prop := π ≠ 0 ∧ O.valuation π < 1 ∧ ∀ a, O.valuation a < 1 → O.valuation a ≤ O.valuation π
def w746031 (δ : K → K) (O : ValuationSubring K) (S : Set K) : Prop := ∀ a ∈ S, a ∈ O → δ a ∈ O
def w862183 (O : ValuationSubring K) (θ : K) (χ : Polynomial k) : Prop := χ.Monic ∧ Polynomial.aeval θ χ = 0 ∧
  (∀ n, algebraMap k K (χ.coeff n) ∈ O) ∧ O.valuation (Polynomial.aeval θ χ.derivative) = 1
variable (k K) in
def w703009 : Prop := ∀ S : Finset K, Nonempty (Algebra.adjoin k (S : Set K) →ₐ[k] k)
def v810589 (F : Type) {L : Type} [Field F] [Field L] [Algebra F L] [Algebra k L] (j : K →ₐ[k] L) : Prop :=
  adjoin F (range j) = ⊤ ∧ Algebra.trdeg F L = Algebra.trdeg k K
end w395860
abbrev v021549 (k K : Type) [Field k] [Field K] [Algebra k K] : Prop := (⊤ : IntermediateField k K).FG
def w046856 (p : ∀ (k K : Type) [Field k] [Field K] [Algebra k K], Prop) : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], p k K
def w159674 (p : ∀ (k K σ : Type) [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ], Prop) : Prop :=
  w046856 fun k K _ _ _ => v021549 k K → ∀ (σ : Type) [Fintype σ] [DecidableEq σ], p k K σ
def w558847 (p : ∀ (k K σ : Type) [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ], (σ → K) → (σ → Derivation k K K) → Prop) : Prop :=
  w159674 fun k K σ _ _ _ _ _ => ∀ z D, w387038 z D → p k K σ z D
def w170348 (p : ∀ (k F L K : Type) [Field k] [Field F] [Field L] [Field K] [Algebra k F] [Algebra F L] [Algebra k L] [Algebra k K], (K →ₐ[k] L) → Prop) : Prop :=
  w988133 fun k F L _ _ _ _ _ _ => ∀ (K : Type) [Field K] [Algebra k K] j, p k F L K j

def w846000 : Prop := w159674 fun k K σ _ _ _ _ _ => ∀ z : σ → K, IsTranscendenceBasis k z → (∃! D, w387038 (k := k) z D) ∧
  ∀ z' D, w387038 (k := k) z' D → w707046 D z ≠ 0 ∧ ∀ D', w387038 (k := k) z D' → ∀ u, w707046 D u = w707046 D z * w707046 D' u
def w866873 : Prop := w159674 fun k K σ _ _ _ _ _ => ∀ O (u : σ → K) i, w220459 k O u i → w927134 k O ∧ (∀ j, u j ∈ O) ∧ (∃ π, w369767 O π) ∧ (∀ π, w369767 O π → w220459 k O (Function.update u i π) i) ∧
  (∀ D, w387038 (k := k) u D → ∀ z : σ → K, O.valuation (w707046 D z * u i) ≤ ∏ j, O.valuation (z j) ∧ ((∀ j, z j ∈ O) → O.valuation (w707046 D z * u i) < 1)) ∧
  ∀ (S : Type) [Field S] [Algebra k S] (φ : O →+* S) (w : {j // j ≠ i} → S), Function.Surjective φ → IsLocalHom φ →
    (∀ c : k, ∃ h, φ ⟨algebraMap k K c, h⟩ = algebraMap k S c) → (∀ j, ∃ h, φ ⟨u j.1, h⟩ = w j) → v021549 k S ∧ IsTranscendenceBasis k w
def w999701 : Prop := w558847 fun k K σ _ _ _ _ _ _ D => ∀ O, w927134 k O → (∀ a, w588642 D O 1 a 1) ∨ ∃ (u : σ → K) (i : σ), w220459 k O u i ∧ w369767 O (u i)
def w584885 : Prop := w046856 fun k K _ _ _ => ∀ (O : ValuationSubring K) θ (χ : Polynomial k) (δ : Derivation ℤ K K), w862183 O θ χ →
  w746031 δ O (range (algebraMap k K)) → w746031 δ O (adjoin k {θ})
def w494866 : Prop := w159674 fun k K σ _ _ _ _ _ => ∀ O (u : σ → K) i, w220459 k O u i → (∃ h, IsIntegral (O.comap (algebraMap (adjoin k (range u)) K)) h ∧ O.valuation h = 1 ∧
    ∀ O', w220459 k O' u i → O' = O ∨ O'.valuation h < 1) ∧
  (w369767 O (u i) → ∃ (θ : K) (χ : Polynomial (adjoin k (range u))), adjoin (adjoin k (range u)) {θ} = ⊤ ∧ w862183 O θ χ)
def w951829 : Prop := w159674 fun k K σ _ _ _ _ _ => ∀ O (u : σ → K) i (δ : Derivation ℤ K K), w220459 k O u i → w369767 O (u i) →
  w746031 δ O (range (algebraMap k K) ∪ range u) → w746031 δ O univ
def w931621 : Prop := w558847 fun k K σ _ _ _ _ _ z D => ∀ O, w927134 k O → w588642 D O 1 1 (ht z O ^ (2 * Fintype.card σ)) ∧
  (∀ (u : σ → K) i m g γ, w220459 k O u i → w369767 O (u i) → (w588642 D O m g γ ↔ O.valuation g ≤ γ * O.valuation (w707046 D u) ^ m)) ∧
  ∀ m g γ, w588642 D O m g γ → (∀ g', w588642 D O m g' γ → w588642 D O m (g + g') γ) ∧ (∀ m' g' γ', w588642 D O m' g' γ' → w588642 D O (m + m') (g * g') (γ * γ')) ∧
    ∀ a γ', O.valuation a * γ ≤ γ' → w588642 D O m (a * g) γ'
def w648548 : Prop := w170348 fun k F L K _ _ _ _ _ _ _ _ j => ∀ (σ τ : Type) [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (z : σ → K) D (y : τ → L) D',
  w387038 (k := k) z D → w387038 (k := F) y D' → Algebra.IsAlgebraic (adjoin F (range j)) L →
    ∃ φ ≠ 0, ∀ O, w927134 F O → ∀ u, (∀ i, j (u i) ∈ O) → w588642 D' O 1 (φ * j (w707046 D u)) 1
def w243048 : Prop := w988133 fun k F L _ _ _ _ _ _ => ∀ (σ τ : Type) [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (z : σ → L) D D' (e : τ ↪ σ),
  w387038 (k := k) z D → w387038 (k := F) (z ∘ e) D' → (∀ i ∉ range e, z i ∈ range (algebraMap F L)) →
    (∀ i a, D (e i) a = D' i a) ∧ ∀ O, w927134 F O → ∀ m g γ, w588642 D O m g γ ↔ w588642 D' O m g γ
def w681056 : Prop := w046856 fun k K _ _ _ => ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (z : ι → K) (x : κ → K), (∀ i, IsAlgebraic (adjoin k (range z)) (x i)) →
  ∃ d ≠ 0, ∃ l, ∀ O : ValuationSubring K, Over k O → O.valuation d * ht x O ≤ ht z O ^ l
def w710439 : Prop := w558847 fun k K _ _ _ _ _ _ _ D => ∀ (ι : Type) [Fintype ι] (x : ι → K), (w909576 k K → ∃ m > 0, ∃ g ≠ 0, w161820 D m (fun O => (ht x O)⁻¹) g) ∧
  (Algebra.IsAlgebraic (adjoin k (range x)) K → ∀ m > 0, ∀ g ≠ 0, w161820 D m (fun O => (ht x O)⁻¹) g → w909576 k K)
def w456900 : Prop := w170348 fun k F L K _ _ _ _ _ _ _ _ j => w909576 k K → v021549 F L → Algebra.IsAlgebraic (adjoin F (range j)) L → w909576 F L
def w876214 : Prop := w046856 fun K L _ _ _ => Algebra.IsAlgebraic K L → ∀ g ≠ (0 : L), ∃ e > 0, ∃ N ≠ (0 : K), ∀ (w848696 : ValuationSubring K) (a : K),
  (∀ O : ValuationSubring L, O.comap (algebraMap K L) = w848696 → O.valuation g ≤ O.valuation (algebraMap K L a)) → w848696.valuation N ≤ w848696.valuation a ^ e
def w164138 : Prop := w988133 fun k K L _ _ _ _ _ _ => ∀ (σ ι κ : Type) [Fintype σ] [DecidableEq σ] [Fintype ι] [Fintype κ] (z : σ → L) D (x : κ → K) M (w : Fin M → ι → K) g,
  w387038 (k := k) z D → Algebra.IsAlgebraic (adjoin k (range x)) K → Algebra.IsAlgebraic K L → 0 < M → g ≠ 0 →
  (∀ l, ∃ (θ : L) (χ : Polynomial K), adjoin K {θ} = ⊤ ∧ ∀ O, Over k O → (∀ i, algebraMap K L (w l i) ∈ O) → w862183 O θ χ) →
  w161820 D M (fun O => (ht (algebraMap K L ∘ x) O * ∏ l, ht (algebraMap K L ∘ w l) O)⁻¹) g → w909576 k K
def w969590 : Prop := w170348 fun k F L K _ _ _ _ _ _ _ _ j => ∀ n (s : Fin n → F), AlgebraicIndependent k s → adjoin k (range s) = ⊤ → v021549 k K → v810589 F j →
  w909576 F L → w909576 k K
def w825979 : Prop := w170348 fun k F L K _ _ _ _ _ _ _ _ j => v021549 k K → v810589 F j → w909576 F L → w909576 k K
def w275580 : Prop := w046856 fun K L _ _ _ => ∀ t : L, Transcendental K t → adjoin K {t} = ⊤ → ¬ w909576 K L
def w838171 : Prop := w046856 fun k K _ _ _ => ∀ (ι : Type) [Fintype ι] (s : ι → K) (u : K) (m : ℕ), Transcendental k u → ∃ W ≤ span k (range s),
  (∀ f ∈ W, ∀ O : ValuationSubring K, Over k O → O.valuation (u ^ m * f) ≤ w874281 O s) ∧
  Module.finrank k (span k (range s)) ≤ Module.finrank k W + m * Module.finrank k⟮u⟯ (span k⟮u⟯ (range s))
def w357598 : Prop := (w170348 fun k F L K _ _ _ _ _ _ _ _ j => v021549 k K → v775441 k K → v810589 F j → v775441 F L ∧
    (∀ (ι : Type) (ψ : ι → K), LinearIndependent k ψ → LinearIndependent F (j ∘ ψ)) ∧
    ∀ (F' L' : Type) [Field F'] [Field L'] [Algebra k F'] [Algebra F' L'] [Algebra k L'] [IsScalarTower k F' L'] (j' : K →ₐ[k] L') (s : F →ₐ[k] F'),
      v810589 F' j' → ∃ α : L →ₐ[k] L', (∀ a, α (j a) = j' a) ∧ ∀ c, α (algebraMap F L c) = algebraMap F' L' (s c)) ∧
  w046856 fun k K _ _ _ => v021549 k K → ∀ (F : Type) [Field F] [Algebra k F], ∃ (L : Type) (_ : Field L) (_ : Algebra F L) (_ : Algebra k L) (_ : IsScalarTower k F L)
    (j : K →ₐ[k] L), v810589 F j
def w335149 (p : ∀ (Ω R L I : Type) [Field Ω] [Field R] [Field L] [Algebra Ω R] [Algebra Ω L] [Fintype I] [DecidableEq I], (I → R →ₐ[Ω] L) → Prop) : Prop :=
  w046856 fun Ω R _ _ _ => v021549 Ω R → v775441 Ω R → ∀ (L I : Type) [Field L] [Algebra Ω L] [Fintype I] [DecidableEq I] ι, v499093 ι → p Ω R L I ι
def w896348 : Prop := (w046856 fun Ω R _ _ _ => v021549 Ω R → ∀ (I : Type) [Fintype I], ∃ (L : Type) (_ : Field L) (_ : Algebra Ω L) (ι : I → R →ₐ[Ω] L), v499093 ι) ∧
  w335149 fun Ω R L I _ _ _ _ _ _ _ ι => v021549 Ω L ∧ v775441 Ω L ∧ (w703009 Ω R → w703009 Ω L) ∧
    (∀ (κ : Type) (y : κ → R), IsTranscendenceBasis Ω y → IsTranscendenceBasis Ω fun p : I × κ => ι p.1 (y p.2)) ∧
    (∀ (κ : Type) (ψ : κ → R), LinearIndependent Ω ψ → LinearIndependent Ω fun J : I → κ => ∏ i, ι i (ψ (J i))) ∧
    (∀ i, v810589 (⨆ j : {j // j ≠ i}, (ι j.1).fieldRange :) (ι i)) ∧
    ∀ (L' I' : Type) [Field L'] [Algebra Ω L'] [Fintype I'] (ι' : I' → R →ₐ[Ω] L') (e : I ↪ I'), v499093 ι' → ∃ α : L →ₐ[Ω] L', ∀ i a, α (ι i a) = ι' (e i) a
def w226204 : Prop := w046856 fun F K _ _ _ => ∀ r (ψ : Fin r → K) (B : Matrix (Fin r) (Fin r) F) (μ : K) (δ : Derivation F K K), w909576 F K → v775441 F K →
  LinearIndependent F ψ → adjoin F {a | ∃ i j, a = ψ i / ψ j} = ⊤ → (∀ i, δ (ψ i) = ∑ j, B i j • ψ j + μ * ψ i) → ∃ c : F, B = Matrix.scalar _ c
def w720146 : Prop := w046856 fun k L _ _ _ => ∀ (ι : Type) [Finite ι] (W : ι → IntermediateField k L), (∀ i, w909576 k (W i)) → w909576 k (⨆ i, W i :)
def w994896 : Prop := w170348 fun k F L K _ _ _ _ _ _ _ _ j => IsAlgClosed F → v021549 k K → v775441 k K → v810589 F j → ∀ W : IntermediateField F L, w909576 F W →
  ∃ C : IntermediateField k K, w909576 k C ∧ W ≤ adjoin F (j '' C)
def w642110 : Prop := w159674 fun k K σ _ _ _ _ _ => ∀ (z : σ → K) (A : Subalgebra k K) (a : K), IsTranscendenceBasis k z → A.FG → a ∈ A → a ≠ 0 → a⁻¹ ∉ A →
  ∃ (O : ValuationSubring K) (u : σ → K) (i : σ), w220459 k O u i ∧ (A : Set K) ⊆ O ∧ O.valuation a < 1
def w872263 : Prop := w988133 fun k Ω R _ _ _ _ _ _ => v021549 k R → ∀ (τ κ : Type) [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] (t : τ → Ω) (u : τ ⊕ κ → R) O i,
  IsTranscendenceBasis k t → w220459 k O u i → Over Ω O ∨ ∃ (u₀ : τ → Ω) (w : κ → R) (i₀ : τ), w220459 k O (Sum.elim (algebraMap Ω R ∘ u₀) w) (.inl i₀) ∧
    w220459 k (O.comap (algebraMap Ω R)) u₀ i₀ ∧ w369767 (O.comap (algebraMap Ω R)) (u₀ i₀) ∧ IsTranscendenceBasis Ω w
def w762566 : Prop := w558847 fun k _ _ _ _ _ _ _ _ D => ∀ m > 0, ∀ g, w161820 D m (fun _ => 1) g → ∀ O, Over k O → w588642 D O m g 1
end w803620
