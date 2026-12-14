import P.M50520
import P.M13943
import P.M38281

set_option autoImplicit false
noncomputable section
namespace w957154.V
open MvPolynomial Filter Topology Classical w848704 w957154.A Metric
open Function (Injective)
open Module (finrank)

def w430761 {ι : Type} (T : Set (ι → ℂ)) : Set (ι → ℂ) := {x | ∀ P : v921748 ι, (∀ y ∈ T, eval y P = 0) → eval x P = 0}
def w403940 {ι : Type} {n : ℕ} (Z : Set (ι → ℂ)) (c : Fin n → ι) : Prop := ∀ A : v921748 (Fin n), (∀ x ∈ Z, eval (x ∘ c) A = 0) → A = 0
def w711017 : Prop := ∀ (ι : Type) [Fintype ι] (Z : Set (ι → ℂ)), (∀ n (c : Fin n → ι), w403940 Z c → n ≤ dim Z) ∧ (Z.Nonempty → ∃ c : Fin (dim Z) → ι, w403940 Z c) ∧
  (∀ Z', Z' ⊆ w430761 Z → dim Z' ≤ dim Z) ∧ (∀ p : Ideal (v921748 ι), p.IsPrime → (∀ P, P ∈ p ↔ ∀ x ∈ Z, eval x P = 0) → v973332 p (dim Z)) ∧
  ∀ (Ω : Type) [Field Ω] [Algebra ℂ Ω] (y : ι → Ω), (∀ P : v921748 ι, aeval y P = 0 ↔ ∀ x ∈ Z, eval x P = 0) → w955610.v159054 ℂ (Set.range y) = dim Z
def w319078 : Prop := ∀ (ι Ω : Type) [Fintype ι] [Field Ω] [Algebra ℂ Ω] (Z : Set (ι → ℂ)) (y : ι → Ω), y ≠ 0 → (∀ x ∈ Z, ∀ c : ℂ, c ≠ 0 → c • x ∈ Z) →
  (∀ e (P : v921748 ι), P.IsHomogeneous e → (aeval y P = 0 ↔ ∀ x ∈ Z, eval x P = 0)) → w955610.v159054 ℂ (w955610.v343061 y) + 1 = dim Z
def w625077 (P : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E], Prop) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E], P E
def w291498 : Prop := w625077 fun E _ _ _ => (w625077 fun F _ _ _ => ∀ f : E → F, Differentiable ℂ f → AnalyticOnNhd ℂ f Set.univ) ∧ ∀ f : E → ℂ, Differentiable ℂ f →
  (f ≠ 0 → Dense {x | f x ≠ 0}) ∧ ∀ (M : AddSubgroup E) x, (∀ v ∈ M, ∀ n : ℕ, ((n : ℂ) + 1)⁻¹ • v ∈ M) → (∀ v ∈ M, f (x + v) = 0) →
    ∀ v ∈ Submodule.span ℂ (M : Set E), f (x + v) = 0
def v857391 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E → F) (p : E) : ℕ :=
  finrank ℂ (LinearMap.range (fderiv ℂ f p).toLinearMap)
def w195121 : Prop := w625077 fun E _ _ _ => w625077 fun F _ _ _ => ∀ f : E → F, Differentiable ℂ f → ∃ (p : E) (π : F →L[ℂ] Fin (v857391 f p) → ℂ) (h : (Fin (v857391 f p) → ℂ) → F),
  AnalyticAt ℂ h (π (f p)) ∧ (∀ᶠ x in 𝓝 p, f x = h (π (f x))) ∧ ((∀ᶠ x in 𝓝 p, f x = f p → x = p) → Injective (fderiv ℂ f p))
def w705103 : Prop := w625077 fun E _ _ _ => ∀ (ι : Type) [Fintype ι] (f : E → ι → ℂ), Differentiable ℂ f → ∀ p, v857391 f p ≤ dim (Set.range f)
def w123946 {X ι : Type} (f : X → ι → ℂ) (g : X → ℂ) : Prop := ∃ Q : Polynomial (v921748 ι), (∀ x, Q.eval₂ (eval (f x)) (g x) = 0) ∧ ∃ x, Q.map (eval (f x)) ≠ 0
def w444517 : Prop := w625077 fun E _ _ _ => ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (f : E → ι → ℂ) (w : E → κ → ℂ), Differentiable ℂ f → Differentiable ℂ w →
  (∃ p : Ideal (v921748 ι), p.IsPrime ∧ ∀ P, P ∈ p ↔ ∀ x, eval (f x) P = 0) ∧ ((∀ k, w123946 f (w · k)) → dim (Set.range w) ≤ dim (Set.range f)) ∧
  dim (Set.range fun x => Sum.elim (f x) (w x)) ≤ dim (Set.range f) + Fintype.card κ ∧
  (dim (Set.range fun x => Sum.elim (f x) (w x)) ≤ dim (Set.range f) → ∀ k, w123946 f (w · k)) ∧
  ∀ k, w123946 f (w · k) → (∃ x, w x k ≠ 0) → ∃ P : v921748 ι, (∃ x, eval (f x) P ≠ 0) ∧ ∀ x, w x k = 0 → eval (f x) P = 0
def w971083 : Prop := w625077 fun E _ _ _ => ∀ (ι : Type) [Fintype ι] (p : Ideal (v921748 ι)), v973332 p (finrank ℂ E) → ∃ w ∉ p, ∀ (γ : E → ι → ℂ) z, AnalyticAt ℂ γ z →
  (∀ᶠ u in 𝓝 z, γ u ∈ w142202 p) → Injective (fderiv ℂ γ z) → eval (γ z) w ≠ 0 → map γ (𝓝 z) = 𝓝[w142202 p] γ z

abbrev w053045 (g : ℕ) := Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ)
abbrev w829584 {g : ℕ} (b : w053045 g) : Submodule ℤ (Fin g → ℂ) := .span ℤ (Set.range b)
section w684822
variable {g : ℕ} {τ ι : Type} [Fintype τ] [Fintype ι] (b : w053045 g) (χ : ι → τ → ℤ) (Ψ : (Fin g → ℂ) × (τ → ℂ) → ι → ℂ)
def w646443 (l : Fin g → ℂ) (a : (Fin g → ℂ) →ᵃ[ℂ] τ → ℂ) : Prop := ∀ z u, Ψ (z + l, u + a z) = Ψ (z, u)
structure w879484 : Prop where
  w499379 : Differentiable ℂ Ψ
  w648953 : ∀ z u s i, Ψ (z, u + s) i = Complex.exp (∑ j, χ i j * s j) * Ψ (z, u) i
  w443008 : ∀ l ∈ w829584 b, ∃ a, w646443 Ψ l a
def w488775 (x : ι → ℂ) : Prop := ∀ z (w : τ → ℝ), (∀ i, Ψ (z, 0) i ≠ 0 → ∑ j, χ i j * w j ≤ 0) → (∀ i, x i ≠ 0 → 0 ≤ ∑ j, χ i j * w j) → w = 0
end w684822
def w817750 (P : ∀ {g : ℕ} {τ ι : Type} [Fintype τ] [Fintype ι], w053045 g → (ι → τ → ℤ) → ((Fin g → ℂ) × (τ → ℂ) → ι → ℂ) → Prop) : Prop :=
  ∀ g (τ ι : Type) [Fintype τ] [Fintype ι] (b : w053045 g) (χ : ι → τ → ℤ) Ψ, w879484 b χ Ψ → P b χ Ψ
def w864606 : Prop := ∀ g (τ ι : Type) (b : w053045 g) (Ψ : (Fin g → ℂ) × (τ → ℂ) → ι → ℂ), (∀ l, ∃ a, w646443 Ψ (b l) a) → ∀ l ∈ w829584 b, ∃ a, w646443 Ψ l a
def w345837 : Prop := w817750 fun {_ _ ι _ _} _ _ Ψ => ∀ p, ∃ R > (0 : ℝ), ∃ C : ℕ, ∀ (P : v921748 ι) (M : ℝ), (∀ x ∈ closedBall p R, ‖eval (Ψ x) P‖ ≤ M) →
  ∀ x ∈ ball p (3 * R), ‖eval (Ψ x) P‖ ≤ 2 ^ (C * P.totalDegree) * M
def w968467 : Prop := w817750 fun _ _ Ψ => ∃ p, dim (Set.range Ψ) ≤ v857391 Ψ p
def w790912 : Prop := w711017 → w291498 → w195121 → w345837 → w968467
def w636315 : Prop := w817750 fun {_ τ _ _ _} b χ Ψ => ∀ p₀, Injective (fderiv ℂ Ψ p₀) → ∃ (J : _ → Unit → ℂ) (m : Unit → τ → ℤ),
  w879484 b (Sum.elim χ m) (fun p => Sum.elim (Ψ p) (J p)) ∧ J p₀ () ≠ 0 ∧ ∀ p, J p () ≠ 0 → Injective (fderiv ℂ Ψ p)
def w487890 : Prop := w817750 fun b χ Ψ => ∀ x, w488775 χ Ψ x → (x ∈ closure (Set.range Ψ) → x ∈ Set.range Ψ) ∧ ∃ K, IsCompact K ∧ ∀ᶠ x' in 𝓝 x, ∀ z u, Ψ (z, u) = x' →
  ∃ l ∈ w829584 b, ∃ a, w646443 Ψ l a ∧ (z + l, u + a z) ∈ K
def w335732 : Prop := w817750 fun {g τ _ _ _} _ χ Ψ => dim (Set.range Ψ) = g + Fintype.card τ → (∃ x ∈ w430761 (Set.range Ψ), w488775 χ Ψ x) → w430761 (Set.range Ψ) ⊆ closure (Set.range Ψ)
def w131408 : Prop := w711017 → w291498 → w444517 → w971083 → w968467 → w636315 → w487890 → Z.w911734 → w335732
def w537072 : Prop := ∀ g (b : w053045 g) (ψ : (Fin g → ℂ) →ₗ[ℝ] Fin g → ℂ), Injective ψ → (∀ l ∈ w829584 b, ψ l ∈ w829584 b) → ∃ N : ℕ, 0 < N ∧ ∀ z, ψ z ∈ w829584 b → N • z ∈ w829584 b
def w230390 : Prop := ∀ t (L : Submodule ℂ (Fin t → ℂ)), ∃ (r N : ℕ) (n m : Fin r → Fin t → ℤ), 0 < N ∧ (∀ k k', ∑ j, n k j * m k' j = if k = k' then (N : ℤ) else 0) ∧
  (∀ k, ∀ s ∈ L, ∑ j, n k j * s j = 0) ∧ ∀ s : Fin t → ℂ, (∀ k, ∑ j, n k j * s j = 0) → ∀ n' : Fin t → ℤ, (∀ s' ∈ L, ∑ j, n' j * s' j = 0) → ∑ j, n' j * s j = 0
def w479791 : Prop := ∀ t (ι : Type) [Fintype ι] (χ : ι → Fin t → ℤ) (x : ι → ℂ) (L : Submodule ℂ (Fin t → ℂ)) (s : Fin t → ℂ),
  (∀ n : Fin t → ℤ, (∀ s' ∈ L, ∑ j, n j * s' j = 0) → ∑ j, n j * s j = 0) → let e := fun (s : Fin t → ℂ) i => Complex.exp (∑ j, χ i j * s j) * x i; e s ∈ w430761 (e '' L)

def w535799 : Prop := ∀ (ι : Type) [Fintype ι] d (F : ι → v921748 ι), 0 < d → (∀ i, (F i).IsHomogeneous d) → (∀ x, ev F x = 0 → x = 0) →
  (bind₁ F : v921748 ι →ₐ[ℂ] v921748 ι).toRingHom.IsIntegral ∧ ∀ x ≠ 0, ∀ᶠ x' in 𝓝 x, (∃ c : ℂ, ev F x' = c • ev F x) → ∃ c : ℂ, x' = c • x
def w811879 : Prop := ∀ (ι κ : Type) [Fintype κ] (w : ι → κ) (Q : Ideal (v921748 ι)), Q.IsPrime → ∃ Q' : Ideal (v921748 ι), Q'.IsPrime ∧
  ∀ P, P ∈ Q' ↔ ∀ c : κ → ℂ, (∀ k, c k ≠ 0) → bind₁ (fun i => C (c (w i)) * X i) P ∈ Q
def w161820 {R : Type} [CommRing R] (φ : R →+* R) : Prop := ∀ P Q : Ideal R, P.IsPrime → Q.IsPrime → Q ≤ P.comap φ → ∃ P' ≤ P, P'.IsPrime ∧ P'.comap φ = Q
def w876214 : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R] (φ : R →ₐ[ℂ] R), φ.toRingHom.IsIntegral →
  ∃ (R' : Type) (_ : CommRing R') (_ : Algebra ℂ R') (i : R →ₐ[ℂ] R') (φ' : R' →+* R'), Algebra.FiniteType ℂ R' ∧ Injective i ∧ i.toRingHom.IsIntegral ∧
    (∀ x, φ' (i x) = i (φ x)) ∧ w161820 φ'
def w728383 {X : Type} (f : X → X) (x : X) : Prop := ∃ a b, a < b ∧ f^[b] x = f^[a] x
def w697402 : Prop := ∀ (A R : Type) [CommRing A] [CommRing R] [IsNoetherianRing R] (j : A →+* R) (ψ : A →+* A) (φ : R →+* R) (m : Ideal A) (P : Ideal R),
  ψ.IsIntegral → (∀ x, φ (j x) = j (ψ x)) → w161820 φ → m.IsMaximal → w728383 (Ideal.comap ψ) m → P ∈ (m.map j).minimalPrimes → w728383 (Ideal.comap φ) P
def w853529 : Prop := ∀ (κ R : Type) [Fintype κ] [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R] (φ : R →ₐ[ℂ] R) (j : v921748 κ →ₐ[ℂ] R) (θ : κ → v921748 κ)
  (Q : Ideal R), φ.toRingHom.IsIntegral → (bind₁ θ : v921748 κ →ₐ[ℂ] v921748 κ).toRingHom.IsIntegral → (∀ x, φ (j x) = j (bind₁ θ x)) → Q ∈ ((Q.comap j).map j).minimalPrimes →
  (∃ᶠ s in gen (Q.comap j), w728383 (ev θ) s) → ∀ a ∉ Q, ∃ P : Ideal R, P.IsPrime ∧ Q ≤ P ∧ a ∉ P ∧ w728383 (Ideal.comap φ) P
def w532019 : Prop := w261321 → w390190 → w876214 → w697402 → w853529
def w246454 : Prop := ∀ (ι : Type) [Fintype ι] d (F : ι → v921748 ι) (p : Ideal (v921748 ι)), 2 ≤ d → (∀ i, (F i).IsHomogeneous d) → (∀ x, ev F x = 0 → x = 0) → p.IsPrime →
  (∀ x ∈ w142202 p, ∀ c : ℂ, c • x ∈ w142202 p) → p.comap (bind₁ F) = p → ∃ᶠ x in gen p, ∃ π > 0, ∃ c : ℂ, (ev F)^[π] x = c • x
def w188861 : Prop := ∀ N d (f : w201436 ℂ N d) (p : Ideal (v921748 (Fin (N + 1)))), 2 ≤ d → p.IsPrime → w728383 (Ideal.comap (bind₁ f.F)) p → ∀ A ∉ p,
  ∃ x ∈ f.w946676, eval x A ≠ 0 ∧ x ∈ w430761 {y | ∃ c : ℂ, c ≠ 0 ∧ c • y ∈ w142202 p}
def w455935 : Prop := w261321 → w390190 → w811879 → w246454 → w188861
def w052633 : Prop := ∀ N M (Γ Z : Set (Fin (N + 1) ⊕ Fin (M + 1) → ℂ)) S, w052667 Γ → w667230 S → Maximal (fun Z' => w052667 Z' ∧ Z' ⊆ Γ ∧ ∀ p ∈ Z', p ∘ Sum.inr ∈ S) Z →
  ∀ Q : Ideal (v921748 _), Q.IsPrime → (∀ P, (∀ x ∈ Γ, eval x P = 0) → P ∈ Q) → (∀ P, (∀ x ∈ S, eval x P = 0) → rename Sum.inr P ∈ Q) → (∀ P ∈ Q, ∀ x ∈ Z, eval x P = 0) →
    ∀ P, (∀ x ∈ Z, eval x P = 0) → P ∈ Q
def w207974 : Prop := ∀ N d (f : w201436 ℂ N d) Y, 2 ≤ d → w667230 Y → (w486858 f.w946676 Y → w486858 {x | w728383 f.v987712 x} Y) ∧
  ∀ n, w486858 f.w946676 (w430761 (f.v987712^[n] '' Y)) → w486858 f.w946676 Y
def w799556 : Prop := ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [Algebra ℂ R] (L : Submodule ℂ R) n (G : Fin n → R), ∃ h : Fin n → R, (∀ i, h i ∈ L) ∧
  ∀ P : Ideal R, P.IsPrime → (∀ i, G i + h i ∈ P) → (∃ x ∈ L, x ∉ P) → n ≤ P.height
def w000310 : Prop := w799556 → w521412
end w957154.V
