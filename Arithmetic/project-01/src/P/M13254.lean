import P.M33801
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w901613.w885523
open MvPolynomial IntermediateField Matrix w955610
noncomputable section

variable {k ι τ Ω : Type} [Field k] [Fintype ι] [DecidableEq ι] [Field Ω] [Algebra k Ω]

structure v838904 (d : ℕ) (F : ι → MvPolynomial ι k) : Prop where
  two : 2 ≤ d
  hom : ∀ i, (F i).IsHomogeneous d
  w721993 : ∀ y : ι → k, (∀ i, eval y (F i) = 0) → y = 0
def v644959 (F : ι → MvPolynomial ι k) (y : ι → k) : ι → k := fun i => eval y (F i)
def w231743 (k₀ : Subfield k) (P : MvPolynomial τ k) : Prop := ∀ α, P.coeff α ∈ k₀
def w366016 (k₀ : Subfield k) : Prop := ∀ c : k, IsAlgebraic k₀ c → c ∈ k₀
def w219229 (k₀ : Subfield k) (d : ℕ) (F : ι → MvPolynomial ι k) : Prop := ∃ (g : Matrix ι ι k) (G : ι → MvPolynomial ι k),
  g.det ≠ 0 ∧ v838904 d G ∧ (∀ i, w231743 k₀ (G i)) ∧ ∀ y, v644959 F (g *ᵥ y) = g *ᵥ v644959 G y
def w703009 (k₀ : Subfield k) (w : τ → Ω) : Prop := ∀ P Q : MvPolynomial τ k, aeval w P = 0 → aeval w Q ≠ 0 →
  ∃ a : τ → k, (∀ i, a i ∈ k₀) ∧ eval a P = 0 ∧ eval a Q ≠ 0
structure Lift (F : ι → MvPolynomial ι k) (x : ι → Ω) (φ : Ω →ₐ[k] Ω) : Prop where
  ind : AlgebraicIndependent k x
  alg : ∀ a : Ω, IsAlgebraic (adjoin k (Set.range x)) a
  app : ∀ i, φ (x i) = aeval x (F i)
def w746031 (k : Type) [Field k] [Algebra k Ω] (v : τ → Ω) (ψ : Ω → Ω) : Prop := ∀ i, ∃ (j : τ) (c : k), ψ (v i) = c • v j

def w277387 : Prop := ∀ (k ι : Type) [Field k] [IsAlgClosed k] [Fintype ι] (d : ℕ) (F : ι → MvPolynomial ι k), v838904 d F →
  ∀ q : MvPolynomial ι k, q ≠ 0 → ∃ y a b, b < a ∧ (v644959 F)^[a] y = (v644959 F)^[b] y ∧ eval y q ≠ 0
def w854589 : Prop := ∀ (k ι τ Ω : Type) [Field k] [IsAlgClosed k] [CharZero k] [Fintype ι] [DecidableEq ι] [Nontrivial ι] [Field Ω]
  [IsAlgClosed Ω] [Algebra k Ω] (k₀ : Subfield k) (d : ℕ) (F : ι → MvPolynomial ι k) (x : ι → Ω) (φ : Ω →ₐ[k] Ω) (v : τ → Ω),
  w366016 k₀ → v838904 d F → Lift F x φ → (∀ r ∈ v343061 x, IsAlgebraic (adjoin k (Set.range v)) r) → w703009 k₀ (Sum.elim v (φ ∘ v)) →
  w219229 k₀ d F
def w938007 : Prop := ∀ (k ι τ Ω : Type) [Field k] [IsAlgClosed k] [CharZero k] [Fintype ι] [DecidableEq ι] [Nontrivial ι] [Field Ω]
  [IsAlgClosed Ω] [Algebra k Ω] (k₀ : Subfield k) (d : ℕ) (F : ι → MvPolynomial ι k) (x : ι → Ω) (φ : Ω →ₐ[k] Ω) (v : τ → Ω),
  w366016 k₀ → v838904 d F → Lift F x φ → (∀ r ∈ v343061 x, IsAlgebraic (adjoin k (Set.range v)) r) → w703009 k₀ v → w746031 k v φ →
  v159054 k (Set.range v) ≤ 2 → (∃ s : Fin 3 → τ, (∀ i, v (s i) ≠ 0) ∧ ∀ (n : Fin 3 → ℤ) (c : k),
    ∏ i, v (s i) ^ n i = algebraMap k Ω c → n = 0) →
  w219229 k₀ d F ∨ ∃ u ∈ adjoin k (Set.range v), Transcendental k u ∧ IsAlgebraic k⟮u⟯ (φ u) ∧ ∀ (ψ : Ω ≃+* Ω) (w652736 : k ≃+* k),
    (∀ c, ψ (algebraMap k Ω c) = algebraMap k Ω (w652736 c)) → w746031 k v ψ → IsAlgebraic k⟮u⟯ (ψ u)
def w453472 : Prop := ∀ (k ι : Type) [Field k] [IsAlgClosed k] [CharZero k] [Fintype ι] (k₀ : Subfield k) (q : MvPolynomial ι k),
  w366016 k₀ → Prime q → ((∃ r, r ≠ 0 ∧ w231743 k₀ r ∧ q ∣ r) ∨ ∃ d F, v838904 d F ∧ (∀ i, w231743 k₀ (F i)) ∧ q ∣ bind₁ F q) →
  ∃ c : k, c ≠ 0 ∧ w231743 k₀ (c • q)
def w028416 : Prop := ∀ (k ι : Type) [Field k] [IsAlgClosed k] [CharZero k] [Fintype ι] [DecidableEq ι] (k₀ : Subfield k)
  (d e l : ℕ) (F G : ι → MvPolynomial ι k), w366016 k₀ → v838904 d F → 0 < l → v644959 G = (v644959 F)^[l] → w219229 k₀ e G → w219229 k₀ d F

end
end w901613.w885523
