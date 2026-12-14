import P.M32798

set_option autoImplicit false
noncomputable section
namespace GT
open MvPolynomial w848704 w722121

section w382262
variable (k K : Type) [Field k] [Field K] [Algebra k K]
variable {k K} in
def v703907 {n : ℕ} (D : Fin n → Derivation k K K) (m : ℕ) (g : K) : Prop :=
  ∀ O : ValuationSubring K, IsDiscreteValuationRing O → (∀ c : k, algebraMap k K c ∈ O) →
    ∃ (a : O) (u : Fin n → O), g = a * (Matrix.of fun i j => D i (u j)).det ^ m
def w909576 : Prop := (⊤ : IntermediateField k K).FG ∧
  ∃ (n : ℕ) (z : Fin n → K) (D : Fin n → Derivation k K K) (m : ℕ) (g : K), IsTranscendenceBasis k z ∧
    (Matrix.of fun i j => D i (z j)) = 1 ∧ 0 < m ∧ g ≠ 0 ∧ v703907 D m g ∧ ∀ i, v703907 D m (g * z i)
end w382262

section w910270
variable {Ω : Type} [Field Ω] {N d n : ℕ}
def w694117 (x y : Fin (N + 1) → Ω) : Prop := ∃ c : Ω, c ≠ 0 ∧ x = c • y
abbrev w300491 (N d n : ℕ) (Ω : Type) : Type := v405338 N d ⊕ Fin n × Fin (N + 1) → Ω
def w300491.f (p : w300491 N d n Ω) : v405338 N d → Ω := fun i => p (.inl i)
def w300491.γ (p : w300491 N d n Ω) (v : Fin n) : Fin (N + 1) → Ω := fun i => p (.inr (v, i))
def w910270 (N d : ℕ) (Ω : Type) [Field Ω] (Φ : Fin n → Fin n) : Set (w300491 N d n Ω) :=
  {p | p.f ∈ v879065 N d Ω ∧ (∀ v, p.γ v ≠ 0) ∧ (∀ v w, w694117 (p.γ v) (p.γ w) → v = w) ∧ ∀ v, w694117 (v987712 p.f (p.γ v)) (p.γ (Φ v))}
def v905798 (Φ : Fin n → Fin n) : Subgroup (Equiv.Perm (Fin n)) := Subgroup.closure {α | ∀ v, α (Φ v) = Φ (α v)}
def v463352 (A : Subgroup (Equiv.Perm (Fin n))) (p q : w300491 N d n Ω) : Prop :=
  ∃ α ∈ A, ∃ g : (Fin (N + 1) → Ω) ≃ₗ[Ω] (Fin (N + 1) → Ω),
    (∀ x, v987712 q.f (g x) = g (v987712 p.f x)) ∧ ∀ v, w694117 (q.γ v) (g (p.γ (α v)))
variable (k : Type) [Field k] [Algebra k Ω]
def w265185 (A : Subgroup (Equiv.Perm (Fin n))) (p : w300491 N d n Ω) : IntermediateField k Ω :=
  IntermediateField.fixedField (Subgroup.closure {σ : Ω ≃ₐ[k] Ω | v463352 A p (σ ∘ p)})
def w597018 (Φ : Fin n → Fin n) (p : w300491 N d n Ω) : Prop :=
  p ∈ w910270 N d Ω Φ ∧ ∀ P, aeval p P = 0 ↔ ∀ q ∈ w910270 N d k Φ, eval q P = 0
def v724991 (C μ : ℕ) (f : v405338 N d → Ω) : Prop :=
  ∀ (n : ℕ) (Φ : Fin n → Fin n), ∀ A ≤ v905798 Φ, C ≤ {v : Fin n | (MulAction.orbit A v).ncard ≤ μ}.ncard →
    ∀ p ∈ w910270 N d Ω Φ, p.f = f → ∀ K ≤ w265185 k A p, K.relfinrank (w265185 k A p) ∈ Set.Icc 1 μ → w909576 k K
end w910270

def v783589 (p : ∀ (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], Prop) : Prop :=
  ∀ (k Ω : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω], p k Ω

def v049073 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (N d n : ℕ) (Φ : Fin n → Fin n), 1 ≤ N → 2 ≤ d →
  (w910270 N d k Φ).Nonempty → w508020 (w910270 N d k Φ) (w910270 N d k Φ) ∧
    ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra k Ω) (p : w300491 N d n Ω), w597018 k Φ p ∧ AlgebraicIndependent k p.f
def w324258 : Prop := ∀ N d, 1 ≤ N → 2 ≤ d → ∃ C, v783589 fun k Ω _ _ _ => ∀ n ≥ C, ∀ (Φ : Fin n → Fin n) (p : w300491 N d n Ω),
  w597018 k Φ p → w909576 k (w265185 k ⊥ p) ∧ Algebra.trdeg k (w265185 k ⊥ p) + (N + 1) ^ 2 = Fintype.card (v405338 N d)
def w593203 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (N d C : ℕ), 1 ≤ N → 2 ≤ d →
  ∃ n ≥ C, ∃ (Φ : Fin n → Fin n) (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra k Ω) (p : w300491 N d n Ω),
    w597018 k Φ p ∧ (w265185 k (v905798 Φ) p).FG ∧ ¬ w909576 k (w265185 k (v905798 Φ) p)
def w772194 : Prop := ∀ N d μ, 1 ≤ N → 2 ≤ d → ∃ (C : ℕ) (Ψ : MvPolynomial (v405338 N d) ℤ), Ψ ≠ 0 ∧
  v783589 fun k Ω _ _ _ => ∀ f : v405338 N d → Ω, aeval f Ψ ≠ 0 → v724991 k C μ f
def w491952 : Prop := ∀ d μ, 2 ≤ d → ∃ C, v783589 fun k Ω _ _ _ => ∀ f : v405338 1 d → Ω, ¬ v630427 f → v724991 k C μ f
def v084879 : Prop := ∀ d μ, 2 ≤ d → ∃ C, v783589 fun k Ω _ _ _ => ∀ f : v405338 1 d → Ω, v724991 k C μ f
def v173904 : Prop := v783589 fun k Ω _ _ _ => ∀ (q : Polynomial k) (x y : Ω), Squarefree q → Transcendental k x →
  y ^ 2 = Polynomial.aeval x q → (w909576 k (IntermediateField.adjoin k {x, y}) ↔ 5 ≤ q.natDegree)

def v690086 : Prop := v049073 ∧ w324258 ∧ w593203 ∧ w772194 ∧ w491952

end GT
