module
public import P.M34407

@[expose] public section

noncomputable section
namespace w439130.V.w618655.v074912
open MvPolynomial

def w852506 : Prop := ∀ (E : w198150) (g : ℕ) (γ : Type) [Fintype γ] (c : γ → E.K), (∀ i, w854558 g E.y (c i)) →
  ∃ (s : Finset γ) (t : Finset E.τ), s.card + t.card = Fintype.card E.τ ∧
    AlgebraicIndependent ℚ (Sum.elim (fun i : s => c i) (fun i : t => E.y i)) ∧
    AlgebraicIndependent (gen c) (fun i : t => E.y i)

def w881870 : Prop := ∀ (K : Type) [Field K] [CharZero K] (τ γ κ ι : Type) [Fintype κ] [Fintype ι]
  (u : τ → K) (c : γ → K) (e : κ → K) (Q : MvPolynomial (τ ⊕ γ) ℤ) (P : Option ι → κ → MvPolynomial (τ ⊕ γ) ℤ)
  (v : Option ι → K) (b : ι → K), AlgebraicIndependent (gen c) u → LinearIndependent (gen (Sum.elim u c)) e →
  aeval (Sum.elim u c) Q ≠ 0 → (∀ m, aeval (Sum.elim u c) Q * v m = ∑ k, aeval (Sum.elim u c) (P m k) * e k) →
  (∀ j, b j ∈ gen c) → ((∑ j, b j * v (some j) = v none) ↔ ∀ (k : κ) (β : τ →₀ ℕ),
    ∑ j, b j * aeval c ((sumAlgEquiv ℤ τ γ (P (some j) k)).coeff β) = aeval c ((sumAlgEquiv ℤ τ γ (P none k)).coeff β))

section
variable (G : ℕ → ℕ)

def w196431 : Prop := ∀ (E : w198150) (g : ℕ) (τ' : Type) [Fintype τ'] (y' : τ' → E.K) (x : E.K),
  Fintype.card τ' = Fintype.card E.τ → E.w889322 g y' → w854558 g E.y x → w854558 (G g) y' x

def w452771 : Prop := ∀ (E : w198150) (g : ℕ) (γ κ μ : Type) [Fintype γ] [Fintype κ] [Fintype μ]
  (w : γ → E.K) (e : κ → E.K) (v : μ → E.K), (∀ i, E.y i ∈ gen w) → E.w889322 g w → E.w889322 g e → Fintype.card μ ≤ g →
  (∀ m, w854558 g E.y (v m) ∧ v m ∈ Submodule.span (gen w) (Set.range e)) →
    ∃ (Q : MvPolynomial γ ℤ) (P : μ → κ → MvPolynomial γ ℤ), v992012 (G g) Q ∧ (∀ m k, v992012 (G g) (P m k)) ∧
      aeval w Q ≠ 0 ∧ ∀ m, aeval w Q * v m = ∑ k, aeval w (P m k) * e k

end

def w269567 : Prop := ∀ G, v834387 G → w196431 fun g => G (g + 1)

def w641547 : Prop := w648276 → w450958 → ∀ G, w767388 G → w112208 G → Quot G → w452771 G^[4]

def w074238 : Prop := w648276 → w450958 → w852506 → w881870 → ∀ G, w767388 G →
  w196431 (fun g => G (g + 1)) → w452771 G^[4] → v801307 G → w199437 G → Span G^[10]

def w933948 : Prop := w648276 → w450958 → w852506 → w881870 → w269567 →
  w641547 → w074238 → w556550

end w439130.V.w618655.v074912
