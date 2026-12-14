import P.M14028
import P.M37235

noncomputable section
namespace w387988.w430892
open NumberField Height Module MvPolynomial w439130.V.w618655

def w192698.v381901 (S : w192698) (g : ℕ) (θ : S.k) : Prop :=
  S.w534570 g θ ∧ ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra S.k K₀) (_ : Algebra S.E K₀) (_ : IsScalarTower S.k S.E K₀)
    (Z : S.G.v294081 K₀) (w737203 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀) (T₀ : Finset (Fin (S.r + 1))),
    S.w470033 g Z w737203 ζ T₀ ∧ S.w213036 Z = Set.univ

def w192698.w113246 (S : w192698) (N : ℕ) (x : S.G.v294081 S.E) : Prop :=
  ∀ O : ValuationSubring S.E, (N : S.E)⁻¹ ∈ O → S.Integral O x

variable (G : ℕ → ℕ)

def w028349 : Prop :=
  ∀ (S : w192698) (g : ℕ) (θ : S.k), S.v381901 g θ → ∀ O : ValuationSubring S.E, S.w966096 O →
    (∀ u : S.G.v294081 S.E, IsOfFinAddOrder u → S.Integral O u) →
    ∀ (q : ℕ) (σ : S.E ≃ₐ[S.k] S.E), 2 ≤ q → q ≤ g → w038048 O q σ → ∃ Φ : Polynomial ℤ, w284851 Φ ∧
      w849874 (G g) Φ ∧ ∀ u : S.G.v294081 S.E, IsOfFinAddOrder u → S.v154270 O (Polynomial.aeval (S.v089970 σ) Φ u) 0

def w784348 : Prop :=
  ∀ (S : w192698) (g : ℕ) (θ : S.k), S.v381901 g θ → ∃ V : Finset S.E, w943134 (G g) V ∧
    ∀ (m : ℕ) (u : S.G.v294081 S.E) y b, m ≠ 0 → m ≤ g → m • u = 0 → u.v753664 y → y b = 1 → ∀ l, y l ∈ V

def w319105 : Prop :=
  ∀ (S : w192698) (g : ℕ) (θ : S.k), S.v381901 g θ → ∃ V : Finset S.E, w943134 (G g) V ∧
    ∀ O : ValuationSubring S.E, (∀ t ∈ V, t ∈ O) → S.w966096 O

def w321079 : Prop :=
  ∀ (g N : ℕ) (k E : Type) [Field k] [NumberField k] [Field E] [Algebra k E] [IsAlgClosure k E] (V : Finset E),
    N ≠ 0 → N.primeFactors.card ≤ g → w943134 g V → ∃ (p : ℕ) (O : ValuationSubring E), p.Prime ∧ ¬ p ∣ N ∧
      g < p ∧ p ≤ G g ∧ O.valuation (p : E) < 1 ∧
      (∀ t ∈ V, t ∈ O) ∧ ∀ F : IntermediateField k E, FiniteDimensional k F →
        (∃ σ ∈ F.fixingSubgroup, ∃ q, 2 ≤ q ∧ q ≤ p ^ (finrank ℚ k * finrank k F) ∧ w038048 O q σ) ∧
          {γ | O.valuation (p : E) ≤ γ ∧ γ ≤ 1 ∧ ∃ a, (∀ τ ∈ F.fixingSubgroup, w038048 O 1 τ → τ a = a) ∧
            O.valuation a = γ}.encard ≤ (finrank ℚ k * finrank k F + 1 : ℕ)

def w903331 : Prop :=
  ∀ (S : w192698) (g : ℕ) (θ : S.k), S.v381901 g θ →
    ∀ (L : Type) [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (δ : S.G.v294081 L) o b T (H : AddSubgroup (S.G.v294081 S.E)), S.w470033 g δ o b T → S.w213036 δ = H →
    ∀ (o : Fin (S.r + 1)) (e : Fin (S.r + 1) → S.E), S.ω.w402805 o e → (0 : S.G.v294081 S.E).v753664 e →
    ∃ (n : ℕ) (f : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E) (V : Finset S.E), n ≠ 0 ∧ n ≤ G g ∧
      w943134 (G g) V ∧ (∀ l, e l ∈ V ∧ ∀ α, (f l).coeff α ∈ V) ∧ (∀ l, eval e (f l) = e l) ∧
      ∀ (p : S.G.v294081 S.E) x, p.v753664 x → x o = 1 → eval x (f o) ≠ 0 → ∃ p' : S.G.v294081 S.E,
        p'.v753664 (fun l => eval x (f l)) ∧ p' - n • p ∈ H ∧
          ∀ s ∈ H, ∀ y, (p + s).v753664 y → y o = 1 → eval y (f o) ≠ 0 → p'.v753664 fun l => eval y (f l)

def w576326 : Prop :=
  ∀ (S : w192698) (g N : ℕ) (θ : S.k), S.v381901 g θ → N ≠ 0 → N.primeFactors.card ≤ g → S.G.w042112 N →
    ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.v294081 Ω) o ξ T (Ψ : S.w101886 g P o ξ T),
    ∀ F : IntermediateField S.k S.E, FiniteDimensional S.k F → finrank S.k F ≤ g →
    ∃ (V : Finset S.E) (σ : S.E ≃ₐ[S.k] S.E) (Φ : Polynomial ℤ), w943134 (G g) V ∧ Ψ.V ⊆ V ∧
      σ ∈ F.fixingSubgroup ∧ (∀ t ∈ V, σ t = t) ∧ w284851 Φ ∧ w849874 (G g) Φ ∧
      ∀ (x : S.G.v294081 S.E) w (n : ℕ), x.v753664 w → w206673 (G g) ξ T w → n ≠ 0 → S.w113246 N x →
        (∀ τ ∈ F.fixingSubgroup, S.v089970 τ (n • x) = n • x) → ∀ τ ∈ F.fixingSubgroup, (∀ t ∈ V, τ t = t) →
          Polynomial.aeval (S.v089970 σ) Φ (S.v089970 τ x - x) ∈ Ψ.H

def w692169 : Prop :=
  ∀ (S : w192698) (g N : ℕ) (θ : S.k), S.v381901 g θ → N ≠ 0 → N.primeFactors.card ≤ g → S.G.w042112 N →
    ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.v294081 Ω) o ξ T (Ψ : S.w101886 g P o ξ T),
    ∀ F : IntermediateField S.k S.E, FiniteDimensional S.k F → finrank S.k F ≤ g →
    ∃ (V : Finset S.E) (R : ℕ), w943134 (G g) V ∧ Ψ.V ⊆ V ∧ R ≠ 0 ∧ R ≤ G g ∧
      ∀ (x : S.G.v294081 S.E) w (n : ℕ), x.v753664 w → w206673 (G g) ξ T w → n ≠ 0 → S.w113246 N x →
        (∀ τ ∈ F.fixingSubgroup, S.v089970 τ (n • x) = n • x) → ∀ τ ∈ F.fixingSubgroup, (∀ t ∈ V, τ t = t) →
          R • (S.v089970 τ x - x) ∈ Ψ.H

def w607783 : Prop := w603568 → w272833 → w366495 → w353635 →
  ∀ G G', v383889 1 G G' → w099719 G → w028349 G'
def w681002 : Prop := ∀ G G' G'', v383889 1 G G' → v383889 1 G' G'' → v483322 G → w301977 G G' → w116109 G →
  w660701 G → w784348 G''
def w327417 : Prop := ∀ G G', v383889 1 G G' → v483322 G → w784348 G → w319105 G'
def w450567 : Prop := ∀ G G', v383889 1 G G' → w624297 G → w321079 G'
def w096695 : Prop :=
  ∀ G G', v383889 1 G G' → v483322 G → w493200 G → w880061 G → w527689 G → w903331 G'
def w699574 : Prop := w353635 → w766761 → w267093 → ∀ G G', v383889 1 G G' → v483322 G →
  w028349 G → w784348 G → w319105 G → w321079 G → w660701 G → w903331 G → w576326 G'
def w476454 : Prop :=
  ∀ G G', v383889 1 G G' → w576326 G → w826494 G → w692169 G'
def w249257 : Prop := w353635 → ∀ G G' G'', v383889 1 G G' → v383889 1 G' G'' → v483322 G →
  w301977 G G' → w403482 G → w116109 G → w283396 G → w692169 G → w398376 G →
  w635549 G → w275913 G → w319105 G → w952844 G → w068261 G → w160085 G''

end w387988.w430892
