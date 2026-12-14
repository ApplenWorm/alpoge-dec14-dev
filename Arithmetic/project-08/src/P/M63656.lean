module
public import P.M09629

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial IntermediateField w439130.V w439130.V.w618655 w351061

def w191786 : Prop := w855826 → ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : v354052 F K) (y : K) (H : ℝ) (q : 𝓑.v185394 → v566686 F K) (P : v499093 𝓑.D (𝓑.v185394 ⊕ Empty))
  (z : v294081 P.L F), (∀ j, w712604 𝓑 y H (q j)) → w342859 𝓑 q → w112320 P z (Sum.elim q Empty.elim) →
    ∀ v : 𝓑.v185394 → AlgebraicClosure F, ∃ S : z.A →+* PowerSeries (AlgebraicClosure F),
      (∀ f m, PowerSeries.coeff m (S f) = MvPolynomial.aeval v (w953457 z (w593185 P (f : P.L) m))) ∧
      ∀ f : z.A, ∃ h : ∀ a, v239065 P a (f : P.L) ∈ z.A,
        PowerSeries.derivative (R := AlgebraicClosure F) (S f) = ∑ a, PowerSeries.C (v a) * S ⟨_, h a⟩

def w310054 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : v354052 F K) (y : K) (H : ℝ) (q : 𝓑.v185394 → v566686 F K) (P : v499093 𝓑.D (𝓑.v185394 ⊕ Empty))
  (z : v294081 P.L F) (v : 𝓑.v185394 → AlgebraicClosure F) (S : z.A →+* PowerSeries (AlgebraicClosure F)),
  (∀ j, w712604 𝓑 y H (q j)) → w342859 𝓑 q → w112320 P z (Sum.elim q Empty.elim) →
  (∀ f m, PowerSeries.coeff m (S f) = MvPolynomial.aeval v (w953457 z (w593185 P (f : P.L) m))) →
  (∀ f : z.A, ∃ h : ∀ a, v239065 P a (f : P.L) ∈ z.A,
    PowerSeries.derivative (R := AlgebraicClosure F) (S f) = ∑ a, PowerSeries.C (v a) * S ⟨_, h a⟩) →
    ∃ (ψ : ∀ j, (q j).1 →+* PowerSeries (AlgebraicClosure F)) (u : 𝓑.v185394 → PowerSeries (AlgebraicClosure F))
      (φ : ℕ → PowerSeries (AlgebraicClosure F)), (∀ j (h : 𝓑.t ∈ (q j).1), ψ j ⟨_, h⟩ = u j) ∧
      (∀ j f, PowerSeries.constantCoeff (ψ j f) = algebraMap F _ (v080867 (q j) f)) ∧
      (∀ j (f : (q j).1) (h : 𝓑.D (f : K) ∈ (q j).1), PowerSeries.derivative (R := AlgebraicClosure F) (ψ j f) =
        ψ j ⟨_, h⟩ * PowerSeries.derivative (R := AlgebraicClosure F) (u j)) ∧
      (∀ b (h : ∀ j, 𝓑.s b ∈ (q j).1),
        ∑ j, ψ j ⟨_, h j⟩ * PowerSeries.derivative (R := AlgebraicClosure F) (u j) = PowerSeries.C (v b)) ∧
      (∀ e ≤ Fintype.card 𝓑.v185394, φ e * ∏ j, -u j = ∏ j, ((e : PowerSeries (AlgebraicClosure F)) - u j)) ∧
      ∀ e ≤ Fintype.card 𝓑.v185394, ∀ D,
        MvPolynomial.aeval v (w953457 z (w470916 P e D)) = w167561 (fun m => PowerSeries.coeff m (φ e)) D

def w969075 : Prop := ∀ (E : Type) [Field E] [CharZero E] (ι : Type) [Fintype ι]
  (u : ι → PowerSeries E) (D₀ L : ℕ) (p r : ℕ → E[X]),
  Function.Injective (fun j => PowerSeries.constantCoeff (u j)) →
  (∀ j, ∀ e ≤ Fintype.card ι, PowerSeries.constantCoeff (u j) ≠ e) →
  (∀ e ≤ Fintype.card ι, (r e).coeff 0 = 1 ∧ (p e).natDegree ≤ D₀ ∧ (r e).natDegree ≤ D₀ ∧
    PowerSeries.X ^ L ∣ (r e : PowerSeries E) * ∏ j, ((e : PowerSeries E) - u j) - (p e : PowerSeries E) * ∏ j, -u j) →
    ∃ σ : ι → PowerSeries E, ∀ j, PowerSeries.X ^ L ∣ σ j - u j ∧
      PowerSeries.constantCoeff (σ j) = PowerSeries.constantCoeff (u j) ∧
      ∃ W : E[X][X], W ≠ 0 ∧ w027929 W ((Fintype.card ι + 1) * (D₀ + 1)) ∧
        W.eval₂ Polynomial.coeToPowerSeries.ringHom (σ j) = 0

def w724056 : Prop := w189488 → ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : v354052 F K) (O : v566686 F K) (E : Type) [Field E] [CharZero E] [Algebra F E] (ht : 𝓑.t ∈ O.1)
  (σ : PowerSeries E), (∀ f ∈ O.1, 𝓑.D f ∈ O.1) →
    PowerSeries.constantCoeff σ = algebraMap F E (v080867 O 𝓑.t) →
    ∃ ψ : O.1 →+* PowerSeries E, ψ ⟨_, ht⟩ = σ ∧
      (∀ f, PowerSeries.constantCoeff (ψ f) = algebraMap F E (v080867 O f)) ∧
      (∀ c (h : algebraMap F K c ∈ O.1), ψ ⟨_, h⟩ = PowerSeries.C (algebraMap F E c)) ∧
      (∀ (f : O.1) (h : 𝓑.D (f : K) ∈ O.1),
        PowerSeries.derivative (R := E) (ψ f) = ψ ⟨_, h⟩ * PowerSeries.derivative (R := E) σ) ∧
      (PowerSeries.derivative (R := E) σ ≠ 0 → Function.Injective ψ) ∧
      ∀ (ψ' : O.1 →+* PowerSeries E) (L : ℕ),
        (∀ f, PowerSeries.constantCoeff (ψ' f) = algebraMap F E (v080867 O f)) →
        (∀ (f : O.1) (h : 𝓑.D (f : K) ∈ O.1), PowerSeries.derivative (R := E) (ψ' f) =
          ψ' ⟨_, h⟩ * PowerSeries.derivative (R := E) (ψ' ⟨_, ht⟩)) →
        PowerSeries.X ^ L ∣ ψ' ⟨_, ht⟩ - σ → ∀ f, PowerSeries.X ^ L ∣ ψ' f - ψ f

def w558440 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P₀ : F[X][X]) (t y : K) (O : v566686 F K) (E : Type) [Field E] [CharZero E] [Algebra F E]
  (ψ : O.1 →+* PowerSeries E) (g m : ℕ) (H : ℝ) (f : K) (ht : t ∈ O.1) (hf : f ∈ O.1),
  y ∈ O.1 → w887255 P₀ t y → w027929 P₀ g → v208099 F t y g H f →
  (∀ c (h : algebraMap F K c ∈ O.1), ψ ⟨_, h⟩ = PowerSeries.C (algebraMap F E c)) → Function.Injective ψ →
  (∃ W : E[X][X], W ≠ 0 ∧ w027929 W m ∧ W.eval₂ Polynomial.coeToPowerSeries.ringHom (ψ ⟨_, ht⟩) = 0) →
    ∃ W : E[X][X], W ≠ 0 ∧ w027929 W (G (g + m)) ∧ W.eval₂ Polynomial.coeToPowerSeries.ringHom (ψ ⟨_, hf⟩) = 0

def w558373 : Prop := ∀ G : ℕ → ℕ, w767388 G → w359300 G → w558440 (G^[3])

def w010511 : Prop := v651840.w089210 → ∀ (F K : Type) [Field F] [CharZero F] [Field K]
  [Algebra F K] (𝓑 : v354052 F K) (E : Type) [Field E] [CharZero E] [IsAlgClosed E] [Algebra F E]
  (q : 𝓑.v185394 → ValuationSubring K) (ψ : ∀ j, q j →+* PowerSeries E) (v : 𝓑.v185394 → E)
  (ht : ∀ j, 𝓑.t ∈ q j) (hs : ∀ j b, 𝓑.s b ∈ q j) (hD : ∀ j, ∀ f ∈ q j, 𝓑.D f ∈ q j), 𝓑.v374654 →
  (∀ j c (h : algebraMap F K c ∈ q j), ψ j ⟨_, h⟩ = PowerSeries.C (algebraMap F E c)) →
  (∀ j (f : q j), PowerSeries.derivative (R := E) (ψ j f) =
    ψ j ⟨_, hD j f f.2⟩ * PowerSeries.derivative (R := E) (ψ j ⟨_, ht j⟩)) →
  (∀ j, PowerSeries.derivative (R := E) (ψ j ⟨_, ht j⟩) ≠ 0 → Function.Injective (ψ j)) →
  (∀ j, ∃ W : E[X][X], W ≠ 0 ∧ W.eval₂ Polynomial.coeToPowerSeries.ringHom (ψ j ⟨_, ht j⟩) = 0) →
  (∀ b, ∑ j, ψ j ⟨_, hs j b⟩ * PowerSeries.derivative (R := E) (ψ j ⟨_, ht j⟩) = PowerSeries.C (v b)) → v = 0

def w885514 : Prop := w191786 → w310054 → w969075 → w724056 →
  w558373 → w010511 → w224878

end w387988.w897473
