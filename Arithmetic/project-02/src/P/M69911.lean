module
public import P.M26613
public import P.M11172
public import P.M59692

@[expose] public section

noncomputable section
namespace w387988.w430892
open NumberField Height Module MvPolynomial w439130.V.w618655

def w943134 (g : ℕ) {E : Type} [Field E] (V : Finset E) : Prop :=
  V.card ≤ g ∧ ∀ t ∈ V, w536890 g fun _ : Unit => t

def w849874 (g : ℕ) (Φ : Polynomial ℤ) : Prop := Φ.natDegree ≤ g ∧ ∀ i, (Φ.coeff i).natAbs ≤ g

def w206673 (e : ℕ) {ι E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] (W : ι → Ω) (T : Finset ι) (w : ι → E) : Prop :=
  w309589 E W w ∧ ¬ w536890 e fun t : T => w t

namespace w192698
variable (S : w192698)

def v214945 (g : ℕ) (θ : S.k) : Prop :=
  S.w534570 g θ ∧ (∀ b, S.ω.Λ b = ∅) ∧
    ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra S.k K₀) (_ : Algebra S.E K₀) (_ : IsScalarTower S.k S.E K₀)
      (Z : S.G.v294081 K₀) (w737203 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀) (T₀ : Finset (Fin (S.r + 1))),
      S.w470033 g Z w737203 ζ T₀ ∧ S.w213036 Z = Set.univ

structure w101886 (g : ℕ) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    (P : S.G.v294081 Ω) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → Ω) (T : Finset (Fin (S.r + 1))) where
  H : AddSubgroup (S.G.v294081 S.E)
  Q : S.G.v294081 Ω
  η : Fin (S.r + 1) → Ω
  p : ℕ
  lam : Fin p → Fin S.ω.g → S.E
  n : ℕ
  V : Finset S.E
  sized : S.w470033 g P o ξ T
  basis : IsTranscendenceBasis S.E fun t : T => ξ t
  w994966 : S.ω.w402805 o η ∧ Q.v753664 η ∧ ∀ l, w854558 g (fun t : T => ξ t) (η l)
  w535131 : S.w213036 (P - Q) = H
  w736259 : ∃ o' b T', S.w470033 g (P - Q) o' b T'
  le : H ≤ S.w885065 P
  w133838 : v140306 H
  index : 0 < n ∧ n ≤ g ∧ ∀ s ∈ S.w885065 P, n • s ∈ H
  constants : w943134 g V ∧ p ≤ g ∧ ∀ i a, lam i a ∈ V
  frame : ∀ v : Fin S.ω.g → S.E,
    (∀ i, ∑ a, lam i a * v a = 0) ↔ ∃ D, S.w911943 D P = fun a => algebraMap S.E Ω (v a)
  w061424 : ∀ D : Derivation S.E Ω Ω, (∀ i, ∑ a, lam i a • S.w911943 D P a = 0) → ∀ l, D (η l) = 0
  w295041 : ∀ τ : S.E ≃ₐ[S.k] S.E, (∀ t ∈ V, τ t = t) →
    ∀ x, (x ∈ S.w213036 P ↔ S.v089970 τ x ∈ S.w213036 P) ∧ (x ∈ H ↔ S.v089970 τ x ∈ H)

end w192698
end w387988.w430892
