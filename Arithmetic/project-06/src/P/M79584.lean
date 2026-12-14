import P.M98518
import P.M43338
import P.M63849

noncomputable section
namespace w439130.w660845
open NumberField Polynomial w357961 w357961.w560388.w846893 IsDedekindDomain
open w357961.w080701 (w702044)
open D (w184290 w933866 w040448)

section
variable {R : Type} [CommRing R]
structure v088177 (a N : ℕ) (G : R[X][X]) : Prop where
  monic : G.Monic
  deg : G.natDegree = N
  wt : ∀ i, (G.coeff i).natDegree ≤ a * (N - i)
def w225675 (G H : R[X][X]) : R[X] := Algebra.norm R[X] (AdjoinRoot.mk G H)
def w857822 (a N : ℕ) (G : R[X][X]) : MvPolynomial (Fin 3) R :=
  G.sum fun i c => c.sum fun j k => MvPolynomial.C k * MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ i *
    MvPolynomial.X 2 ^ (2 * N * (a * N - a * i - j))
def w687699 (a N : ℕ) (G : R[X][X]) (m0 : R) : Fin 2 → MvPolynomial (Fin 5) R :=
  ![MvPolynomial.rename ![(0 : Fin 5), 1, 2] (w857822 a N G),
    MvPolynomial.C m0 - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 * MvPolynomial.X 2]
end

structure v999155 {K : Type} [Field K] (a N l : ℕ) (G : K[X][X]) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  shape : v088177 a N G
  ne : w225675 G (derivative G) ≠ 0
  R : ∀ h : K[X], h ∣ w225675 G (derivative G) → h ∣ w225675 G ((l : K[X][X]) * derivative G - D.v409239 G) →
    h.natDegree + N < (w225675 G (derivative G)).natDegree

def w355979 (a N : ℕ) : ℕ := 16 * a * N ^ 2
def v989661 (a N : ℕ) : ℕ := w355979 a N * (a * N * (N - 1) + a + 2) + 2 * a * (N - 1)
def w169090 (a N : ℕ) : ℕ := w355979 a N * (a * N * (N - 1)) + v989661 a N
def w117922 (a N : ℕ) : ℕ := 300 * a ^ 2 * N ^ 5
def wt (a N : ℕ) : Fin 5 → ℝ := ![1, a, 1 / (2 * N), 1, 1]

def v538889 (a N p : ℕ) [Fact p.Prime] (G : (WittVector p (w702044 p))[X][X]) (m0 : WittVector p (w702044 p))
    (ζ : Fin 5 → WittVector p (w702044 p)) : Prop :=
  ∃ P : v129527 (w702044 p) w184290, P ∈ w271546 p w184290 (w702044 p) 1 (w117922 a N) ∧ P ∈ w271546 p w184290 (w702044 p) (wt a N) (w169090 a N) ∧
    P ∈ (Submodule.span (w702044 p) {w199037 p w184290 (w702044 p) (MvPolynomial.X 0) ^ (w169090 a N + 1)} ⊔
        w783971 p (w702044 p) 2 (w117922 a N)
          (fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (w317477 p w184290 (w702044 p)) (w687699 a N G m0 q))) *
      w271546 p w184290 (w702044 p) 1 (w117922 a N) ∧
    ev (w702044 p) w184290 ζ P ≠ 0

structure w767388 (a N l p : ℕ) [Fact p.Prime] (G : (WittVector p (w702044 p))[X][X]) (m0 : WittVector p (w702044 p))
    (ζ : Fin 5 → WittVector p (w702044 p)) : Prop where
  shape : v088177 a N G
  data : v999155 a N l (G.map (mapRingHom w933866))
  w403806 : Irreducible (G.map (mapRingHom (w933866 (p := p) (K := w702044 p))))
  w739387 : (w225675 (G.map (mapRingHom w933866)) (derivative (G.map (mapRingHom w933866)))).eval
    (w933866 (ζ 0) / w933866 (ζ 2) ^ (2 * N)) ≠ 0
  x0 : w933866 (ζ 0) ≠ 0
  w579066 : w933866 (ζ 2) ≠ 0
  m0' : w933866 m0 ≠ 0
  rel : ∀ q, MvPolynomial.eval ζ (w687699 a N G m0 q) = 0

def w703221 : Prop := ∀ (a N l p : ℕ) [Fact p.Prime], w117922 a N < p →
  ∀ (G : (WittVector p (w702044 p))[X][X]) (m0 : WittVector p (w702044 p)) (ζ : Fin 5 → WittVector p (w702044 p)),
    w767388 a N l p G m0 ζ → v538889 a N p G m0 ζ

def v605318 {F : Type} [Field F] [NumberField F] (G : F[X][X]) : ℝ := ∑ i ∈ G.support, D.v074802 (G.coeff i)

def v406768 : Prop := ∀ (a N l d : ℕ) (F : Type) [Field F] [NumberField F] (G : F[X][X])
  (S : Finset (HeightOneSpectrum (𝓞 F))) (s t : F), Module.finrank ℚ F = d → v999155 a N l G →
    Irreducible (G.map (mapRingHom (algebraMap F (AlgebraicClosure F)))) → D.w672347 G t s = 0 →
    (∀ v ∉ S, v.valuation F t ≤ 1) →
    w351061.ht t ≤ (30 * a * N ^ 2 * d : ℝ) ^ (17 * 10 ^ 7 * d) *
        (1 + v605318 G + Real.log (l + 1) + Real.log |(discr F : ℝ)| + ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal)) +
      (30 * a * N ^ 2 * d : ℝ) ^ (31 * 10 ^ 14 * d)
def w720595 : Prop := w703221 → v406768

end w439130.w660845
