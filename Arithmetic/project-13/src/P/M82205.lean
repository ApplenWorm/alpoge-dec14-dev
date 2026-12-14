import P.M83604

section

noncomputable section
namespace w439130.V.w618655
open MvPolynomial

structure w198150 : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  τ : Type
  [fintype : Fintype τ]
  y : τ → K
  indep : AlgebraicIndependent ℚ y

attribute [instance] w198150.field w198150.charZero w198150.fintype

def w198150.w889322 (E : w198150) (g : ℕ) {ι : Type} [Fintype ι] (w : ι → E.K) : Prop :=
  Fintype.card E.τ ≤ g ∧ Fintype.card ι ≤ g ∧ ∀ l, w854558 g E.y (w l)

abbrev gen {ι K : Type} [Field K] [CharZero K] (w : ι → K) : IntermediateField ℚ K :=
  IntermediateField.adjoin ℚ (Set.range w)

namespace v074912
variable (G : ℕ → ℕ)

def w353828 : Prop := ∀ (E : w198150) (g : ℕ) (a b : E.K), w854558 g E.y a → w854558 g E.y b →
  w854558 (G g) E.y (a + b) ∧ w854558 (G g) E.y (a * b) ∧ w854558 (G g) E.y (-a) ∧
      w854558 (G g) E.y a⁻¹ ∧
    (∀ i, w854558 (G g) E.y (E.y i)) ∧ ∀ m : ℤ, m.natAbs ≤ 2 ^ g → w854558 (G g) E.y (m : E.K)

def v801307 : Prop := ∀ (E : w198150) (g : ℕ) (ι : Type),
  (∀ (w : ι → E.K) (x : E.K), (∀ l, w854558 g E.y (w l)) → w913216 g w x →
      w854558 (G g) E.y x) ∧
  ∀ [Fintype ι] [DecidableEq ι] (M : Matrix ι ι E.K), Fintype.card ι ≤ g →
      (∀ i j, w854558 g E.y (M i j)) →
    w854558 (G g) E.y M.det

def v834387 : Prop := ∀ (E : w198150) (g : ℕ) (ι : Type) [Fintype ι] (z : ι → E.K), E.w889322 g z →
  ¬ AlgebraicIndependent ℚ z → w536890 (G g) z

def w016549 : Prop := ∀ (E : w198150) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K)
    (z : ι → E.K),
  E.w889322 g c → E.w889322 g z → ¬ AlgebraicIndependent (gen c) z → ∃ P : MvPolynomial (γ ⊕ ι) ℤ,
      v992012 (G g) P ∧
    aeval (Sum.elim c z) P = 0 ∧ ∃ i, aeval (Sum.elim c z) (pderiv (.inr i) P) ≠ 0

def w199437 : Prop := ∀ (E : w198150) (g : ℕ) (L : IntermediateField ℚ E.K) (μ ι : Type) [Fintype ι]
    (A : μ → ι → E.K)
  (b : μ → E.K), Fintype.card ι ≤ g → (∀ m, (b m ∈ L ∧ w854558 g E.y (b m)) ∧ ∀ j, A m j ∈ L ∧
      w854558 g E.y (A m j)) →
  (∃ c : ι → E.K, ∀ m, ∑ j, A m j * c j = b m) →
    ∃ c : ι → E.K, (∀ j, c j ∈ L ∧ w854558 (G g) E.y (c j)) ∧ ∀ m, ∑ j, A m j * c j = b m

def Quot : Prop := ∀ (E : w198150) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K) (x : E.K), E.w889322 g w →
  w854558 g E.y x → x ∈ gen w → w913216 (G g) w x

def Span : Prop := ∀ (E : w198150) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K)
    (z : ι → E.K) (x : E.K),
  E.w889322 g c → E.w889322 g z → w854558 g E.y x → x ∈ Submodule.span (gen c) (Set.range z) →
    ∃ a : ι → E.K, (∀ j, a j ∈ gen c ∧ w854558 (G g) E.y (a j)) ∧ x = ∑ j, a j * z j

def v114827 : Prop := ∀ (E : w198150) (g : ℕ) (x : E.K), w854558 g E.y x → ∃ P :
    MvPolynomial (Option E.τ) ℤ,
  v992012 (G g) P ∧ aeval (fun o : Option E.τ => o.elim x E.y) P = 0 ∧
    aeval (fun o : Option E.τ => o.elim x E.y) (pderiv none P) ≠ 0

def v687292 : Prop := ∀ (E : w198150) (g : ℕ) (D : Derivation ℚ E.K E.K) (x : E.K),
    E.w889322 g (fun i => D (E.y i)) →
  w854558 g E.y x → w854558 (G g) E.y (D x)

def v047363 : Prop := ∀ (E : w198150) (g : ℕ) (ι : Type) (w : ι → E.K) (T : E.τ → ι)
    (h : MvPolynomial ι ℤ), w ∘ T = E.y →
  (∀ l, w854558 g E.y (w l)) → v992012 g h → aeval w h ≠ 0 → ∃ H : MvPolynomial E.τ ℤ, H ≠ 0 ∧
      v992012 (G g) H ∧
    ∀ (F : Type) [Field F] (w' : ι → F), w440010 w w' → aeval w' h = 0 → aeval (w' ∘ T) H = 0

def v961944 : Prop := ∀ (g : ℕ) (ι F : Type) [Fintype ι] [Field F] [CharZero F] (T : Finset ι)
  (ρ : ι → MvPolynomial ι ℤ) (x : ι → F), Fintype.card ι ≤ g → (∀ i ∉ T, v992012 g (ρ i)) →
      w991101 T ρ x →
    ∀ l, w854558 (G g) (fun t : T => x t) (x l)

def Integral : Prop := ∀ (E : w198150) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K)
    (z : ι → E.K)
  (x : E.K), E.w889322 g c → E.w889322 g z → w854558 g E.y x →
      IsIntegral (Algebra.adjoin (gen c) (Set.range z)) x →
    ∃ W : Polynomial (MvPolynomial ι (gen c)), W.Monic ∧ W.natDegree ≤ G g ∧
      (∀ k, (W.coeff k).totalDegree ≤ G g ∧ ∀ a, w854558 (G g) E.y ((W.coeff k).coeff a : E.K)) ∧
      W.eval₂ (aeval z).toRingHom x = 0

def v661921 : Prop := ∀ (E : w198150) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K)
    (w : ι → E.K),
  E.w889322 g c → E.w889322 g w → (∀ l, IsAlgebraic (gen c) (w l)) → ∃ ϑ ∈ gen w, w854558 (G g) E.y ϑ ∧
    IsAlgebraic (gen c) ϑ ∧ (minpoly (gen c) ϑ).natDegree ≤ G g ∧ ∀ l,
        w l ∈ IntermediateField.adjoin (gen c) {ϑ}

def v602443 : Prop := w353828 G ∧ v801307 G ∧ v834387 G ∧ w016549 G ∧ Quot G ∧ Span G ∧
    v114827 G ∧ v687292 G ∧
  v047363 G ∧ v961944 G ∧ Integral G ∧ v661921 G

end v074912
end w439130.V.w618655
