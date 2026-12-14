module
public import P.M51105

@[expose] public section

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
  w854558 (G g) E.y (a + b) ∧ w854558 (G g) E.y (a * b) ∧ w854558 (G g) E.y (-a) ∧ w854558 (G g) E.y a⁻¹ ∧
    (∀ i, w854558 (G g) E.y (E.y i)) ∧ ∀ m : ℤ, m.natAbs ≤ 2 ^ g → w854558 (G g) E.y (m : E.K)

def v801307 : Prop := ∀ (E : w198150) (g : ℕ) (ι : Type),
  (∀ (w : ι → E.K) (x : E.K), (∀ l, w854558 g E.y (w l)) → w913216 g w x → w854558 (G g) E.y x) ∧
  ∀ [Fintype ι] [DecidableEq ι] (M : Matrix ι ι E.K), Fintype.card ι ≤ g → (∀ i j, w854558 g E.y (M i j)) →
    w854558 (G g) E.y M.det

def v028199 : Prop := ∀ (E : w198150) (g : ℕ) (ι : Type) [Fintype ι] (z : ι → E.K), E.w889322 g z →
  Fintype.card E.τ < Fintype.card ι → w536890 (G g) z

def v834387 : Prop := ∀ (E : w198150) (g : ℕ) (ι : Type) [Fintype ι] (z : ι → E.K), E.w889322 g z →
  ¬ AlgebraicIndependent ℚ z → w536890 (G g) z

def w016549 : Prop := ∀ (E : w198150) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (z : ι → E.K),
  E.w889322 g c → E.w889322 g z → ¬ AlgebraicIndependent (gen c) z → ∃ P : MvPolynomial (γ ⊕ ι) ℤ, v992012 (G g) P ∧
    aeval (Sum.elim c z) P = 0 ∧ ∃ i, aeval (Sum.elim c z) (pderiv (.inr i) P) ≠ 0

def w709135 : Prop := ∀ (g : ℕ) (τ : Type) [Fintype τ] (W : Polynomial (MvPolynomial τ ℤ)) (q : MvPolynomial τ ℤ),
  Fintype.card τ ≤ g → W.Monic → w596923 g W → W.eval q = 0 → v992012 (G g) q

def w556011 : Prop := ∀ (E : w198150) (g : ℕ) (x : E.K), Fintype.card E.τ ≤ g → x ∈ gen E.y → w854558 g E.y x →
  w913216 (G g) E.y x

def w199437 : Prop := ∀ (E : w198150) (g : ℕ) (L : IntermediateField ℚ E.K) (μ ι : Type) [Fintype ι] (A : μ → ι → E.K)
  (b : μ → E.K), Fintype.card ι ≤ g → (∀ m, (b m ∈ L ∧ w854558 g E.y (b m)) ∧ ∀ j, A m j ∈ L ∧ w854558 g E.y (A m j)) →
  (∃ c : ι → E.K, ∀ m, ∑ j, A m j * c j = b m) →
    ∃ c : ι → E.K, (∀ j, c j ∈ L ∧ w854558 (G g) E.y (c j)) ∧ ∀ m, ∑ j, A m j * c j = b m

def w112208 : Prop := ∀ (E : w198150) (g : ℕ) (L : IntermediateField ℚ E.K) (ι : Type) [Fintype ι] (z : ι → E.K)
  (x : E.K), (∀ i, E.y i ∈ L) → E.w889322 g z → w854558 g E.y x → x ∈ Submodule.span L (Set.range z) →
    ∃ c : ι → E.K, (∀ j, c j ∈ L ∧ w854558 (G g) E.y (c j)) ∧ x = ∑ j, c j * z j

def Quot : Prop := ∀ (E : w198150) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K) (x : E.K), E.w889322 g w →
  w854558 g E.y x → x ∈ gen w → w913216 (G g) w x

def Span : Prop := ∀ (E : w198150) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (z : ι → E.K) (x : E.K),
  E.w889322 g c → E.w889322 g z → w854558 g E.y x → x ∈ Submodule.span (gen c) (Set.range z) →
    ∃ a : ι → E.K, (∀ j, a j ∈ gen c ∧ w854558 (G g) E.y (a j)) ∧ x = ∑ j, a j * z j

def v114827 : Prop := ∀ (E : w198150) (g : ℕ) (x : E.K), w854558 g E.y x → ∃ P : MvPolynomial (Option E.τ) ℤ,
  v992012 (G g) P ∧ aeval (fun o : Option E.τ => o.elim x E.y) P = 0 ∧
    aeval (fun o : Option E.τ => o.elim x E.y) (pderiv none P) ≠ 0

def v687292 : Prop := ∀ (E : w198150) (g : ℕ) (D : Derivation ℚ E.K E.K) (x : E.K), E.w889322 g (fun i => D (E.y i)) →
  w854558 g E.y x → w854558 (G g) E.y (D x)

def v047363 : Prop := ∀ (E : w198150) (g : ℕ) (ι : Type) (w : ι → E.K) (T : E.τ → ι) (h : MvPolynomial ι ℤ), w ∘ T = E.y →
  (∀ l, w854558 g E.y (w l)) → v992012 g h → aeval w h ≠ 0 → ∃ H : MvPolynomial E.τ ℤ, H ≠ 0 ∧ v992012 (G g) H ∧
    ∀ (F : Type) [Field F] (w' : ι → F), w440010 w w' → aeval w' h = 0 → aeval (w' ∘ T) H = 0

def w541891 : Prop := ∀ (g : ℕ) (ι : Type) [Fintype ι] (f : Option ι → MvPolynomial ι ℤ), Fintype.card ι ≤ g →
  (∀ o, v992012 g (f o)) → w536890 (G g) f

def w560482 : Prop := ∀ (ι F : Type) [Fintype ι] [DecidableEq ι] [Field F] [CharZero F] (T : Finset ι)
  (ρ : ι → MvPolynomial ι ℤ) (x : ι → F) (h : MvPolynomial ι ℤ) (g : ℕ), w991101 T ρ x →
  w536890 g (fun o : Option ι => o.elim h fun i => if i ∈ T then X i else ρ i) →
    w854558 g (fun t : T => x t) (aeval x h)

def v961944 : Prop := ∀ (g : ℕ) (ι F : Type) [Fintype ι] [Field F] [CharZero F] (T : Finset ι)
  (ρ : ι → MvPolynomial ι ℤ) (x : ι → F), Fintype.card ι ≤ g → (∀ i ∉ T, v992012 g (ρ i)) → w991101 T ρ x →
    ∀ l, w854558 (G g) (fun t : T => x t) (x l)

def w068381 : Prop := ∀ (E : w198150) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (z : ι → E.K),
  E.w889322 g c → E.w889322 g z → ∃ (r : ℕ) (ℓ : Fin r → ι → ℤ), E.w889322 (G g) (fun k => ∑ i, ℓ k i * z i) ∧
    AlgebraicIndependent (gen c) (fun k => ∑ i, ℓ k i * z i) ∧
    ∀ i, IsIntegral (Algebra.adjoin (gen c) (Set.range fun k => ∑ i, ℓ k i * z i)) (z i)

def w234781 : Prop := ∀ (κ K ι : Type) [Field κ] [Field K] [Algebra κ K] [Finite ι] (z : ι → K) (x : K) (g : ℕ)
  (P : MvPolynomial (Option ι) κ), AlgebraicIndependent κ z → IsIntegral (Algebra.adjoin κ (Set.range z)) x → P ≠ 0 →
  P.totalDegree ≤ g → aeval (fun o : Option ι => o.elim x z) P = 0 →
    ∃ W : Polynomial (MvPolynomial ι κ), W.Monic ∧ W.natDegree ≤ g ∧ (∀ k, (W.coeff k).totalDegree ≤ g) ∧
      W.eval₂ (aeval z).toRingHom x = 0

def Integral : Prop := ∀ (E : w198150) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (z : ι → E.K)
  (x : E.K), E.w889322 g c → E.w889322 g z → w854558 g E.y x → IsIntegral (Algebra.adjoin (gen c) (Set.range z)) x →
    ∃ W : Polynomial (MvPolynomial ι (gen c)), W.Monic ∧ W.natDegree ≤ G g ∧
      (∀ k, (W.coeff k).totalDegree ≤ G g ∧ ∀ a, w854558 (G g) E.y ((W.coeff k).coeff a : E.K)) ∧
      W.eval₂ (aeval z).toRingHom x = 0

def v661921 : Prop := ∀ (E : w198150) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (w : ι → E.K),
  E.w889322 g c → E.w889322 g w → (∀ l, IsAlgebraic (gen c) (w l)) → ∃ ϑ ∈ gen w, w854558 (G g) E.y ϑ ∧
    IsAlgebraic (gen c) ϑ ∧ (minpoly (gen c) ϑ).natDegree ≤ G g ∧ ∀ l, w l ∈ IntermediateField.adjoin (gen c) {ϑ}

def v602443 : Prop := w353828 G ∧ v801307 G ∧ v834387 G ∧ w016549 G ∧ Quot G ∧ Span G ∧ v114827 G ∧ v687292 G ∧
  v047363 G ∧ v961944 G ∧ Integral G ∧ v661921 G

def w567249 : Prop := ∀ G G', Lift G G' → w353828 G'
def w935471 : Prop := ∀ G G', v383889 1 G G' → w353828 G → v801307 G'
def w625959 : Prop := ∀ G G', Lift G G' → v028199 G'
def w856814 : Prop := ∀ G G', Lift G G' → w353828 G → v028199 G → v834387 G'
def w132104 : Prop := ∀ G G', Lift G G' → v834387 G → w016549 G'
def w609052 : Prop := ∀ G G', Lift G G' → w709135 G'
def w512911 : Prop := ∀ G G', Lift G G' → w709135 G → w556011 G'
def w769760 : Prop := ∀ G G', Lift G G' → w353828 G → v801307 G → w199437 G'
def w527163 : Prop := ∀ G G', Lift G G' → w353828 G → w199437 G → w112208 G'
def w621287 : Prop := ∀ G G', Lift G G' → v801307 G → v834387 G → w556011 G → w112208 G → Quot G'
def w556550 : Prop := ∀ G G', Lift G G' → w353828 G → v801307 G → v834387 G → w199437 G → w112208 G → Quot G → Span G'
def w378464 : Prop := ∀ G G', Lift G G' → v114827 G'
def w546834 : Prop := ∀ G G', Lift G G' → w353828 G → v801307 G → v114827 G → v687292 G'
def w081894 : Prop := ∀ G G', Lift G G' → v801307 G → v047363 G'
def w131980 : Prop := ∀ G G', Lift G G' → v028199 G → w541891 G'
def w418181 : Prop := ∀ G G', Lift G G' → w560482 → w541891 G → v961944 G'
def w862428 : Prop := ∀ G G', v383889 1 G G' → w353828 G → w016549 G → w068381 G'
def w985652 : Prop := ∀ G G', Lift G G' → w234781 → v801307 G → w016549 G → Span G →
  w068381 G → Integral G'
def w723332 : Prop := ∀ G G', Lift G G' → v801307 G → w016549 G → v661921 G'

def w880038 : Prop := w567249 → w935471 → w625959 → w856814 → w132104 → w609052 → w512911 →
  w769760 → w527163 → w621287 → w556550 → w378464 → w546834 → w081894 → w131980 → w560482 → w418181 →
  w862428 → w234781 → w985652 → w723332 → ∀ G G', v383889 3 G G' → v602443 G'

end v074912
end w439130.V.w618655
