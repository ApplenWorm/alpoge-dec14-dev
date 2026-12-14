module
public import P.M61271

@[expose] public section

noncomputable section
namespace w439130.w364882
open MvPolynomial w439130.V.w618655 Fintype
open scoped Nat

section
variable {K ι : Type} [Field K] [CharZero K]

abbrev w978860 (w : ι → K) : Subalgebra ℚ K := Algebra.adjoin ℚ (Set.range w)

def w116803 (N : ℕ) (w : ι → K) : Subring K := Subring.closure (insert (N : K)⁻¹ (Set.range w))

abbrev v064536 (w : ι → K) : Ideal (MvPolynomial ι ℤ) := RingHom.ker (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] K)

def v288850 (w : ι → K) (u : MvPolynomial ι ℤ) {k : Type} [Field k] (ω : k) : Ideal (MvPolynomial ι k) :=
  (v064536 w).map (w110843 k) ⊔ Ideal.span {w110843 k u - C ω}

structure v827334 (g : ℕ) (w : ι → K) where
  dim : ℕ
  base : Fin dim → MvPolynomial ι ℤ
  prim : MvPolynomial ι ℤ
  lead : ℕ
  eqn : ι → Polynomial (MvPolynomial (Fin dim) ℤ)
  minimal : Polynomial (MvPolynomial (Fin dim) ℤ)
  den : MvPolynomial (Fin dim) ℤ
  num : ι → Polynomial (MvPolynomial (Fin dim) ℤ)
  size : dim ≤ g ∧ lead ≤ g ∧ (∀ k, v992012 g (base k)) ∧ v992012 g prim ∧
    (∀ l, w596923 g (eqn l) ∧ w596923 g (num l)) ∧ w596923 g minimal ∧ v992012 g den
  indep : AlgebraicIndependent ℚ fun k => aeval w (base k)
  w364104 : 0 < lead
  w159042 : ∀ l, (eqn l).Monic
  w275331 : ∀ l, (eqn l).eval₂ (aeval base).toRingHom (lead • (X l : MvPolynomial ι ℤ)) ∈ v064536 w
  w715110 : minimal.Monic
  w770042 : ∀ q : Polynomial (MvPolynomial (Fin dim) ℤ),
    q.eval₂ (aeval base).toRingHom prim ∈ v064536 w ↔ minimal ∣ q
  den_ne_zero : den ≠ 0
  den_mul : ∀ l, aeval base den * X l - (num l).eval₂ (aeval base).toRingHom prim ∈ v064536 w
end

def w730643 (g : ℕ) {σ : Type} (I : Ideal (MvPolynomial σ ℤ)) : Prop := ∃ f : Fin g → MvPolynomial σ ℤ,
  (∀ j, f j ∈ I ∧ v992012 g (f j)) ∧ ∀ F ∈ I, ∃ a : ℕ, g ! ^ a • F ∈ Ideal.span (Set.range f)

variable (G : ℕ → ℕ)

def w016441 : Prop := ∀ (E : w198150) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K), E.w889322 g w →
  Nonempty (v827334 (G g) w)

def v281166 : Prop := ∀ (E : w198150) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K), E.w889322 g w →
  w730643 (G g) (v064536 w)

def w806029 : Prop := ∀ (E : w198150) (g : ℕ) (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] (w : ι → E.K)
  (v : κ × μ → E.K), E.w889322 g w → E.w889322 g v → card κ ≤ g → ∃ (m : ℕ) (A : Matrix (Fin m) κ (MvPolynomial ι ℤ)),
    v721114 (G g) A ∧ ∀ a : κ → E.K, (∀ j, a j ∈ gen w) →
      ((∀ s, ∑ j, a j * v (j, s) = 0) ↔ ∀ i, ∑ j, aeval w (A i j) * a j = 0)

def v287062 : Prop := ∀ (E : w198150) (g : ℕ) (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] (w : ι → E.K)
  (v : κ × μ → E.K) (x : μ → E.K), E.w889322 g w → E.w889322 g v → E.w889322 g x → card κ ≤ g →
  (∃ a : κ → w978860 w, ∀ s, x s = ∑ j, a j * v (j, s)) → ∃ (N : ℕ) (a : κ → MvPolynomial ι ℤ), 0 < N ∧ N ≤ G g ∧
    (∀ j, v992012 (G g) (a j)) ∧ ∀ s, N * x s = ∑ j, aeval w (a j) * v (j, s)

def v983226 : Prop := ∀ (E : w198150) (g : ℕ) (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] (w : ι → E.K)
  (v : κ × μ → E.K), E.w889322 g w → E.w889322 g v → card κ ≤ g → ∃ b : Fin (G g) → κ → MvPolynomial ι ℤ,
    (∀ i j, v992012 (G g) (b i j)) ∧ (∀ i s, ∑ j, aeval w (b i j) * v (j, s) = 0) ∧
    ∀ N, N ≠ 0 → (G g)! ∣ N → ∀ a : κ → w116803 N w, (∀ s, ∑ j, a j * v (j, s) = 0) →
      ∃ z : Fin (G g) → w116803 N w, ∀ j, (a j : E.K) = ∑ i, z i * aeval w (b i j)

def w597466 : Prop := ∀ (E : w198150) (g : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (w : ι → E.K) (z : κ → E.K),
  E.w889322 g w → E.w889322 g z → Algebra.FormallySmooth (w978860 w) (Algebra.adjoin (w978860 w) (Set.range z)) →
    ∀ N, N ≠ 0 → (G g)! ∣ N → Algebra.Smooth (w116803 N w) (Algebra.adjoin (w116803 N w) (Set.range z))

def w715254 : Prop := ∀ (g : ℕ) (σ : Type) [Fintype σ] (Φ : Polynomial ℤ)
  (W : Polynomial (MvPolynomial (Option σ) ℤ)), card σ ≤ g → Φ.natDegree ≤ g → (∀ i, (Φ.coeff i).natAbs ≤ 2 ^ g) →
  W.Monic → w596923 g W → (∀ ω : ℂ, Polynomial.aeval ω Φ = 0 →
    Irreducible (W.map (aeval fun o : Option σ => o.elim (C ω) (X : σ → MvPolynomial σ ℂ)).toRingHom)) →
  ∀ (k : Type) [Field k] (ω : k), ((G g)! : k) ≠ 0 → Polynomial.aeval ω Φ = 0 →
    Irreducible (W.map (aeval fun o : Option σ => o.elim (C ω) (X : σ → MvPolynomial σ k)).toRingHom)

def w352590 : Prop := ∀ (E : w198150) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K) (u : MvPolynomial ι ℤ)
  (Φ : Polynomial ℤ), E.w889322 g w → v992012 g u → Φ.Monic → Φ.natDegree ≤ g → (∀ i, (Φ.coeff i).natAbs ≤ 2 ^ g) →
  Polynomial.aeval u Φ ∈ v064536 w → (∀ ω : ℂ, Polynomial.aeval ω Φ = 0 → (v288850 w u ω).IsPrime) →
  ∀ (k : Type) [Field k] (ω : k), ((G g)! : k) ≠ 0 → Polynomial.aeval ω Φ = 0 → (v288850 w u ω).IsPrime ∧
    ∀ h, v992012 g h → h ∉ v064536 w → w110843 k h ∉ v288850 w u ω ∧ ∀ h', v992012 g h' →
      (∀ x ∈ w978860 w, aeval w h' * x / aeval w h ∈ w978860 w → x / aeval w h ∈ w978860 w) →
        ∀ x, w110843 k h' * x ∈ v288850 w u ω ⊔ Ideal.span {w110843 k h} → x ∈ v288850 w u ω ⊔ Ideal.span {w110843 k h}

def v251379 : Prop := ∀ (E : w198150) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K), E.w889322 g w →
  ∃ z : Fin (G g) → E.K, E.w889322 (G g) z ∧ (∀ i, z i ∈ gen w ∧ IsIntegral (w978860 w) (z i)) ∧
    ∀ x ∈ gen w, IsIntegral (w978860 w) x → x ∈ Submodule.span (w978860 w) (Set.range z)

section w930170
variable {τ L : Type} [Field L] [Algebra (MvPolynomial τ ℚ) L]

def w534333 (M : Submodule (MvPolynomial τ ℚ) L) : Prop :=
  ∀ x : L, (∀ π : MvPolynomial τ ℚ, Prime π → ∃ a, ¬π ∣ a ∧ a • x ∈ M) → x ∈ M

def w008211 (O : Subalgebra (MvPolynomial τ ℚ) L) (D : MvPolynomial τ ℚ) : Set L :=
  {x | x ∈ O ∧ ∃ n : ℕ, ∃ y ∈ O, x ^ n = D • y}

def w036980 (J : Set L) : Set L := {y | ∀ x ∈ J, y * x ∈ J}
end w930170

def w730757 (P : ∀ (τ L : Type) [Fintype τ] [Field L] [Algebra (MvPolynomial τ ℚ) L]
    [Algebra (FractionRing (MvPolynomial τ ℚ)) L], Subalgebra (MvPolynomial τ ℚ) L → MvPolynomial τ ℚ → Prop) : Prop :=
  ∀ (τ L : Type) [Fintype τ] [Field L] [Algebra (MvPolynomial τ ℚ) L] [Algebra (FractionRing (MvPolynomial τ ℚ)) L]
    [IsScalarTower (MvPolynomial τ ℚ) (FractionRing (MvPolynomial τ ℚ)) L]
    [FiniteDimensional (FractionRing (MvPolynomial τ ℚ)) L] (O : Subalgebra (MvPolynomial τ ℚ) L)
    (D : MvPolynomial τ ℚ), O.toSubmodule.FG → D ≠ 0 → (∀ x : L, IsIntegral (MvPolynomial τ ℚ) x → D • x ∈ O) → P τ L O D

def w804803 : Prop := w730757 fun τ L _ _ _ _ O D => ∀ x ∈ O, x ∈ w008211 O D ↔ ∀ z ∈ O, ∀ i,
  ∃ c : MvPolynomial τ ℚ, Algebra.trace (FractionRing (MvPolynomial τ ℚ)) L (x * z) * algebraMap _ _ (pderiv i D) =
    algebraMap _ _ (D * c)

def w582619 : Prop := w730757 fun τ L _ _ _ _ O D => ∃ O' : Subalgebra (MvPolynomial τ ℚ) L,
  (O' : Set L) = w036980 (w008211 O D) ∧ O ≤ O' ∧ O'.toSubmodule.FG ∧
    (w534333 O.toSubmodule → w534333 O'.toSubmodule) ∧
    (O' ≤ O → ∀ x : L, IsIntegral (MvPolynomial τ ℚ) x → x ∈ O)

def w465284 : Prop := ∀ (τ L : Type) [Fintype τ] [Field L] [Algebra (MvPolynomial τ ℚ) L] (δ : ℕ) (e : Fin δ → L)
  (D : MvPolynomial τ ℚ) (M : ℕ → Submodule (MvPolynomial τ ℚ) L), Function.Injective (algebraMap (MvPolynomial τ ℚ) L) →
  LinearIndependent (MvPolynomial τ ℚ) e → D ≠ 0 → Monotone M → (∀ i, e i ∈ M 0) → (∀ j, w534333 (M j)) →
  (∀ j, ∀ x ∈ M j, D • x ∈ Submodule.span (MvPolynomial τ ℚ) (Set.range e)) → ∃ j ≤ δ * D.totalDegree, M (j + 1) ≤ M j

def w077614 : Prop := ∀ (E : w198150) (g : ℕ) (z : Fin g → E.K) (D : MvPolynomial E.τ ℤ) (O : Subring E.K),
  E.w889322 g z → v992012 g D → D ≠ 0 → (O : Set E.K) = Submodule.span (w978860 E.y) (Set.range z) →
  (∀ x ∈ gen (Sum.elim E.y z), IsIntegral (w978860 E.y) x → aeval E.y D * x ∈ O) →
  ∃ z' : Fin (G g) → E.K, E.w889322 (G g) z' ∧ (Submodule.span (w978860 E.y) (Set.range z') : Set E.K) =
    w036980 {x | x ∈ O ∧ ∃ n : ℕ, ∃ y ∈ O, x ^ n = aeval E.y D * y}

def w062003 : Prop := v281166 G ∧ v287062 G ∧ v983226 G ∧ w597466 G ∧ w352590 G ∧ v251379 G

def w991617 : Prop := v074912.v602443 G ∧ v074912.w068381 G

def w718599 : Prop := ∀ (E : w198150) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K)
  (z : ι → E.K), E.w889322 g c → E.w889322 g z → ∃ (r : ℕ) (ℓ : Fin r → ι → ℤ), (∀ k i, (ℓ k i).natAbs ≤ G g) ∧
    E.w889322 (G g) (fun k => ∑ i, ℓ k i * z i) ∧ AlgebraicIndependent (gen c) (fun k => ∑ i, ℓ k i * z i) ∧
    ∀ i, IsIntegral (Algebra.adjoin (gen c) (Set.range fun k => ∑ i, ℓ k i * z i)) (z i)

def w624621 : Prop := ∀ (E : w198150) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K)
  (w : ι → E.K), E.w889322 g c → E.w889322 g w → (∀ l, IsAlgebraic (gen c) (w l)) → ∃ n : ι → ℤ,
    (∀ l, (n l).natAbs ≤ G g) ∧ ∀ l, w l ∈ IntermediateField.adjoin (gen c) {∑ i, (n i : E.K) * w i}

def w013609 : Prop := ∀ (E : w198150) (g : ℕ) (q : MvPolynomial E.τ ℤ), card E.τ ≤ g →
  w854558 g E.y (aeval E.y q) → v992012 (G g) q

def w986488 : Prop := ∀ G G', v383889 1 G G' → v074912.w353828 G → v074912.w016549 G → w718599 G'
def w867586 : Prop := ∀ G G', Lift G G' → v074912.v801307 G → v074912.w016549 G → w624621 G'
def w203636 : Prop := ∀ G G', Lift G G' → w013609 G'
def w029952 : Prop := ∀ G G', Lift G G' → w991617 G → w718599 G → w624621 G → w013609 G →
  w016441 G'
def w340446 : Prop := ∀ G G', Lift G G' → v849713 G → w016441 G → v281166 G'
def w891841 : Prop := ∀ G G', Lift G G' → w991617 G → w806029 G'
def w988212 : Prop := ∀ G G', Lift G G' → v849713 G → v281166 G → w806029 G → v287062 G'
def w297157 : Prop := ∀ G G', Lift G G' → v849713 G → v281166 G → w806029 G → v983226 G'
def w011293 : Prop := ∀ G G', Lift G G' → v849713 G → v281166 G → w597466 G'
def w325337 : Prop := ∀ G G', Lift G G' → w319901 G → w715254 G'
def w805319 : Prop := ∀ G G', Lift G G' → w991617 G → v849713 G → w016441 G → v281166 G → v287062 G →
  w715254 G → w352590 G'
def w094432 : Prop := w804803 → ∀ G G', Lift G G' → w991617 G → v983226 G → w077614 G'
def w440289 : Prop := w582619 → w465284 → ∀ G G', v383889 1 G G' → w991617 G → w016441 G → w077614 G →
  v251379 G'

def w832872 : ℕ → ℕ := w126701^[6] fun b => (b + 2) ^ (b + 2)

def v483322 : Prop := w401576 ∧ w767388 w832872 ∧ Computable w832872 ∧ (∀ g, w832872 g ≤ ack 11 (g + 5)) ∧
  w855058 w832872 fun G => w991617 G ∧ v849713 G ∧ w062003 G

end w439130.w364882
