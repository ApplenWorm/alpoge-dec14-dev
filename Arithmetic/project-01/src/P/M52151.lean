import P.M53424
import P.M35277
import P.M55780
import P.M05481

namespace w595962.v274497

open w242173.K w123946 Matrix w807688 NumberField Height Module w544855 v240081 w439130.w611278.v274497
open scoped Polynomial AlgebraicGeometry

structure w499469 {g k G : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : w544855 g k Γ} {W : w544855 G 1 Γ}
    (ψ : Fin 8 → Hom X W) (χ : Hom W X) (i₀ : Fin 8) : Prop where
  embedding : ∀ i, (ψ i).v917309
  scalar : ∃ d : Fin 8 → ℤ, d i₀ = 1 ∧ ∀ i a, χ.real ((ψ i).real a) = d i • a
  w129731 : ∀ b, ∃ a : Fin 8 → _, b = ∑ i, (ψ i).w129731 (a i)
  real : ∀ b, ∃ a : Fin 8 → _, b = ∑ i, (ψ i).real (a i)

def w556459 : Prop := w895700 fun {g _ Γ} X =>
  ∃ (W : w544855 (8 * g) 1 Γ) (ψ : Fin 8 → Hom X W) (χ : Hom W X) (i₀ : _), w499469 ψ χ i₀

def w840561 {g k : ℕ} {Γ : Subgroup (RingAut ℂ)} (X : w544855 g k Γ) (e : w340002 →+* ℂ) : Prop := ∀ n : ℕ, n ≠ 0 →
  ∃ Z : Finset w340002, ∀ σ : Γ, (∀ z ∈ Z, σ.1 (e z) = e z) → ∀ y, n • y = 0 → X.action σ y = y

def w300461 : Prop := w895700 fun {_ _ Γ} X => ∀ G (W : w544855 G 1 Γ) (ψ : Fin 8 → Hom X W) χ i₀, w499469 ψ χ i₀ →
  (∀ e, w840561 X e → w840561 W e) ∧ ∀ σ, (∀ b b', W.w581457 σ b b' → X.w581457 σ (χ.real b) (χ.real b')) ∧
    ∀ p, p.Prime → X.w644599 σ p → W.w644599 σ p

noncomputable abbrev w632358 {G : ℕ} (Ω : Matrix (Fin G) (Fin G) ℂ) (b : V (Fin G)) (i : w529675 (Fin G) 4) : ℂ :=
  w871485 4 Ω i b

def w969875 : Prop := ∀ G Γ (W : w544855 G 1 Γ) σ b b', W.w746031 σ (w871485 4 W.Ω) →
  (W.w581457 σ b b' ↔ w439130.w611278.v274497.w581457 (w632358 W.Ω) σ.1 b b')

def w956198 : Prop := ∀ (K : w870640) [NumberField K] (e : w340002 →+* ℂ) G M (W : w544855 G 1 (v050344 (e '' K))), G ≠ 0 →
  M ≠ 0 → 4 ∣ M → w840561 W e → ∃ (L : w870640) (_ : NumberField L) (z : w644027 G M L), K ≤ L ∧
    finrank ℚ L ≤ finrank ℚ K * w933826 G 1 M ∧ z.Ω = W.Ω ∧ z.i = e.comp (algebraMap L w340002) ∧
    ∀ σ : w807688.v050344 (e '' K),
      (σ.1 ∈ w807688.v050344 (e '' L) → W.w746031 σ (w871485 4 W.Ω)) ∧
        ((∀ y, (2 * M ^ 4) • y = 0 → W.action σ y = y) → σ.1 ∈ w807688.v050344 (e '' L))

def w384642 : Prop := w597169 fun {K _ A e _} c u => ∀ k (Z : w890608 c u k) X, Z.w408901 X →
  w840561 X e ∧ ∀ (w : w793557 K) (E : v200799 w) (γ : v419327 K) (σ : w807688.v050344 (e '' K)), w966096 A w → w963085 E.e 1 γ.1 →
    (∀ z, σ.1 (e z) = e (γ.1 z)) → X.w644599 σ E.p

def v105724 : Prop := ∀ [Algebra w340002 ℂ] G (Ω : Matrix (Fin G) (Fin G) ℂ) (o : w529675 (Fin G) 4 → w340002) (m : ℕ), w421579 Ω →
  v760179 (algebraMap w340002 ℂ) o (v779970 4 Ω 0) → (∀ b, IsIntegral ℤ (o b) ∧ (o b ≠ 0 → w230632 (o b) m)) →
    w822559 (w632358 Ω) (4 ^ G * m ^ 2)

def v462320 : Prop := ∀ (L : w870640) [NumberField L] (κ : Type) [Fintype κ] (y : κ → L),
  (y ≠ 0 → ∃ d : L, d ≠ 0 ∧ ∀ i, IsIntegral ℤ (d * y i) ∧ house (d * y i) ≤ Real.exp (2 * logHeight y)) ∧
  ∀ H : ℝ, 0 ≤ H → (∀ i, IsIntegral ℤ (y i) ∧ house (y i) ≤ Real.exp H) → ∃ m : ℕ, m ≠ 0 ∧
    Real.log m ≤ Fintype.card κ * (finrank ℚ L * H) ∧ ∀ i, y i ≠ 0 → w230632 (y i) m

noncomputable def v748800 {L : w870640} {G δ : ℕ} (v : (Fin δ → Option (Option (Fin G))) → L) :
    (MvPolynomial (Fin G) w340002)[X] := ∑ m, .C (.C (v m : w340002)) * ∏ j, (m j).elim .X fun o => o.elim 1 fun i => .C (.X i)

def v006994 {G : ℕ} (P : (MvPolynomial (Fin G) w340002)[X]) : Prop :=
  0 < P.natDegree ∧ (P.map (algebraMap _ (FractionRing (MvPolynomial (Fin G) w340002)))).Separable

def w026923 {G : ℕ} (Ω : Matrix (Fin G) (Fin G) ℂ) (f : Option (Fin G) → w529675 (Fin G) 4) : Prop :=
  ∀ (Q : MvPolynomial (Option (Fin G)) ℂ) n, Q.IsHomogeneous n → (∀ a, MvPolynomial.eval (v779970 4 Ω a ∘ f) Q = 0) → Q = 0

def w707337 (P : ∀ [Algebra w340002 ℂ] (G M : ℕ) (L : w870640) [NumberField L], w644027 G M L → Prop) : Prop :=
  ∀ [Algebra w340002 ℂ] G M (L : w870640) [NumberField L] (z : w644027 G M L), z.i = v929462 L → M ≠ 0 →
    4 * (w100696 G 4).factorial ∣ M → P G M L z

def w195693 : Prop := w707337 fun G _ _ _ z => (∃ f, w026923 z.Ω f) ∧ v834387 (w632358 z.Ω) G

def w920012 : Prop := w707337 fun G _ L _ z => ∀ f i, w026923 z.Ω f → let δ := w100696 G 4
  ∃ v : (Fin δ → Option (Option (Fin G))) → L, v006994 (v748800 v) ∧
    logHeight v ≤ (G + 2) ^ δ * ((G + 2) ^ δ * finrank ℚ L + δ * logHeight z.y) ∧ ∀ b, w632358 z.Ω b (f none) ≠ 0 →
      (v748800 v).eval₂ (MvPolynomial.aeval (v456095 (w632358 z.Ω) f b)).toRingHom (v455516 (w632358 z.Ω) f b i) = 0

def w866591 : Prop := ∀ (L : w870640) [NumberField L] (ι : Type) [Fintype ι] (G δ t : ℕ) (H : ℝ)
  (v : ι → (Fin δ → Option (Option (Fin G))) → L), G + δ + Fintype.card ι + finrank ℚ L ≤ t → 0 ≤ H →
  (∀ i, v006994 (v748800 (v i)) ∧ ∀ m, IsIntegral ℤ (v i m) ∧ house (v i m) ≤ Real.exp H) →
    ∃ (u₀ : Fin G → ℤ) (n : ℕ), n ≠ 0 ∧ Real.log n ≤ (t + 2) ^ 9 * (1 + H) ∧ ∀ i,
      w148481 L δ n u₀ (v748800 (v i)).leadingCoeff (v748800 (v i)).integralNormalization

def w470793 (G D : ℕ) : ℕ := let t := G + w100696 G 4 + 16 ^ G + D
  (t + 2) ^ (2 * t + 14)

def v269328 : Prop := w707337 fun G _ L _ z => ∀ f D, w026923 z.Ω f → finrank ℚ L ≤ D → ∃ n : ℕ, n ≠ 0 ∧
  Real.log n ≤ w470793 G D * (1 + logHeight z.y) ∧ w822559 (w632358 z.Ω) n ∧
    ∃ u₀ l Φ, w439130.w611278.v274497.w161533 (w632358 z.Ω) f L (w100696 G 4) n u₀ l Φ

def w895891 : Prop := w597169 fun {_ _ A e _} c u => ∀ k (Z : w890608 c u k) X G (W : w544855 G 1 _)
  (χ : Hom W X) f, Z.w408901 X → Function.Surjective χ.real → w026923 W.Ω f → letI := e.toAlgebra
    ∃ b, w632358 W.Ω b (f none) ≠ 0 ∧ AlgebraicIndependent w340002 (v456095 (w632358 W.Ω) f b) ∧
      ∀ O : A.X.left.Opens, Nonempty O → ⊤ ≤ (Z.cover (χ.real b)).v207258 ⁻¹ᵁ O

def w195221 (M₀ : ℕ → ℕ) (G : ℕ) : ℕ := M₀ G * (4 * (w100696 G 4).factorial)

def w821764 (M₀ C : ℕ → ℕ) (g d : ℕ) : ℕ :=
  let D := d * w933826 (8 * g) 1 (w195221 M₀ (8 * g))
  w470793 (8 * g) D * ((C (8 * g + w195221 M₀ (8 * g) + D) + 1) *
    (1 + D * (1 + D.factorial + w814108.w540565 D)))

def w727392 : Prop := w439130.w611278.w561494.w953830 → ∀ M₀ C : ℕ → ℕ, Monotone C → (∀ G, M₀ G ≠ 0) →
  (∀ G M, M ≠ 0 → M₀ G ∣ M → w202749 G M fun d => C (G + M + d)) → w041309 (w821764 M₀ C)

structure w710782 : Prop where
  w604386 : w556459
  w460858 : w300461
  w116030 : w969875
  w967019 : w956198
  w398147 : w384642
  w881236 : v105724
  clear : v462320
  w197307 : w195693
  w824428 : w920012
  w216032 : v462320 → w866591
  denominator : v105724 → v462320 → w920012 → w866591 → v269328
  genericPoint : w895891
  w038961 : w556459 → w300461 → w969875 → w956198 → w384642 → w195693 → v269328 →
    w895891 → w727392

theorem w710782.w562623 (P : w710782) : w727392 :=
  P.w038961 P.w604386 P.w460858 P.w116030 P.w967019 P.w398147 P.w197307
    (P.denominator P.w881236 P.clear P.w824428 (P.w216032 P.clear)) P.genericPoint

end w595962.v274497
