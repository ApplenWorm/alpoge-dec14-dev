import P.M75986
import P.M28006

noncomputable section
open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
namespace w439130.w705092.w113691
open w439130.w705092.Field w439130.w705092.w541206

section
variable {k K Λ : Type} [Field k] [Field K] [Algebra k K] [CommRing Λ]

def v407544 (g : ℕ) (G : k[X]) : Prop := (2 : k) ≠ 0 ∧ G.Separable ∧ G.natDegree = 2 * g + 2 ∧ IsSquare G.leadingCoeff

def w085875 (g : ℕ) (G : ℤ[X]) (N : ℤ) : Prop :=
  ∀ (κ : Type) [Field κ], (N : κ) ≠ 0 → v407544 g (G.map (Int.castRingHom κ))

def w160444 (G : k[X]) (x y : K) : Prop := Transcendental k x ∧ y ^ 2 = aeval x G ∧ adjoin k {x, y} = ⊤

def w115927 (j : K →ₐ[k] k⸨X⸩) (x y : K) (a b : k) : Prop :=
  j x = algebraMap k _ a + HahnSeries.single 1 1 ∧ (j y).order = 0 ∧ (j y).coeff 0 = b ∧ b ≠ 0

def w405588 (R : Λ) (G : Λ[X]) : Prop := C R ∈ Ideal.span {G, derivative G}

def w611105 (O : ValuationSubring K) (D : Derivation ℤ K K) (x y η : K) : Prop :=
  ∃ u ∈ Subfield.closure {x, y}, O.valuation η ≤ O.valuation (D u / u)

def v296260 (p G : ℂ[X]) : ℝ≥0∞ := ∫⁻ z : ℂ, ‖p.eval z‖ₑ ^ 2 / ‖G.eval z‖ₑ

def v220501 (t : Λ) : Λ[X] :=
  (4 * X ^ 2 - 4 * X + 3) * (C t * (X - 1) ^ 2 + X * (X + 2)) * (C t * ((X - 1) * (X - 3)) + X ^ 2)

def w324735 : ℤ[X] := 25 * X ^ 4 + 127 * X ^ 3 + 240 * X ^ 2 + 200 * X + 62
end

def w905337 (P : ∀ {k K : Type} [Field k] [Field K] [Algebra k K], k[X] → K → K → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (G : k[X]) (x y : K), (2 : k) ≠ 0 → G.Separable →
    0 < G.natDegree → w160444 G x y → P G x y

def w762719 (P : ∀ {k K : Type} [Field k] [Field K] [Algebra k K], (K →ₐ[k] k⸨X⸩) → k[X] → k[X] → k⸨X⸩ → k → Prop) :
    Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (g : ℕ) (G p : k[X]) (x y : K) (a b : k)
  (j : K →ₐ[k] k⸨X⸩), v407544 g G → w160444 G x y → w782387 k K g → w115927 j x y a b → p.natDegree + 1 ≤ g →
    P j G p (j (aeval x p / y)) (p.eval a / b)

def w450903 : Prop := ∀ (k : Type) [Field k] (G : k[X]),
  ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (x y : K), w160444 G x y

def v645707 : Prop := w905337 fun {k K} _ _ _ _ x y => finrank k⟮x⟯ K = 2 ∧
  (∀ p q : k[X], aeval x p + aeval x q * y = 0 → p = 0 ∧ q = 0) ∧ ∀ f : K,
    (∃ p q s : k[X], s ≠ 0 ∧ f * aeval x s = aeval x p + aeval x q * y) ∧
    (IsIntegral (Algebra.adjoin k {x}) f ↔ ∃ p q : k[X], f = aeval x p + aeval x q * y)

def w500197 : Prop := w905337 fun G x y => ∀ a b, b ≠ 0 → b ^ 2 = G.eval a → ∃ j, w115927 j x y a b

def v529054 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (g : ℕ) (G : k[X]), v407544 g G →
  (reflect (2 * g + 2) G).Separable ∧ 0 < (reflect (2 * g + 2) G).natDegree ∧
    ∀ x y : K, w160444 G x y → w160444 (reflect (2 * g + 2) G) x⁻¹ (y / x ^ (g + 1))

def w306959 : Prop := ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K] (g : ℕ) (G : k[X])
  (x y : K), v407544 g G → w160444 G x y → w782387 k K g

def w781595 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (g : ℕ) (G : ℤ[X]) (N : ℤ)
  (x y : K) (w : FinitePlace F), w085875 g G N → w N = 1 → w160444 (G.map (Int.castRingHom F)) x y → w130293 K g w.1

def v728262 : Prop := ∀ (k : Type) [Field k], ∃ D : Derivation k k⸨X⸩ k⸨X⸩, ∀ f, D f = LaurentSeries.derivative k f

def v717320 : Prop := ∀ (Λ : Type) [CommRing Λ] (G : Λ[X]) (N : Λ),
  (∀ (κ : Type) [Field κ] (ρ : Λ →+* κ), ρ N ≠ 0 → (G.map ρ).Separable) → ∃ e : ℕ, w405588 (N ^ e) G

def w681072 : Prop := ∀ (Λ L M : Type) [CommRing Λ] [Field L] [Algebra Λ L] [AddCommGroup M] [Module L M]
  [Module Λ M] [IsScalarTower Λ L M] (D : Derivation Λ L M) (O : ValuationSubring L) (g : ℕ) (G p : Λ[X]) (R : Λ)
  (x y : L), (∀ c, algebraMap Λ L c ∈ O) → G.natDegree ≤ 2 * g + 2 → p.natDegree + 1 ≤ g → w405588 R G →
  w405588 R (reflect (2 * g + 2) G) → y ≠ 0 → y ^ 2 = aeval x G → ∃ a ∈ O, ∃ b ∈ O, ∃ u ∈ O, ∃ v ∈ O,
    u ∈ Subfield.closure {x, y} ∧ v ∈ Subfield.closure {x, y} ∧
      (algebraMap Λ L R * aeval x p / y) • D x = a • D u + b • D v

def w053834 : Prop := w762719 fun j _ _ η c => w183589 1 (w801563 j) η ∧ η.coeff 0 = c

def w271827 : Prop := ∀ (U : Set ℂ) (Φ : ℂ → ℂ) (h : ℂ → ℝ≥0∞), IsOpen U → DifferentiableOn ℂ Φ U → Measurable h →
  ∫⁻ T, ∑' z : {z ∈ U | Φ z = T ∧ deriv Φ z ≠ 0}, h z ≤ ∫⁻ z in U, h z * ‖deriv Φ z‖ₑ ^ 2

def w298759 : Prop := w762719 fun j G p η _ => ∀ σ, 4 * v296260 (p.map σ) (G.map σ) ≤ 1 → w681354 1 (w801563 j) η σ

def w963489 : Prop := ∀ (g : ℕ) (G p : ℂ[X]), v407544 g G → p.natDegree + 1 ≤ g →
  ∀ᶠ c : ℕ in Filter.atTop, 4 * v296260 (C (c : ℂ)⁻¹ * p) G ≤ 1

def w659497 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : F) (e R : ℕ) (c : FinitePlace F → F), b ≠ 0 →
  R ≠ 0 → (∀ v, c v = R * (if v a < 1 then 1 else a ^ e) / b) → {v : FinitePlace F | v (c v) ≠ 1}.Finite ∧
    ∑ᶠ v : FinitePlace F, Real.log (v (c v)) = e * logHeight₁ a - finrank ℚ F * Real.log R +
      ∑ v : InfinitePlace F, v.mult * (Real.log (v b) - e * log⁺ (v a))

def w868653 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℤ), n ≠ 0 → ∃ S : Finset (FinitePlace F),
  (∀ w ∉ S, w n = 1) ∧ 0 ≤ w563039 (S : Set (FinitePlace F)) ∧
    w563039 (S : Set (FinitePlace F)) ≤ finrank ℚ F * Real.log |(n : ℝ)|

def w716735 : Prop := ∀ (F : Type) [Field F] [NumberField F] (e R : ℕ) (G : ℤ[X]) (N : ℤ) (a b : F)
  (p : InfinitePlace F → F[X]), N ≠ 0 → R ≠ 0 → w085875 (e + 1) G N → b ≠ 0 → b ^ 2 = aeval a G →
  (∀ v, (p v).natDegree ≤ e ∧ (p v).eval a ≠ 0 ∧ ∀ σ, InfinitePlace.mk σ = v →
    4 * v296260 ((p v).map σ) (G.map (Int.castRingHom ℂ)) ≤ 1) →
  (∀ (L : Type) [Field L] [Algebra F L] (D : Derivation ℤ L L) (O : ValuationSubring L) (x y : L), y ≠ 0 →
    y ^ 2 = aeval x G → w611105 O D x y (R * x ^ e / y * D x) ∧
      (O.valuation (algebraMap F L a) < 1 → w611105 O D x y (R / y * D x))) →
  ∃ A : Subalgebra F F⸨X⸩, w742906 (e + 1) A ∧
    (∀ w : FinitePlace F, w N = 1 → w (small (e + 1)) = 1 → w060234 (e + 1) A w.1) ∧
    ∀ h, w630947 1 (v973109 A F) h → e * logHeight₁ a - finrank ℚ F * Real.log R +
      ∑ v : InfinitePlace F, v.mult * (Real.log (v ((p v).eval a)) - e * log⁺ (v a)) ≤ h

def v617641 : Prop := ∀ (L : Type) [Field L] (D : Derivation ℤ L L) (O : ValuationSubring L) (G : ℤ[X]) (x y : L),
  x ∈ O → y ≠ 0 → y ^ 2 = aeval x G → O.valuation 2 = 1 → (∃ i ≤ 2, O.valuation (aeval x (derivative^[i] G)) = 1) →
    w611105 O D x y (1 / y * D x)

def w272473 : Prop := ∀ (κ : Type) [Field κ] (t : κ), (6 : κ) ≠ 0 →
  (t * (t + 1) * (3 * t - 1) * (t - 3) ≠ 0 → v407544 2 (v220501 t)) ∧
  (∀ x, (∀ i ≤ 2, (derivative^[i] (v220501 t)).eval x = 0) → t = 0 ∧ x = 0) ∧
    ∃ i ≤ 2, (derivative^[i] (reflect 6 (v220501 t))).eval 0 ≠ 0

def w498032 : Prop := ∀ (L : Type) [Field L] (D : Derivation ℤ L L) (O : ValuationSubring L) (t : ℤ) (x y : L), y ≠ 0 →
  y ^ 2 = aeval x (v220501 t) → O.valuation 6 = 1 → O.valuation t < 1 → O.valuation x < 1 → w611105 O D x y (x / y * D x)

def w841506 : Prop := ∃ R : ℕ, R ≠ 0 ∧ ∀ (t : ℤ) (L : Type) [Field L] (D : Derivation ℤ L L)
  (O : ValuationSubring L) (x y : L), t % 12 = 1 → y ≠ 0 → y ^ 2 = aeval x (v220501 t) →
    w611105 O D x y (R * x / y * D x) ∧ (O.valuation t = 1 → w611105 O D x y (R / y * D x))

def w766927 : Prop := ∃ c t₀ : ℕ, c ≠ 0 ∧ ∀ t : ℕ, t₀ ≤ t → 4 * v296260 (C (t / c : ℂ) * (X - 1)) (v220501 (t : ℂ)) ≤ 1

def w419744 : Prop := ∀ (t : ℕ) (a : ℚ), 13 ≤ t → a = (3 * t ^ 2 + 6 * t - 1) / (4 * (t ^ 2 - 1)) →
  (∃ b : ℚ, b ≠ 0 ∧ b ^ 2 = aeval a (v220501 (t : ℤ))) ∧ |a| ≤ 1 ∧ 1 / 8 ≤ |a - 1| ∧ 2 * Real.log t - 5 ≤ logHeight₁ a

def w496845 : Prop := ∀ (e r : ℕ) (G : ℤ[X]) (N : ℤ) (α β B : ℝ), N ≠ 0 → w085875 (e + 1) G N →
  w308967 (e + 1) r α β B → ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F] (a b : F), finrank ℚ F ≤ r →
    b ≠ 0 → b ^ 2 = aeval a G → e * logHeight₁ a ≤ β * Real.log |(NumberField.discr F : ℝ)| + c

def v665085 : Prop := w085875 2 (X ^ 6 - 2) 6 ∧ ∀ r : ℕ, 0 < r → w085875 (2 * r - 1) (w324735.comp (X ^ r)) (930 * r)

def w279138 : Prop := ∀ M : ℝ, (∃ u v : ℚ, v ≠ 0 ∧ v ^ 2 = u ^ 3 - 2 ∧ IsSquare u.den ∧ M ≤ logHeight₁ u) ∧
  ∃ z v : ℚ, v ≠ 0 ∧ v ^ 2 = aeval z w324735 ∧ M ≤ logHeight₁ z

def w400415 : Prop := ∀ (z : ℚ) (r : ℕ), 0 < r → ∃ (F : Type) (_ : Field F) (_ : NumberField F) (θ : F),
  θ ^ r = z ∧ ℚ⟮θ⟯ = ⊤ ∧ finrank ℚ F ≤ r ∧ r * logHeight₁ θ = finrank ℚ F * logHeight₁ z

def w476367 : Prop := ∀ (F : Type) [Field F] [NumberField F] (θ : F), ℚ⟮θ⟯ = ⊤ →
  Real.log |(NumberField.discr F : ℝ)| ≤ (2 * finrank ℚ F - 2) * logHeight₁ θ + finrank ℚ F ^ 2

def w751009 : Prop := ∀ (F : Type) [Field F] [NumberField F] (θ : F) (u : ℚ), ℚ⟮θ⟯ = ⊤ → θ ^ 2 = u →
  IsSquare u.den → finrank ℚ F = 2 → Real.log |(NumberField.discr F : ℝ)| ≤ logHeight₁ u + 2

structure w900437 : Prop where
  closure : v251379
  w160900 : w110534
  w370232 : w279371
  w658876 : v286846
  w776098 : w052580
  w199792 : w084354.v209832

def w960444 : Prop := v645707 → w500197
def w563120 : Prop := w900437 → v645707 → w500197 → v529054 → w306959
def w271142 : Prop := w450903 → v645707 → w306959 → w781595
def w299108 : Prop := w900437 → v728262 → v529054 → w681072 → w053834
def w500230 : Prop := w900437 → v728262 → v645707 → w271827 → w298759
def w910903 : Prop :=
  w900437 → w450903 → w500197 → w306959 → w781595 → v728262 → w053834 → w298759 → w659497 → w716735
def w623374 : Prop := v529054 → v717320 → w681072 → v617641 → w272473 → w498032 → w841506
def w733607 : Prop := w868653 → w716735 → w272473 → w841506 → w766927 → w419744 → w608852
def w615241 : Prop := v529054 → v717320 → w681072 → w963489 → w868653 → w716735 → w496845
def w055461 : Prop :=
  w496845 → v665085 → w279138 → w400415 → w476367 → w751009 → w265557

theorem w388078 (e : w900437) (w397363 : w450903) (w831843 : v645707) (exp : w960444) (rev : v529054)
    (gen : w563120) (red : w271142) (w918528 : v728262) (w570589 : v717320) (res : w681072) (w258717 : w299108)
    (w286610 : w271827) (w882408 : w500230) (fin : w963489) (sum : w659497) (w266859 : w868653) (low : w910903)
    (w533946 : v617641) (w031574 : w272473) (w030417 : w498032) (log : w623374) (w002935 : w766927) (w840499 : w419744)
    (one : w733607) (fix : w615241) (w511153 : v665085) (w384631 : w279138) (w645499 : w400415)
    (w231040 : w476367) (w716912 : w751009) (two : w055461) : w608852 ∧ w265557 :=
  have g := gen e w831843 (exp w831843) rev
  have h := low e w397363 (exp w831843) g (red w397363 w831843 g) w918528 (w258717 e w918528 rev res) (w882408 e w918528 w831843 w286610) sum
  ⟨one w266859 h w031574 (log rev w570589 res w533946 w031574 w030417) w002935 w840499, two (fix rev w570589 res fin w266859 h) w511153 w384631 w645499 w231040 w716912⟩

end w439130.w705092.w113691
