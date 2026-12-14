import P.M22210
import P.M14733

noncomputable section

open NumberField MvPolynomial Matrix MeasureTheory
open scoped LaurentSeries

namespace w439130.w705092.w151119
open w541206

variable {R : Type} [CommRing R]

abbrev w042895 (R : Type) [CommRing R] : Type := MvPolynomial (Fin 3) R

def w236986 (δ : ℕ) : ℕ := (δ - 1).choose 2

def v080867 (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ) (G : w042895 R) : R := aeval (fun m => G.coeff m) Δ

def w466165 {A : Type} [CommRing A] [Algebra R A] (G : w042895 R) (x : Fin 3 → A) (i : Fin 3) : A := aeval x (pderiv i G)

def w900539 (δ : ℕ) (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ) : Prop := Δ.IsHomogeneous (3 * (δ - 1) ^ 2) ∧
  ∑ m ∈ Δ.support, (Δ.coeff m).natAbs ≤ 2 ^ (3 * δ) ^ 5 ∧ ∀ (L : Type) [Field L] [IsAlgClosed L] (G : w042895 L),
    G.IsHomogeneous δ → (v080867 Δ G = 0 ↔ ∃ x ≠ (0 : Fin 3 → L), w466165 G x = 0)

def w300133 (G : w042895 R) : Prop := ∀ (L : Type) [Field L] [Algebra R L] (x y : Fin 3 → L) (i : Fin 3), x i ≠ 0 → y i = 0 →
  aeval x G = 0 → w466165 G x = 0 → (∀ j ≠ i, ∑ k, aeval x (pderiv k (pderiv j G)) * y k = 0) → y = 0

def w863326 (G : w042895 R) (x : Fin 3 → R) (X : Fin 3 → R⸨X⸩) (ρ : R⸨X⸩) : Prop := aeval X G = 0 ∧
  (∀ i, (X i).coeff 0 = x i ∧ ∀ n < 0, (X i).coeff n = 0) ∧ (∀ n < 0, ρ.coeff n = 0) ∧ IsUnit (ρ.coeff 0) ∧
    X ⨯₃ (fun i => LaurentSeries.derivative R (X i)) = ρ • w466165 G X

def v024771 (X : Fin 3 → R⸨X⸩) (y : R⸨X⸩) : Prop := ∀ l : Fin 3 → R, ∑ i, l i * (X i).coeff 0 = 0 →
  ∃ (n : ℕ) (H : w042895 R), H.IsHomogeneous n ∧ y * (∑ i, l i • X i) ^ n = aeval X H

def v110816 (X : Fin 3 → R⸨X⸩) : Subalgebra R R⸨X⸩ := Algebra.adjoin R {y | v024771 X y}

def w747219 (δ : ℕ) (G : w042895 R) (X : Fin 3 → R⸨X⸩) : Prop := G.IsHomogeneous δ ∧ w209013 G ∧
  G.coeff (Finsupp.single 2 δ) = 1 ∧ X 0 = HahnSeries.single 1 1 ∧ X 1 = 1 ∧ ∃ ρ, w863326 G ![0, 1, 0] X ρ

def w364882 : Prop := ∀ (L : Type) [Field L] [IsAlgClosed L],
  (∀ (a b : ℕ) (G H : w042895 L), 0 < a → 0 < b → G.IsHomogeneous a → H.IsHomogeneous b →
    ∃ x ≠ (0 : Fin 3 → L), eval x G = 0 ∧ eval x H = 0) ∧
  ∀ (m : ℕ) (F q : Fin 3 → w042895 L), (∀ i, (F i).IsHomogeneous m) → (∀ x, (∀ i, eval x (F i) = 0) → x = 0) →
    (∀ i, (q i).totalDegree < m) → ∑ i, q i * F i = 0 → q = 0

def w946769 : Prop := ∀ (L : Type) [Field L] (A : Matrix (Fin 3) (Fin 3) (w042895 L)),
  (∀ A', A' *ᵥ X = A *ᵥ X → A'.det - A.det ∈ Ideal.span (Set.range (A *ᵥ X))) ∧
    ∀ e : ℕ, (∀ i, X i ^ e ∈ Ideal.span (Set.range (A *ᵥ X))) → A.det ∉ Ideal.span (Set.range (A *ᵥ X))

def v647082 : Prop := ∀ δ, 2 ≤ δ → ∃ Δ, w900539 δ Δ

def w514921 : Prop := ∀ δ Δ, 3 ≤ δ → w900539 δ Δ → ∀ (R : Type) [CommRing R] (G : w042895 R) (x : Fin 3 → R) (i : Fin 3)
  (I : Ideal R), G.IsHomogeneous δ → x i = 1 → (∀ j, w466165 G x j ∈ I) → (eval x G = 0 → v080867 Δ G ∈ I ^ 2) ∧
    ∀ (y : Fin 3 → R) (k : Fin 3), eval x G ∈ I → y i = 0 → y k = 1 →
      (∀ j ≠ i, ∑ k, eval x (pderiv k (pderiv j G)) * y k ∈ I) → v080867 Δ G ∈ I ^ 2

def w803156 : Prop := ∀ δ Δ, 3 ≤ δ → w900539 δ Δ → ∀ (G : w042895 ℂ) (x : Fin 3 → ℂ), G.IsHomogeneous δ →
  (∀ m, ‖G.coeff m‖ ≤ 1) → ‖v080867 Δ G‖ ≤ 2 ^ (3 * δ) ^ 5 ∧
    (‖x‖ = 1 → eval x G = 0 → ‖v080867 Δ G‖ ≤ 2 ^ (3 * δ) ^ 7 * ‖w466165 G x‖ ^ 2)

def w984841 : Prop := ∀ δ Δ, 3 ≤ δ → w900539 δ Δ → ∀ (O : Type) [CommRing O] [IsLocalRing O]
  [Finite (IsLocalRing.ResidueField O)] (G : w042895 O), G.IsHomogeneous δ →
    v080867 Δ G ∉ IsLocalRing.maximalIdeal O ^ 2 → w300133 (map (IsLocalRing.residue O) G)

def w868406 : Prop := ∀ δ Δ, 3 ≤ δ → w900539 δ Δ → ∀ (O E : Type) [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [Field E] [Algebra O E] [IsFractionRing O E] (G : w042895 O) (x : Fin 3 → E)
  (X : Fin 3 → E⸨X⸩) (ρ c : E⸨X⸩) (i : Fin 3), G.IsHomogeneous δ → v080867 Δ G ≠ 0 → x ≠ 0 →
  w863326 (map (algebraMap O E) G) x X ρ → c ≠ 0 → (∀ j, v804745 (algebraMap O E).range (c * X j)) →
    (x i ^ (δ - 3) * ρ.coeff 0) ^ 2 * algebraMap O E (v080867 Δ G) ∈ (algebraMap O E).range ∧
      (w300133 (map (IsLocalRing.residue O) G) → x i ^ (δ - 3) * ρ.coeff 0 ∈ (algebraMap O E).range)

def w271827 : Prop := ∀ (δ : ℕ) (G : w042895 ℂ) (U : Set ℂ) (X : ℂ → Fin 3 → ℂ), 2 ≤ δ → G.IsHomogeneous δ → w209013 G →
  IsOpen U → DifferentiableOn ℂ X U → (∀ s ∈ U, eval (X s) G = 0 ∧ X s ≠ 0 ∧ ∀ s' ∈ U, X s ⨯₃ X s' = 0 → s = s') →
    ∫⁻ s in U, ENNReal.ofReal (‖X s ⨯₃ deriv X s‖ ^ 2 / ‖X s‖ ^ 4) ≤ 100 * δ

def w643926 : Prop := ∀ (δ a n : ℕ) (G H H' : w042895 ℂ) (x : Fin 3 → ℂ) (X : Fin 3 → ℂ⸨X⸩) (ρ c y z : ℂ⸨X⸩) (m : ℝ),
  3 ≤ δ → G.IsHomogeneous δ → w209013 G → x ≠ 0 → w863326 G x X ρ → w371391 a y → w371391 (a + 1) z →
  v804745 {w | ‖w‖ ≤ 1} y → v804745 {w | ‖w‖ ≤ 1} z → c ≠ 0 → (∀ j, c * X j ∈ Algebra.adjoin ℂ {y, z}) →
  H.IsHomogeneous n → H'.IsHomogeneous n → aeval X H' ≠ 0 → y * aeval X H' = z * aeval X H →
  (∀ w : Fin 3 → ℂ, ‖w‖ = 1 → eval w G = 0 → m ≤ ‖w466165 G w‖) → ‖x‖ ^ (δ - 3) * ‖ρ.coeff 0‖ * m ≤ 10 ^ 4 * δ

def w226772 : Prop := ∀ (δ : ℕ) (R : Type) [CommRing R] (G : w042895 R), G.IsHomogeneous δ →
  (eval ![0, 1, 0] G = 0 → IsUnit (w466165 G (![0, 1, 0] : Fin 3 → R) 2) →
    ∃ X ρ, X 0 = HahnSeries.single 1 1 ∧ X 1 = 1 ∧ w863326 G ![0, 1, 0] X ρ) ∧ ∀ x X ρ, w863326 G x X ρ →
  (∀ y, y ∈ v110816 X ↔ v024771 X y) ∧
  (∀ (R' : Type) [CommRing R'] (φ : R →+* R'), w863326 (map φ G) (φ ∘ x) (fun i => (X i).map φ) (ρ.map φ)) ∧
  (∀ μ Φ, w575226 μ Φ → (v110816 X).map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = v110816 (Φ ∘ X) ∧
    ∃ ρ', w863326 G x (Φ ∘ X) ρ' ∧ ρ'.coeff 0 = μ * ρ.coeff 0) ∧
  (∀ (M : GL (Fin 3) R) (c : Rˣ) (G' : w042895 R), G = C (c : R) * aeval (M.1.map C *ᵥ MvPolynomial.X) G' →
    v110816 (M.1.map (algebraMap R R⸨X⸩) *ᵥ X) = v110816 X ∧
      ∃ ρ', w863326 G' (M.1 *ᵥ x) (M.1.map (algebraMap R R⸨X⸩) *ᵥ X) ρ') ∧
  (IsField R → x ≠ 0 → w466165 G x ≠ 0 → ∀ X' ρ', w863326 G x X' ρ' →
    ∃ (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), w575226 μ Φ ∧ (v110816 X).map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = v110816 X')

def v612951 : Prop := ∀ (δ : ℕ) (O : Type) [CommRing O] [IsLocalRing O] (G : w042895 O) (x : Fin 3 → O),
  G.IsHomogeneous δ → w209013 G → eval x G = 0 → (∃ i, IsUnit (x i)) → IsUnit ((δ + 2).factorial : O) →
    ∃ (M : GL (Fin 3) O) (c : Oˣ) (X : Fin 3 → O⸨X⸩), M.1 *ᵥ ![0, 1, 0] = x ∧
      w747219 δ (C (c : O) * aeval (M.1.map C *ᵥ MvPolynomial.X) G) X

def v983226 : Prop := ∀ (δ : ℕ) (R : Type) [CommRing R] [IsDomain R] (G : w042895 R) X, w747219 δ G X →
  ∀ n (H : w042895 R), H.IsHomogeneous n → aeval X H = 0 → G ∣ H

def v100749 : Prop := ∀ (δ : ℕ) (R : Type) [CommRing R] (G : w042895 R) X, w747219 δ G X → ∃ θ : ℕ → Fin (w236986 δ) → R,
  ∀ (R' : Type) [CommRing R'] [IsDomain R'] (φ : R →+* R'),
    (∀ c : ℕ →₀ R', (c.sum fun n a => a • (φ ∘ θ n)) = 0 ↔
      ∃ y ∈ v110816 fun i => (X i).map φ, ∀ n : ℕ, y.coeff (-(n + 1 : ℕ) : ℤ) = c n) ∧
    (∀ y ∈ v110816 fun i => (X i).map φ, (∀ n ≤ 0, y.coeff n = 0) → y = 0) ∧
    (IsField R' → Submodule.span R' (Set.range fun n => φ ∘ θ n) = ⊤)

def w845435 : Prop := ∀ (δ : ℕ) (O : Type) [CommRing O] [IsDomain O] [IsLocalRing O] (G : w042895 O) X, w747219 δ G X →
  ∃ D : w569116 O (w236986 δ), D.v225906 ∧ ∀ (R' : Type) [CommRing R'] [IsDomain R'] (φ : O →+* R'),
    (D.map φ).ring = v110816 fun i => (X i).map φ

def w051943 : Prop := ∀ (δ : ℕ) (L : Type) [Field L] (G : w042895 L) X, w747219 δ G X →
  (IsAlgClosed L → IsIntegrallyClosed (v110816 X)) ∧ ∃ c ≠ (0 : L⸨X⸩), ∀ i, c * X i ∈ v110816 X

def w002023 : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] (g : ℕ) (D : w569116 R g), 0 < g →
  IsUnit (small g : R) → D.v225906 → D.w184541 (fun _ : Unit => 1) → Algebra.Smooth R D.ring

def w947985 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ) (A : Subalgebra F F⸨X⸩) (w : FinitePlace F)
  (O : Subring F) (D : w569116 O g) (μ : Fˣ) (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩), 0 < g → (∀ a, a ∈ O ↔ w a ≤ 1) → w (small g) = 1 → D.v225906 →
  D.w184541 (fun _ : Unit => 1) → w575226 μ Φ → A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = (D.map O.subtype).ring → w060234 g A w.1

def v296206 : Prop := ∀ δ Δ, 3 ≤ δ → w900539 δ Δ → ∀ (F : Type) [Field F] [NumberField F] (G : w042895 F)
  (x : Fin 3 → F), G.IsHomogeneous δ → w209013 G → eval x G = 0 → x ≠ 0 → ∃ X ρ, w863326 G x X ρ ∧
    w742906 (w236986 δ) (v110816 X) ∧ (∀ (w : FinitePlace F) (a : F), w (small (w236986 δ)) = 1 →
      (∀ m, w (a * G.coeff m) ≤ 1) → w (v080867 Δ (C a * G)) = 1 → w060234 (w236986 δ) (v110816 X) w.1) ∧
    ∀ (E : Type) [Field E] [Algebra F E] (v : AbsoluteValue E ℝ) (ι : v110816 X →ₐ[F] E⸨X⸩) μ, w374000 (w236986 δ) v ι μ →
      ∃ (X' : Fin 3 → E⸨X⸩) (ρ' c y z : E⸨X⸩) (n : ℕ) (H H' : w042895 E),
        w863326 (map (algebraMap F E) G) (algebraMap F E ∘ x) X' ρ' ∧ ρ'.coeff 0 = μ * algebraMap F E (ρ.coeff 0) ∧
        w371391 (2 * w236986 δ) y ∧ w371391 (2 * w236986 δ + 1) z ∧ v804745 {w | v w ≤ 1} y ∧ v804745 {w | v w ≤ 1} z ∧ c ≠ 0 ∧
        (∀ j, c * X' j ∈ Algebra.adjoin E {y, z}) ∧ H.IsHomogeneous n ∧ H'.IsHomogeneous n ∧ aeval X' H' ≠ 0 ∧
        y * aeval X' H' = z * aeval X' H

def w070236 : Prop := ∀ (δ r : ℕ) (ε B : ℝ), 3 ≤ δ → 0 ≤ ε → ε ≤ 1 → w803467 (w236986 δ) r ε B →
  w348940 δ r (3 * (δ - 1) ^ 2 * ε) (max B 0 + r * (2 * (3 * δ) ^ 7 + 2 * small (w236986 δ)))

def w798481 : Prop := w892881 → w577549 ∧ w650663

end w439130.w705092.w151119
