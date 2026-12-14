import P.M83125

noncomputable section

open MvPolynomial Topology
open Filter hiding map

namespace w341306

abbrev v860484 (n : ℕ) : Type := Fin n →₀ ℕ

def w276638 (n d : ℕ) : Finset (v860484 n) := Finset.finsuppAntidiag Finset.univ d

section Defs
variable {n p : ℕ} {A : Type} [CommRing A]

def v089970 (Y : Matrix (Fin n) (Fin n) A) (F : MvPolynomial (Fin n) A) : MvPolynomial (Fin n) A :=
  ∑ i, ∑ j, C (Y i j) * (X j * pderiv i F)

def w106649 {k : Type} [CommRing k] [Algebra k A] (D : Derivation k A A) (F : MvPolynomial (Fin n) A) :
    MvPolynomial (Fin n) A := ∑ α ∈ F.support, monomial α (D (F.coeff α))

def val (F : MvPolynomial (Fin n) A) : MvPolynomial (v860484 n) ℤ →+* A := eval₂Hom (Int.castRingHom A) fun α => F.coeff α

def trans (I : Fin n × Fin n → v860484 n) (F : MvPolynomial (Fin n) A) : Matrix (Fin n × Fin n) (Fin n × Fin n) A :=
  Matrix.of fun q r => (X r.2 * pderiv r.1 F).coeff (I q)

variable {K L : Type} [Field K] [Field L]

def Over (k : Type) [Field k] [Algebra k L] (O : ValuationSubring L) : Prop := ∀ a : k, algebraMap k L a ∈ O

def w966096 (O : ValuationSubring L) (F : MvPolynomial (Fin n) L) : Prop :=
  ∃ F₀ : MvPolynomial (Fin n) O, map O.subtype F₀ = F ∧ w209013 F₀

def v379426 (O : ValuationSubring K) (F : MvPolynomial (Fin n) K) : Prop :=
  ∃ (F' : MvPolynomial (Fin n) K) (g : GL (Fin n) (AlgebraicClosure K)), w966096 O F' ∧
    map (algebraMap K (AlgebraicClosure K)) F' = subst g.val (map (algebraMap K (AlgebraicClosure K)) F)

def v107955 (k : Type) [Field k] [Algebra k L] (O : ValuationSubring L) (F : MvPolynomial (Fin n) L)
    (g : GL (Fin n) L) (I : Fin n × Fin n → v860484 n) : Prop := (∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O) ∧
  (∀ q, (subst g.val F).coeff (I q) ∈ (algebraMap k L).range) ∧ O.valuation (trans I (subst g.val F)).det = 1

def Frame (k : Type) [Field k] [Algebra k K] (O : ValuationSubring K) (Z : Set K) (τ : Fin p → K) (ρ : K) : Prop :=
  ∃ (q : ℕ) (z : Fin q → K) (t : Fin p → Fin q → K), (∀ i, z i ≠ 0 ∧ z i ∈ Z) ∧
    (∀ (D : Derivation k K K) (a : Fin p), D (τ a) = ∑ i, t a i * (D (z i) / z i)) ∧
      ∀ I : Fin p → Fin q, O.valuation (Matrix.of fun a b => t a (I b)).det ≤ O.valuation ρ

def v721114 (k : Type) [Field k] [Algebra k L] [Algebra K L] (O : ValuationSubring L) (Z : Set K) (τ : Fin p → K)
    (m : ℕ) (s : L) : Prop := ∃ (q : ℕ) (z : Fin q → K) (c : Fin p → Fin q → L) (M : Matrix (Fin p) (Fin p) L),
  (∀ i, z i ≠ 0 ∧ z i ∈ Z) ∧ (∀ b i, c b i ∈ O) ∧ (∀ (D : Derivation k L L) (b : Fin p),
    ∑ a, M b a * D (algebraMap K L (τ a)) = ∑ i, c b i * (D (algebraMap K L (z i)) / algebraMap K L (z i))) ∧
      O.valuation s ≤ O.valuation M.det ^ m

def v122109 (τ : Fin p → A) : Fin (p + 1) → A := Fin.cons 1 τ

def w309045 {k : Type} [Field k] [Algebra k ℂ] [Algebra k A] (δ : Fin p → Derivation k A A)
    (W : (A →ₐ[k] ℂ) → ℝ) : Prop := (∀ φ, 0 < W φ) ∧
  ∀ (T : Type) (l : Filter T) (Φ : T → A →ₐ[k] ℂ) (φ : A →ₐ[k] ℂ), (∀ a, Tendsto (fun t => Φ t a) l (𝓝 (φ a))) →
    Tendsto (fun t => W (Φ t)) l (𝓝 (W φ)) ∧ ∃ c > (0 : ℝ), ∀ᶠ t in l, ∀ (Θ : ℂ → A →ₐ[k] ℂ) (v : Fin p → ℂ),
      Θ 0 = Φ t → (∀ a, AnalyticAt ℂ (fun s => Θ s a) 0 ∧ HasDerivAt (fun s => Θ s a) (∑ i, v i * Θ 0 (δ i a)) 0) →
        v788731 (fun s => W (Θ s)) 0 (c * ‖v‖ ^ 2)

end Defs

structure w711835 (n d : ℕ) where
  s : ℕ
  N : ℕ
  φ : Fin s → MvPolynomial (v860484 n) ℤ
  G : Fin s → Fin n → Fin n → MvPolynomial (Fin n) (MvPolynomial (v860484 n) ℤ)
  cert : ∀ (A : Type) [CommRing A] (F : MvPolynomial (Fin n) A), F.IsHomogeneous d → ∀ l i,
    C (val F (φ l)) * X i ^ N = ∑ j, map (val F) (G l i j) * pderiv j F
  ne : ∀ (L : Type) [Field L] (F : MvPolynomial (Fin n) L), (d : L) ≠ 0 → F.IsHomogeneous d → w209013 F →
    ∃ l, val F (φ l) ≠ 0

def w629461 : Prop := ∀ n d, Nonempty (w711835 n d)

def w711768 : Prop := ∀ (n : ℕ) (A : Type) [CommRing A] (F : MvPolynomial (Fin n) A), subst 1 F = F ∧
  (∀ g h, subst h (subst g F) = subst (g * h) F) ∧ (∀ g d, F.IsHomogeneous d → (subst g F).IsHomogeneous d) ∧
  (∀ (a : A) g d, F.IsHomogeneous d → subst (a • g) F = C (a ^ d) * subst g F) ∧
  (∀ g : GL (Fin n) A, w209013 F → w209013 (subst g.val F)) ∧
  (∀ (B : Type) [CommRing B] (f : A →+* B), (∀ g, map f (subst g F) = subst (g.map f) (map f F)) ∧
    (∀ Y, map f (v089970 Y F) = v089970 (Y.map f) (map f F)) ∧ (∀ I, trans I (map f F) = (trans I F).map f) ∧
    (∀ φ, val (map f F) φ = f (val F φ)) ∧
    (w209013 F → w209013 (map f F))) ∧
  (∀ Y I q, (v089970 Y F).coeff (I q) = ∑ r, trans I F q r * Y r.1 r.2) ∧
  (∀ g x j, eval x (pderiv j (subst g F)) = ∑ i, g i j * eval (g.mulVec x) (pderiv i F)) ∧
  (∀ (S : Subring A) (g : Matrix (Fin n) (Fin n) A), (∀ α, F.coeff α ∈ S) → (∀ i j, g i j ∈ S) →
    ∀ α, (subst g F).coeff α ∈ S) ∧
  ∀ (k : Type) [CommRing k] [Algebra k A] (D : Derivation k A A), (∀ α, (w106649 D F).coeff α = D (F.coeff α)) ∧
    (∀ d, F.IsHomogeneous d → (w106649 D F).IsHomogeneous d) ∧
    (∀ g : Matrix (Fin n) (Fin n) A, w106649 D (subst g F) =
      subst g (w106649 D F) + ∑ i, ∑ j, C (D (g i j)) * (X j * subst g (pderiv i F))) ∧
    ∀ g : GL (Fin n) A, w106649 D (subst g.val F) = subst g.val (w106649 D F) + v089970 ((g⁻¹).val * g.val.map D) (subst g.val F)

def w996879 : Prop := ∀ (n d : ℕ) (e : w711835 n d) (L : Type) [Field L] (O : ValuationSubring L)
  (F : MvPolynomial (Fin n) L), F.IsHomogeneous d → O.valuation (d : L) = 1 →
    (w966096 O F ↔ (∀ α, F.coeff α ∈ O) ∧ ∃ l, O.valuation (val F (e.φ l)) = 1)

def w752521 : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L],
  (∀ (S : Set L) (y : L), IsAlgebraic (IntermediateField.adjoin k S) y ↔
    ∀ D : Derivation k L L, (∀ s ∈ S, D s = 0) → D y = 0) ∧
  (∀ (p : ℕ) (τ : Fin p → L), AlgebraicIndependent k τ →
    ∃ δ : Fin p → Derivation k L L, ∀ a b, δ a (τ b) = if a = b then 1 else 0) ∧
  ∀ (K : Type) [Field K] [Algebra k K] [Algebra K L] [IsScalarTower k K L],
    (∀ D : Derivation k K K, ∃ D' : Derivation k L L, ∀ x, D' (algebraMap K L x) = algebraMap K L (D x)) ∧
    ∀ (p : ℕ) (τ : Fin p → K) (δ : Fin p → Derivation k K K), IsTranscendenceBasis k τ →
      (∀ a b, δ a (τ b) = if a = b then 1 else 0) → ∀ (D : Derivation k L L) (x : K),
        D (algebraMap K L x) = ∑ a, algebraMap K L (δ a x) * D (algebraMap K L (τ a))

def v240138 : Prop := ∀ (k E ι : Type) [Field k] [Field E] [Algebra k E] [Finite ι] (T : Set E)
  (δ : ι → Derivation k E E), (⊤ : IntermediateField k E).FG → T.Finite → ∃ A : Subalgebra k E, A.FG ∧
    IsFractionRing A E ∧ T ⊆ A ∧ ∃ δ' : ι → Derivation k A A, ∀ i (a : A), (δ' i a : E) = δ i a

def v834856 : Prop := ∀ (n d : ℕ) (L : Type) [Field L] [CharZero L] (F : MvPolynomial (Fin n) L), 3 ≤ d →
  F.IsHomogeneous d → w209013 F → ∃ I, (trans I F).det ≠ 0

def Lift : Prop := ∀ (k R ι : Type) [Field k] [Infinite k] [CommRing R] [IsDomain R] [ValuationRing R] [Algebra k R]
  [IsAlgClosed (FractionRing R)] [Fintype ι] [DecidableEq ι] (P : ι → MvPolynomial ι R) (u : MvPolynomial ι R)
  (x₀ : ι → R), IsUnit (eval x₀ (u * (Matrix.of fun q r => pderiv r (P q)).det)) →
    ∃ x : ι → R, (∀ q, eval x (P q) ∈ (algebraMap k R).range) ∧ IsUnit (eval x u)

def w238359 : Prop := ∀ (n d : ℕ) (k L : Type) [Field k] [CharZero k] [Field L] [IsAlgClosed L] [Algebra k L]
  (O : ValuationSubring L) (F : MvPolynomial (Fin n) L), 3 ≤ d → Over k O → F.IsHomogeneous d → w966096 O F →
    ∃ g I, v107955 k O F g I

def w962545 : Prop := ∀ (n : ℕ) (k L : Type) [Field k] [Field L] [Algebra k L] (O : ValuationSubring L)
  (F : MvPolynomial (Fin n) L) (g : GL (Fin n) L) (I : Fin n × Fin n → v860484 n), v107955 k O F g I →
  (∀ α, F.coeff α ∈ O) → (∀ α, ∃ c : v860484 n → L, (∀ β, c β ∈ O) ∧ ∀ D : Derivation k L L,
      D ((subst g.val F).coeff α) = ∑ β ∈ F.support, c β * D (F.coeff β)) ∧
    (∀ D : Derivation k L L, w106649 D F = 0 → ∀ i j, D (g.val i j) = 0) ∧
    ∀ (D : Derivation k L L) (Y : Matrix (Fin n) (Fin n) L), w106649 D (subst g.val F) = v089970 Y (subst g.val F) →
      w106649 D (subst g.val F) = 0

def Base : Prop := ∀ (n d : ℕ) (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (F : MvPolynomial (Fin n) K),
  3 ≤ d → F.IsHomogeneous d → w209013 F → ∃ (p : ℕ) (τ : Fin p → K) (g : GL (Fin n) (AlgebraicClosure K))
    (I : Fin n × Fin n → v860484 n), AlgebraicIndependent k τ ∧ v107955 k ⊤ (map (algebraMap K (AlgebraicClosure K)) F) g I ∧
      ∀ D : Derivation k (AlgebraicClosure K) (AlgebraicClosure K), (∀ a, D (algebraMap K _ (τ a)) = 0) ↔
        w106649 D (subst g.val (map (algebraMap K (AlgebraicClosure K)) F)) = 0

def w219229 : Prop := ∀ (k K L J : Type) [Field k] [CharZero k] [Field K] [Field L] [Algebra k K] [Algebra k L]
  [Algebra K L] [IsScalarTower k K L] [Finite J] [Nonempty J] (p m : ℕ) (O : ValuationSubring K) (Z : Set K)
  (τ : Fin p → K) (O' : J → ValuationSubring L) (s : J → L), 0 < m →
  (∀ j, (O' j).comap (algebraMap K L) = O ∧ s j ≠ 0 ∧ v721114 k (O' j) Z τ m (s j)) →
    ∃ ρ, Frame k O Z τ ρ ∧ ∀ j, s j * algebraMap K L ρ ^ m ∈ O' j

def w227496 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (p m : ℕ) (τ : Fin p → K)
  (s : AlgebraicClosure K), 0 < m → s ≠ 0 → (∀ a, τ a ≠ 0) → ∃ (r : ℕ) (f : K), f ≠ 0 ∧
    ∀ (O : ValuationSubring K) (Z : Set K), (∀ O' : ValuationSubring (AlgebraicClosure K),
      O'.comap (algebraMap K _) = O → ∀ i, v721114 k O' Z τ m (s * algebraMap K _ (v122109 τ i))) →
        ∃ ρ, Frame k O Z τ ρ ∧ ∀ i, f * v122109 τ i * ρ ^ r ∈ O

def w364395 : Prop := ∀ (L ι : Type) [Field L] (S : Set L) (T : ι → Set L), (∀ i, (T i).Finite) →
  (∀ O : ValuationSubring L, S ⊆ O → ∃ i, T i ⊆ O) → ∃ s : Finset ι, ∀ O : ValuationSubring L, S ⊆ O → ∃ i ∈ s, T i ⊆ O

def w212575 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K]
  (O : ValuationSubring (AlgebraicClosure K)) (y : AlgebraicClosure K), Over k O →
    ∃ (q : ℕ) (z : Fin q → K) (c : Fin q → AlgebraicClosure K), (∀ i, z i ≠ 0 ∧ c i ∈ O) ∧
      ∀ D : Derivation k (AlgebraicClosure K) (AlgebraicClosure K),
        D y / y = ∑ i, c i * (D (algebraMap K _ (z i)) / algebraMap K _ (z i))

def w101886 : Prop := ∀ (n d : ℕ) (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K]
  (F : MvPolynomial (Fin n) K) (𝒯 : Set (Set K)), 3 ≤ d → F.IsHomogeneous d → w209013 F → 𝒯.Finite →
  (∀ T ∈ 𝒯, ∀ O : ValuationSubring K, Over k O → T ⊆ O → v379426 O F) →
    ∃ (p m : ℕ) (τ : Fin p → K) (f : K) (g : GL (Fin n) (AlgebraicClosure K)), AlgebraicIndependent k τ ∧ f ≠ 0 ∧
      (∀ α, IsAlgebraic (IntermediateField.adjoin k (Set.range fun a => algebraMap K (AlgebraicClosure K) (τ a)))
        ((subst g.val (map (algebraMap K (AlgebraicClosure K)) F)).coeff α)) ∧
      ∀ O : ValuationSubring K, Over k O →
        ∃ ρ, Frame k O {z | (∃ T ∈ 𝒯, T ⊆ O) → O.valuation z = 1} τ ρ ∧ ∀ i, f * v122109 τ i * ρ ^ m ∈ O

end w341306
