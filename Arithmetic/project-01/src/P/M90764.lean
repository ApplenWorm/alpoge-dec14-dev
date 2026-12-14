import P.M85682

noncomputable section

open MvPolynomial NumberField Topology w341306
open Filter hiding map

namespace w675311

structure v943885 (s N n d a b : ℕ) (θ : v821188 N (v167553 s N d)) where
  P : ∀ (L : Type) [Field L], w572068 s N L → Prop
  basic : ∀ (L : Type) [Field L] (F : w572068 s N L), P L F →
    w294144 d F ∧ w128340 n d a b (w553143 d F) ∧ ∃ I, (w141780 I F).det ≠ 0
  move : ∀ (L : Type) [Field L] [CharZero L] (F : w572068 s N L) (g : GL (Fin N) L), P L F → P L (w547636 g.val F)
  field : ∀ (K L : Type) [Field K] [CharZero K] [Field L] (φ : K →+* L) (F : w572068 s N K), P L (map φ F) ↔ P K F
  w630204 : ∀ (A E : Type) [CommRing A] [IsDomain A] [CharZero A] [Field E] [Algebra A E] [IsFractionRing A E]
    (F : w572068 s N A), w294144 d F → w961044 A fun L _ φ => CharZero L → P L (map φ F) → P E (map (algebraMap A E) F)
  inj : ∀ (p : ℕ) (k E : Type) [Field k] [Algebra k ℂ] [Field E] [Algebra k E] (F₀ : w572068 s N E)
    (δ₀ : Fin p → Derivation k E E), P E F₀ → (∀ (v : Fin p → E) Y, w814801 (∑ i, v i • δ₀ i) F₀ = w393319 Y F₀ → v = 0) →
    ∃ T : Set E, T.Finite ∧ ∀ (A : Subalgebra k E) (F : w572068 s N A) (δ : Fin p → Derivation k A A), A.FG → T ⊆ A →
      map (A.val : A →+* E) F = F₀ → (∀ i (x : A), (δ i x : E) = δ₀ i x) →
        ∀ φ : A →ₐ[k] ℂ, LinearIndependent ℂ fun i => w526106 d θ F φ (δ i)

def w587113 : Prop := ∀ (p : ℕ) (k A : Type) [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
  (δ : Fin p → Derivation k A A) (φ : A →ₐ[k] ℂ) (v : Fin p → ℂ), ∃ (r : ℝ) (Φ : (Fin 1 → ℂ) → A →ₐ[k] ℂ), 0 < r ∧
    Φ 0 = φ ∧ ∀ x, AnalyticOnNhd ℂ (fun y => Φ y x) (Metric.ball 0 r) ∧
      fderiv ℂ (fun y => Φ y x) 0 (fun _ => 1) = ∑ i, v i * φ (δ i x)

def w984768 : Prop := ∀ (s N n d a b p : ℕ) (k A : Type) [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] (F : w572068 s N A)
  (U : Set (Fin p → ℂ)) (Φ : (Fin p → ℂ) → A →ₐ[k] ℂ), w128340 n d a b (w553143 d F) → IsOpen U →
  (∀ x, AnalyticOnNhd ℂ (fun y => Φ y x) U) → w505523 n d a b U (fun y => w910061 (Φ y : A →+* ℂ) (w553143 d F)) ∧
    ∀ (q : ℕ) (δ : Fin q → Derivation k A A) (c : Fin q → ℂ) (y v : Fin p → ℂ),
      (∀ x, fderiv ℂ (fun y' => Φ y' x) y v = ∑ i, c i * Φ y (δ i x)) →
        w219778 d (fun y => w910061 (Φ y : A →+* ℂ) (w553143 d F)) y v = ∑ i, c i • w910061 (Φ y : A →+* ℂ) (w553143 d (w814801 (δ i) F))

def v619242 : Prop := ∀ (N n d a b : ℕ) (J : Type) (c R : ℝ) (θ : v821188 N J) (G : (Fin 1 → ℂ) → J → w704041 N),
  w869881 n d a b c θ → 0 < R → w505523 n d a b (Metric.ball 0 R) G → c * ‖w456816 d θ G 0 fun _ => 1‖ ^ 2 ≤ 2 / R ^ 2

def v939668 : Prop := ∀ (s N n d a b p : ℕ) (c : ℝ) (θ : v821188 N (v167553 s N d)) (k A : Type) [Field k] [Algebra k ℂ]
  [CommRing A] [Algebra k A] (τ : Fin p → A) (δ : Fin p → Derivation k A A) (F : w572068 s N A), w869881 n d a b c θ →
  w128340 n d a b (w553143 d F) → (∀ i j, δ i (τ j) = if i = j then 1 else 0) →
  (∀ φ : A →ₐ[k] ℂ, LinearIndependent ℂ fun i => w526106 d θ F φ (δ i)) → w109492 δ (v034202 d θ δ F)

def w196174 : Prop := ∀ (s N n d a b p : ℕ) (c : ℝ) (θ : v821188 N (v167553 s N d)) (k A : Type) [Field k] [Algebra k ℂ]
  [CommRing A] [Algebra k A] [Algebra.FiniteType k A] (δ : Fin p → Derivation k A A) (F : w572068 s N A) (g : GL (Fin N) A),
  w869881 n d a b c θ → w294144 d F → w128340 n d a b (w553143 d F) → w128340 n d a b (w553143 d (w547636 g.val F)) →
    v034202 d θ δ (w547636 g.val F) = v034202 d θ δ F

def w896426 : Prop := ∀ (s N n d a b p : ℕ) (c : ℝ) (θ : v821188 N (v167553 s N d)) (e : w711835 s N (N - (n + 1)) d),
  w869881 n d a b c θ → ∃ (u u' : ℕ) (B : ℝ), ∀ (k A : Type) [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (δ : Fin p → Derivation k A A) (F : w572068 s N A) (φ : A →ₐ[k] ℂ) (l : Fin e.t) (R : ℝ),
    w294144 d F → w128340 n d a b (w553143 d F) → 1 ≤ R → (∀ α, ‖φ (F.coeff α)‖ ≤ R) →
      v034202 d θ δ F φ * ‖φ (w080660 F (e.φ l) ^ u')‖ ^ 2 ≤
        B * R ^ (2 * u) * ∑ α : Fin p → w141595 s N d, ‖φ (Matrix.of fun i j => δ i (F.coeff (α j).1)).det‖ ^ 2

def w352120 : Prop := ∀ (s N n d a b : ℕ) (c : ℝ) (θ : v821188 N (v167553 s N d)) (k A' A ι : Type) [Field k] [Algebra k ℂ]
  [CommRing A'] [CommRing A] [Algebra k A'] [Algebra k A] [Algebra A' A] [IsScalarTower k A' A] [Finite ι] (y : ι → A')
  (e u : A') [IsLocalization.Away e A] (D' : Derivation k A' A') (D : Derivation k A A) (F : w572068 s N A),
  w869881 n d a b c θ → Algebra.adjoin k (Set.range y) = ⊤ → D' e = e * u →
  (∀ x, D (algebraMap A' A x) = algebraMap A' A (D' x)) → w128340 n d a b (w553143 d F) →
    ∃ (m : ℕ) (B : ℝ), ∀ (φ : A →ₐ[k] ℂ) (R : ℝ), 1 ≤ R → (∀ i, ‖φ (algebraMap A' A (y i))‖ ≤ R) →
      ‖w526106 d θ F φ D‖ ≤ B * R ^ m

def w115538 : Prop := ∀ (s N n d a b p : ℕ) (c : ℝ) (θ : v821188 N (v167553 s N d)) (k E : Type) [Field k] [Algebra k ℂ]
  [Field E] [Algebra k E] (F₀ : w572068 s N E), w869881 n d a b c θ → w128340 n d a b (w553143 d F₀) →
  ∃ T : Set E, T.Finite ∧ ∀ (A' A : Subalgebra k E) (e : E) (D : Fin p → Derivation k E E)
    (δ : Fin p → Derivation k A A) (M : Matrix (Fin p) (Fin p) A) (F : w572068 s N A), w769887 T A' e D → A' ≤ A →
    e⁻¹ ∈ A → map (A.val : A →+* E) F = F₀ → (∀ b (x : A), D b x = ∑ a, (M b a : E) * δ a x) →
      ∃ (q : ℕ) (y : Fin q → A) (B : ℝ), (∀ i, (y i : E) ∈ A') ∧
        ∀ φ : A →ₐ[k] ℂ, v034202 d θ δ F φ * ‖φ M.det‖ ^ 2 ≤ B * ∑ i, ‖φ (y i)‖ ^ 2

def w217964 : Prop := ∀ (k E J : Type) [Field k] [Algebra k ℂ] [Field E] [Algebra k E] [Fintype J] (p : ℕ)
  (A : Subalgebra k E) [IsFractionRing A E] (τ : Fin p → A) (δ : Fin p → Derivation k A A) (W : (A →ₐ[k] ℂ) → ℝ)
  (κ : J → Type) [∀ j, Fintype (κ j)] (a : ∀ j, κ j → A) (b : J → A), 0 < p → A.FG →
  IsTranscendenceBasis k (fun i => (τ i : E)) → (∀ i j, δ i (τ j) = if i = j then 1 else 0) →
  (∀ i, ∃ D : Derivation k E E, ∀ x : A, (δ i x : E) = D x) → w109492 δ W →
  (∀ j, b j ≠ 0 ∧ ∃ B : ℝ, ∀ φ : A →ₐ[k] ℂ, W φ * ‖φ (b j)‖ ^ 2 ≤ B * ∑ β, ‖φ (a j β)‖ ^ 2) →
    ∃ (m : ℕ) (s : E), 0 < m ∧ s ≠ 0 ∧ ∀ O : ValuationSubring E, Over k O → ∀ i j,
      ∃ β, O.valuation (s * (v122109 τ i : A) * (b j : E) ^ m) ≤ O.valuation (a j β : E) ^ m

def w434178 (Q : ∀ (s N n d : ℕ), (∀ (L : Type) [Field L], w572068 s N L → Prop) → Prop) : Prop :=
  ∀ (s N n d a b : ℕ) (c : ℝ) (θ : v821188 N (v167553 s N d)) (𝒞 : v943885 s N n d a b θ), w869881 n d a b c θ → Q s N n d 𝒞.P

def Core : Prop := w434178 fun s N n d P => ∀ (p : ℕ) (k E J : Type) [Field k] [Algebra k ℂ] [Field E] [Algebra k E]
  [Finite J] (τ : Fin p → E) (δ : Fin p → Derivation k E E) (F : w572068 s N E) (h : J → GL (Fin N) E), 0 < p →
  (⊤ : IntermediateField k E).FG → IsTranscendenceBasis k τ → (∀ a b, δ a (τ b) = if a = b then 1 else 0) → P E F →
  (∀ (D : Derivation k E E) Y, w814801 D F = w393319 Y F → D = 0) →
    ∃ (m : ℕ) (t : E), 0 < m ∧ t ≠ 0 ∧ ∀ O : ValuationSubring E, Over k O → ∀ i,
      (∃ z : Fin p → E, O.valuation (t * v122109 τ i) ≤ O.valuation (Matrix.of fun b a => δ a (z b) / z b).det ^ m) ∧
      ∀ j, w966096 (N - (n + 1)) d O (w547636 (h j).val F) → ∃ α : Fin p → v973332 s N →₀ ℕ,
        O.valuation (t * v122109 τ i) ≤ O.valuation (Matrix.of fun b a => δ a ((w547636 (h j).val F).coeff (α b))).det ^ m

def w514240 : Prop := w434178 fun s N n d P => ∀ (p : ℕ) (k L J : Type) [Field k] [Algebra k ℂ] [Field L] [Algebra k L]
  [Finite J] (τ : Fin p → L) (F : w572068 s N L) (h : J → GL (Fin N) L), 0 < p → AlgebraicIndependent k τ → P L F →
  (∀ (D : Derivation k L L) Y, w814801 D F = w393319 Y F → ∀ a, D (τ a) = 0) →
  (∀ D : Derivation k L L, (∀ a, D (τ a) = 0) → w814801 D F = 0 ∧ ∀ j i i', D ((h j).val i i') = 0) →
    ∃ (m : ℕ) (t : L), 0 < m ∧ t ≠ 0 ∧ ∀ O : ValuationSubring L, Over k O → ∀ i,
      (∃ (z : Fin p → L) (M : Matrix (Fin p) (Fin p) L), O.valuation (t * v122109 τ i) ≤ O.valuation M.det ^ m ∧
        ∀ (D : Derivation k L L) b, ∑ a, M b a * D (τ a) = D (z b) / z b) ∧
      ∀ j, w966096 (N - (n + 1)) d O (w547636 (h j).val F) →
        ∃ (α : Fin p → v973332 s N →₀ ℕ) (M : Matrix (Fin p) (Fin p) L), O.valuation (t * v122109 τ i) ≤ O.valuation M.det ^ m ∧
          ∀ (D : Derivation k L L) b, ∑ a, M b a * D (τ a) = D ((w547636 (h j).val F).coeff (α b))

def w101886 : Prop := w434178 fun s N n d P => ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K]
  (F : w572068 s N K) (𝒯 : Set (Set K)), P K F → 𝒯.Finite →
  (∀ T ∈ 𝒯, ∀ O : ValuationSubring K, Over k O → T ⊆ O → v379426 (N - (n + 1)) d O F) →
    ∃ (p m : ℕ) (τ : Fin p → K) (f : K) (g : GL (Fin N) (AlgebraicClosure K)), AlgebraicIndependent k τ ∧ f ≠ 0 ∧
      (∀ α, IsAlgebraic (IntermediateField.adjoin k (Set.range fun a => algebraMap K (AlgebraicClosure K) (τ a)))
        ((w547636 g.val (map (algebraMap K (AlgebraicClosure K)) F)).coeff α)) ∧
      ∀ O : ValuationSubring K, Over k O →
        ∃ ρ, Frame k O {z | (∃ T ∈ 𝒯, T ⊆ O) → O.valuation z = 1} τ ρ ∧ ∀ i, f * v122109 τ i * ρ ^ m ∈ O

def w535222 : Prop := ∀ (s N d p : ℕ) (K : Type) [Field K] [CharZero K] (x : w141595 s N d → K) (τ : Fin p → K)
  (g : GL (Fin N) (AlgebraicClosure K)) (Q : (v973332 s N →₀ ℕ) → Polynomial (MvPolynomial (Fin p) ℚ))
  (u₀ : MvPolynomial (w141595 s N d) ℚ) (w : Fin p → MvPolynomial (w141595 s N d) ℚ),
  IntermediateField.adjoin ℚ (Set.range x) = ⊤ → (∀ a, aeval x (w a) = aeval x u₀ * τ a) →
  (∀ α, aeval τ (Q α).leadingCoeff ≠ 0 ∧ (Q α).eval₂ ((algebraMap K (AlgebraicClosure K)).comp
    (aeval τ : MvPolynomial (Fin p) ℚ →ₐ[ℚ] K).toRingHom)
      ((w547636 g.val (map (algebraMap K (AlgebraicClosure K)) (w770926 x))).coeff α) = 0) →
  ∃ u : MvPolynomial (w141595 s N d) ℚ, aeval x u ≠ 0 ∧ ∀ r, ∃ c : ℕ, ∀ (F : Type) [Field F] [NumberField F]
    (y : w141595 s N d → F) (H : ℝ), Module.finrank ℚ F = r → 1 ≤ H →
    (∀ P : MvPolynomial (w141595 s N d) ℚ, aeval x P = 0 → aeval y P = 0) → aeval y (u * u₀) ≠ 0 →
    (∀ a, v074912 H (aeval y (w a) / aeval y u₀)) →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (h : GL (Fin N) L), Module.finrank ℚ L ≤ c ∧
        ∀ α, v074912 (c * H ^ c) ((w547636 h.val (map (algebraMap F L) (w770926 y))).coeff α)

def w183831 : Prop := ∀ (ι : Type) [Finite ι] (Q : ℕ → ∀ (F : Type) [Field F] [NumberField F], (ι → F) → Prop),
  (∀ c c', c ≤ c' → ∀ (F : Type) [Field F] [NumberField F] y, Q c F y → Q c' F y) →
  (∀ (K : Type) [Field K] [CharZero K] (x : ι → K), IntermediateField.adjoin ℚ (Set.range x) = ⊤ →
    ∃ (u : MvPolynomial ι ℚ) (c : ℕ), aeval x u ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F] (y : ι → F),
      (∀ P : MvPolynomial ι ℚ, aeval x P = 0 → aeval y P = 0) → aeval y u ≠ 0 → Q c F y) →
    ∃ c, ∀ (F : Type) [Field F] [NumberField F] (y : ι → F), Q c F y

def w207321 : Prop := w434178 fun s N n d P => ∀ r : ℕ, ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K],
  Module.finrank ℚ K = r → ∀ (M : ℕ) (F : w572068 s N K), 0 < M → P K F →
    (∀ O : ValuationSubring K, O.valuation (M : K) = 1 → w966096 (N - (n + 1)) d O F) → w987038 c M F

def w709329 : Prop := ∀ (s N n d a b : ℕ) (θ : v821188 N (v167553 s N d)), w659242 n d a b θ →
  ∃ 𝒞 : v943885 s N n d a b θ, ∀ (L : Type) [Field L] (F : w572068 s N L), 𝒞.P L F ↔ w371974 n d a b F

end w675311
