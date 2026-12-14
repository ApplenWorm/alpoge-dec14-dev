import P.M79279

noncomputable section

open MvPolynomial w341306 Matrix IntermediateField

namespace w675311.B

section Defs
variable {N p : ℕ} {A L J : Type} [CommRing A] [Field L]

def w236494 (G : J → v288669 N A) : MvPolynomial (J × (Fin N →₀ ℕ)) ℤ →+* A :=
  eval₂Hom (Int.castRingHom A) fun u => (G u.1).coeff u.2

def w206144 (c : ℕ) (O : ValuationSubring L) (G : J → v288669 N L) : Prop := ∃ G₀ : J → v288669 N O, w910061 O.subtype G₀ = G ∧ v589840 c G₀

def w995979 (n : ℕ) {Ω : Type} (R : Type) [Field Ω] [Field R] [Algebra Ω R] (τ : Fin p → Ω) : Prop :=
  ∃ (m : ℕ) (w : Fin m → R) (η : Fin n → R), adjoin Ω (Set.range w) = ⊤ ∧
    ∀ i, IsAlgebraic (Subring.closure (Set.range (algebraMap Ω R ∘ τ) ∪ Set.range η)) (w i)

def w533583 (n p : ℕ) (Ω R : Type) [Field Ω] [Field R] [Algebra Ω R] : Prop := ∀ (q : ℕ) (τ : Fin q → Ω), w995979 n R τ → p ≤ q

end Defs

structure w395785 (N c d : ℕ) (J : Type) where
  t : ℕ
  φ : Fin t → MvPolynomial (J × (Fin N →₀ ℕ)) ℤ
  good : ∀ (L : Type) [Field L] (O : ValuationSubring L) (G : J → v288669 N L), (∀ j, (G j).IsHomogeneous d) →
    (w206144 c O G ↔ (∀ j α, (G j).coeff α ∈ O) ∧ ∃ l, O.valuation (w236494 G (φ l)) = 1)
  arch : ∃ (B : ℝ) (e : ℕ), 0 < B ∧ ∀ (l) (G : J → w704041 N) (R : ℝ), (∀ j, (G j).IsHomogeneous d) → 1 ≤ R →
    (∀ j α, ‖(G j).coeff α‖ ≤ R) → ∀ x ∈ v439092 G, ‖x‖ = 1 → ∃ (ι : Fin c → J) (κ : Fin c → Fin N),
      ‖w236494 G (φ l)‖ ≤ B * R ^ e * ‖eval x (v015178 G ι κ)‖

def w451000 : Prop := ∀ (N c d : ℕ) (J : Type) [Fintype J], Nonempty (w395785 N c d J)

def w539223 : Prop := ∀ (N n d u u' : ℕ) (J : Type) [Fintype J] (e : w395785 N (N - (n + 1)) d J), ∃ u₁ : ℕ,
  w416059 fun k _ _ _ _ _ p _ A _ _ δ _ => ∀ (N' d' r q e' : ℕ) (l S) (J' : Type) [Fintype J'] θ ϑ ν (G : J → v288669 N A) G'
    (P : w689945 ⟨N, n, d, N', d', r, q, e', l, S⟩ A), w374004 (J' := J') k u u' θ ϑ ν G G' P → ∃ B : ℝ,
    ∀ (φ : A →ₐ[k] ℂ) (t : Fin e.t) (j : ℕ) (v : Fin j → Fin p → ℂ) (R ρ : ℝ), 1 ≤ R → 0 < ρ →
      (∀ m α, ‖φ ((G m).coeff α)‖ ≤ R ∧ ∀ i, ‖∑ a, v i a * φ (δ a ((G m).coeff α))‖ ≤ ρ) →
      ‖w737743 ϑ δ G' P φ v‖ * ‖φ (w236494 G (e.φ t))‖ ^ (u' * j) ≤ (B * R ^ u₁ * ρ) ^ j * ‖w737743 ϑ δ G' P φ ![]‖

def w891814 : Prop := w416059 fun k _ _ _ _ _ p _ A _ _ δ _ => ∀ (σ : v088177) (J J' : Type) [Fintype J] [Fintype J']
  u u' θ ϑ ν (e : w395785 σ.N (σ.N - (σ.n + 1)) σ.d J) (G G₂ : J → v288669 σ.N A) (G' : J' → v288669 σ.N' A) (P P₂ : w689945 σ A)
  (t : Fin e.t) (M : Matrix (Fin p) (Fin p) A), w374004 k u u' θ ϑ ν G G' P → w374004 k u u' θ ϑ ν G₂ G' P₂ →
  w490007 J ϑ → w379608 G' P P₂ → ∃ (m : ℕ) (a : Fin m → A),
    (∀ C : Subring A, (∀ j α, (G₂ j).coeff α ∈ C ∧ ∀ i, ∑ c, M i c * δ c ((G₂ j).coeff α) ∈ C) → ∀ β, a β ∈ C) ∧
      w289413 ϑ ν δ G' P M a (w236494 G₂ (e.φ t) ^ u')

def w869626 : Prop := w944772 fun N n d p E J H _ _ _ τ δ G => ∀ [Algebra w340002 ℂ], ∃ (N' d' r q e q' u u' : ℕ) (l : _) (S : _)
  (c : ℝ) (θ : v821188 N' (Fin q')) (ϑ : v512374 ⟨N, n, d, N', d', r, q, e, l, S⟩ (Fin q')) (ν : _) (G' : Fin q' → v288669 N' E),
  w869881 (r * n) d' 0 0 c θ ∧ w128340 (r * n) d' 0 0 G' ∧ w490007 J ϑ ∧ ∀ T : Set E, T.Finite → ∃ (m : ℕ)
    (A : Subalgebra w340002 E) (τ₁ : Fin p → A) (y : Fin m → A) (δ₁ : Fin p → Derivation w340002 A A)
    (G₀ : Option H → J → v288669 N A) (G₁ : Fin q' → v288669 N' A) (P : Option H → w689945 ⟨N, n, d, N', d', r, q, e, l, S⟩ A) (B : ℝ),
    (fun i => (τ₁ i : E)) = τ ∧ w774392 τ δ (fun i => (y i : E)) A ∧ T ⊆ A ∧ (∀ i (x : A), (δ₁ i x : E) = δ i x) ∧
    w910061 (A.val : A →+* E) G₁ = G' ∧ (∀ h, w910061 (A.val : A →+* E) (G₀ h) = G h ∧ w374004 w340002 u u' θ ϑ ν (G₀ h) G₁ (P h) ∧
      w379608 G₁ (P none) (P h)) ∧ ∀ φ : A →ₐ[w340002] ℂ, ‖w737743 ϑ δ₁ G₁ (P none) φ ![]‖ ^ 2 * (1 + ∑ i, ‖φ (τ₁ i)‖ ^ 2) ≤ B

def w470504 : Prop := w944772 fun N n _ p E J _ _ _ _ τ δ G => 0 < p →
  (∀ h (D : Derivation w340002 E E), (∀ j α, D ((G h j).coeff α) = 0) → D = 0) →
  ∃ (m : ℕ) (π : (Fin m → Fin p) → E), π ≠ 0 ∧ ∀ O : ValuationSubring E, Over w340002 O →
    (∃ (z : Fin p → E) (M' : Matrix (Fin p) (Fin p) E), M' * (Matrix.of fun a b => δ a (z b) / z b) = 1 ∧
      ∀ i (I : Fin m → Fin p), v122109 τ i * w668941 π (fun t => M' (I t)) ∈ O) ∧
    ∀ h, w206144 (N - (n + 1)) O (G h) → ∃ (α : Fin p → J × (Fin N →₀ ℕ)) (M' : Matrix (Fin p) (Fin p) E),
      M' * (Matrix.of fun a b => δ a ((G h (α b).1).coeff (α b).2)) = 1 ∧
        ∀ i (I : Fin m → Fin p), v122109 τ i * w668941 π (fun t => M' (I t)) ∈ O

def w060685 (Q : ∀ (E Ω R R' : Type) [Field E] [Field Ω] [Field R] [Field R'] [Algebra E Ω] [Algebra E R] [Algebra Ω R'],
    Prop) : Prop := ∀ (E Ω R R' : Type) [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [Field R] [Field R']
  [Algebra E Ω] [Algebra E R] [Algebra Ω R'] (j : R →+* R'), w803620.v021549 E R → w070328 (algebraMap E Ω) j → Q E Ω R R'

def Spec : Prop := w060685 fun E Ω R R' _ _ _ _ _ _ _ => ∀ (ι κ : Type) [Finite ι] [Finite κ] (x : ι → R')
  (U : κ → Set ι), (∀ u, adjoin Ω (x '' U u) = ⊤) → ∃ T : Set Ω, T.Finite ∧ ∀ (B : Subalgebra E Ω) (σ : B →ₐ[E] E),
    T ⊆ B → ∃ x' : ι → R, (∀ u, adjoin E (x' '' U u) = ⊤) ∧ ∀ P : MvPolynomial ι B,
      eval₂ ((algebraMap Ω R').comp (B.val : B →+* Ω)) x P = 0 → eval₂ ((algebraMap E R).comp (σ : B →+* E)) x' P = 0

def v717220 : Prop := w060685 fun E Ω R R' _ _ _ _ _ _ _ => ∀ (n p : ℕ), (w533583 n p E R ↔ w533583 n p Ω R') ∧
  ∀ τ : Fin p → Ω, w533583 n p E R → w995979 n R' τ → ∀ a, IsAlgebraic E (τ a)

def w353198 : Prop := ∀ (n p : ℕ) (E Ω R' : Type) [Field E] [CharZero E] [Field Ω] [Field R'] [Algebra E Ω] [Algebra Ω R']
  (τ : Fin p → E), Algebra.trdeg Ω R' = n → w995979 n R' (algebraMap E Ω ∘ τ) → ∃ (R : Type) (_ : Field R) (_ : Algebra E R)
    (j : R →+* R'), w803620.v021549 E R ∧ w070328 (algebraMap E Ω) j ∧ w995979 n R τ ∧ (GT.w909576 Ω R' → GT.w909576 E R)

def w545488 : Prop := ∀ (n : ℕ) (K R R' : Type) [Field K] [CharZero K] [Field R] [Field R'] [Algebra K R]
  [Algebra (AlgebraicClosure K) R'] (j : R →+* R'), w803620.v021549 K R → w803620.v775441 K R → Algebra.trdeg K R = n →
  w070328 (algebraMap K (AlgebraicClosure K)) j → ∃ (p : ℕ) (τ : Fin p → K), AlgebraicIndependent ℚ τ ∧
    w995979 n R' (algebraMap K (AlgebraicClosure K) ∘ τ) ∧ w533583 n p (AlgebraicClosure K) R'

def w260089 : Prop := ∀ (n p : ℕ) (E Ω R R' : Type) [Field E] [Algebra w340002 E] [Field Ω] [IsAlgClosed Ω] [Field R] [Field R']
  [Algebra E Ω] [Algebra.IsAlgebraic E Ω] [Algebra E R] [Algebra Ω R'] (j : R →+* R') (τ : Fin p → E), w803620.v021549 w340002 E →
  IsTranscendenceBasis w340002 τ → w803620.v775441 E R → Algebra.trdeg E R = n → w070328 (algebraMap E Ω) j → w533583 n p Ω R' →
    w788527 E R

def w884158 : Prop := ∀ (N n d p : ℕ) (E L R J H : Type) [Field E] [CharZero E] [IsAlgClosed E] [Field L] [CharZero L]
  [Algebra E L] [Field R] [Algebra E R] [Fintype J] [Fintype H] [Nonempty H] (τ : Fin p → E) (G : H → J → v288669 N E)
  (x : H → Fin N → R), 0 < p → IsTranscendenceBasis ℚ τ → Algebra.trdeg E R = n → GT.w909576 E R → w533583 n p E R →
  (∀ h, w128340 n d 0 0 (G h) ∧ w037192 (G h) (x h)) → ∃ (m : ℕ) (π : (Fin m → Fin p) → L), π ≠ 0 ∧
    ∀ O : ValuationSubring L, Over ℚ O → (∃ (z : Fin p → L) (M M' : Matrix (Fin p) (Fin p) L), M' * Mᵀ = 1 ∧
      (∀ (D : Derivation ℚ L L) b, ∑ a, M b a * D (algebraMap E L (τ a)) = D (z b) / z b) ∧
        ∀ i (I : Fin m → Fin p), algebraMap E L (v122109 τ i) * w668941 π (fun t => M' (I t)) ∈ O) ∧
      ∀ h (D : Fin m → Derivation ℚ L L), w206144 (N - (n + 1)) O (w910061 (algebraMap E L) (G h)) →
        (∀ t j α, D t (algebraMap E L ((G h j).coeff α)) ∈ O) →
          ∀ i, algebraMap E L (v122109 τ i) * w668941 π (fun t a => D t (algebraMap E L (τ a))) ∈ O

def w279502 (Q : ∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [CharZero Ω] [Algebra K Ω] (_ : IntermediateField ℚ Ω),
    Prop) : Prop := ∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [CharZero Ω] [Algebra K Ω] [IsAlgClosure K Ω] (p : ℕ)
  (τ : Fin p → K) (E : IntermediateField ℚ Ω), w803620.v021549 ℚ K → AlgebraicIndependent ℚ τ →
  (∀ z, z ∈ E ↔ IsAlgebraic (adjoin ℚ (Set.range (algebraMap K Ω ∘ τ))) z) → Q K Ω E

def w174305 : Prop := w279502 fun K Ω _ _ _ _ _ E => ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (O : ValuationSubring Ω)
  (u : σ → K) (i : σ), w803620.w220459 ℚ (O.comap (algebraMap K Ω)) u i → (E : Set Ω) ⊆ O ∨ ∃ (q : ℕ) (w : Fin q → Ω) (θ : Ω)
    (V : Subring E) (χ : Polynomial (MvPolynomial (Fin q) V)) (ev : MvPolynomial (Fin q) V →+* Ω),
    ev = eval₂Hom ((E.val : E →+* Ω).comp V.subtype) w ∧ IsTranscendenceBasis E w ∧ (∀ a : V, ((a : E) : Ω) ∈ O) ∧
    (∀ P, O.valuation (ev P) < 1 ↔ ∀ α, O.valuation ((P.coeff α : E) : Ω) < 1) ∧ (∀ j, w j ∈ O) ∧ χ.Monic ∧
    Irreducible (χ.map (map V.subtype)) ∧ χ.eval₂ ev θ = 0 ∧ O.valuation (χ.derivative.eval₂ ev θ) = 1 ∧
    (∀ s : K, algebraMap K Ω s ∈ O → ∃ a b : Polynomial (MvPolynomial (Fin q) V), O.valuation (b.eval₂ ev θ) = 1 ∧
      algebraMap K Ω s * b.eval₂ ev θ = a.eval₂ ev θ) ∧ ∀ D : Derivation ℚ Ω Ω,
      w803620.w746031 D O (Set.range (algebraMap K Ω)) → ∀ a : V, D ((a : E) : Ω) ∈ O

def v160468 : Prop := w279502 fun K Ω _ _ _ _ _ E => ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (O : ValuationSubring Ω)
  (u : σ → K) (i : σ) (B : Subalgebra E Ω) (ι : Type) [Finite ι] (s : ι → B), B.FG →
  w803620.w220459 ℚ (O.comap (algebraMap K Ω)) u i → (∀ a, (s a : Ω) ∈ O ∧ (s a : Ω) ∈ Set.range (algebraMap K Ω)) →
    ∃ φ : B →ₐ[E] E, ∀ a, (φ (s a) : Ω) ∈ O ∧
      ∀ D : Derivation ℚ Ω Ω, w803620.w746031 D O (Set.range (algebraMap K Ω)) → D (φ (s a) : Ω) ∈ O

def v517067 : Prop := w279502 fun K Ω _ _ _ _ _ E => ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (A : Subalgebra ℚ K)
  [IsFractionRing A K] (z : σ → K) (D : σ → Derivation ℚ K K) (D' : σ → Derivation ℚ Ω Ω) (B : Subalgebra E Ω) (ι : Type)
  [Finite ι] (s : ι → B), A.FG → B.FG → w803620.w387038 z D → (∀ b, ∀ a ∈ A, D b a ∈ A) →
  (∀ b a, D' b (algebraMap K Ω a) = algebraMap K Ω (D b a)) → (∀ a, (s a : Ω) ∈ algebraMap K Ω '' A) →
    ∃ (q : ℕ) (φ : Fin q → B →ₐ[E] E), ∀ c : Ω, (∀ (O : ValuationSubring Ω) h, algebraMap K Ω '' A ⊆ O →
      (∀ a, (φ h (s a) : Ω) ∈ O ∧ ∀ b, D' b (φ h (s a) : Ω) ∈ O) → c ∈ O) →
        ∀ O : ValuationSubring Ω, algebraMap K Ω '' A ⊆ O → c ∈ O

def w668506 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (T : Set K), T.Finite →
  adjoin k T = ⊤ → ∃ (q P : ℕ) (A : Fin q → Subalgebra k K) (z : Fin q → Fin P → K)
    (D : Fin q → Fin P → Derivation k K K), (∀ ν, (A ν).FG ∧ T ⊆ A ν ∧ w803620.w387038 (z ν) (D ν) ∧
      ∀ i, z ν i ∈ A ν ∧ (z ν i)⁻¹ ∈ A ν ∧ ∀ a ∈ A ν, D ν i a ∈ A ν) ∧
    ∀ O : ValuationSubring K, Over k O → T ⊆ O → ∃ ν, (A ν : Set K) ⊆ O

def w848932 : Prop := ∀ (K L : Type) [Field K] [CharZero K] [Field L] [CharZero L] [Algebra K L] (p m P : ℕ)
  (O : ValuationSubring L) (Z : Set K) (τ : Fin p → K) (π : (Fin m → Fin p) → L) (z : Fin P → K)
  (D : Fin P → Derivation ℚ K K), AlgebraicIndependent ℚ τ → w803620.w387038 z D → (∀ i, z i ∈ Z ∧ algebraMap K L (z i) ∈ O) →
  (∀ i (I : Fin m → Fin P), algebraMap K L (v122109 τ i) * w668941 π (fun t a => algebraMap K L (D (I t) (τ a))) ∈ O) →
    w252939 ℚ O Z τ π

def w557887 : Prop := ∀ (N n d : ℕ) (K R R' J ι : Type) [Field K] [CharZero K] [Field R] [Field R'] [Algebra K R]
  [Algebra (AlgebraicClosure K) R'] [Fintype J] [Finite ι] (y : ι → K) (G : J → v288669 N K) (x : Fin N → R) (j : R →+* R'),
  adjoin ℚ (Set.range y) = ⊤ → w128340 n d 0 0 G → w037192 G x → Algebra.trdeg K R = n → w803620.v775441 K R →
  GT.w909576 K R → w070328 (algebraMap K (AlgebraicClosure K)) j → ∃ (p m : ℕ) (τ : Fin p → K) (π : (Fin m → Fin p) → K),
    AlgebraicIndependent ℚ τ ∧ π ≠ 0 ∧ w995979 n R' (algebraMap K (AlgebraicClosure K) ∘ τ) ∧ ∀ O : ValuationSubring K,
      Over ℚ O → w410675 ℚ O {z | (∀ i, y i ∈ O) ∧ w206144 (N - (n + 1)) O G → O.valuation z = 1} τ π

end w675311.B
