import P.M61616

noncomputable section
namespace w439130.w660845
open NumberField Polynomial IntermediateField Module

abbrev w851393 := AlgebraicClosure ℚ
def ht {F : Type} [Field F] [NumberField F] (x : F) : ℝ := Height.logHeight₁ x / finrank ℚ F

def w199437 : Prop := ∀ (E : Type) [Field E] [NumberField E] (i : E →+* w851393) (ι κ : Type) [Fintype κ]
  (A : ι → κ → 𝓞 E) (b : κ → 𝓞 E) (l : ℝ), 0 ≤ l → (∀ p q, Real.log (max 1 (house (A p q : E))) ≤ l) →
    ∀ v : κ → w851393, (∀ p, ∑ q, i (A p q) * v q = 0) → ∑ q, i (b q) * v q ≠ 0 →
    ∃ w : κ → 𝓞 E, (∀ p, ∑ q, A p q * w q = 0) ∧ ∑ q, b q * w q ≠ 0 ∧
      ∀ q, Real.log (max 1 (house (w q : E))) ≤ Fintype.card κ * (l + Fintype.card κ)

def w288281 (f : MvPolynomial (Fin 2) ℤ) (z : Fin 2 → ℤ) (k : ℕ) : Prop := (∀ j, |z j| ≤ 2 ^ k) ∨
  ({w : Fin 2 → ℤ | MvPolynomial.eval w f = 0 ∧ ∀ j, (w j).sign = (z j).sign}.Infinite ∧
    ∃ w : Fin 2 → ℤ, MvPolynomial.eval w f = 0 ∧ ∀ j, (w j).sign = (z j).sign ∧ |w j| ≤ 2 ^ 2 ^ k)

structure v674092 (f : MvPolynomial (Fin 2) ℤ) {E : Type} [Field E] [NumberField E] (i : E →+* w851393) (δ e L : ℕ)
    (A : Fin 2 → E[X]) : Prop where
  deg : ∀ j, (A j).natDegree ≤ δ
  small : ∀ j k, ht ((A j).coeff k) ≤ L
  root : MvPolynomial.aeval (fun j => algebraMap w851393[X] (RatFunc w851393) ((A j).map i) / RatFunc.X ^ e) f = 0
  proper : IntermediateField.adjoin w851393
    (Set.range fun j => algebraMap w851393[X] (RatFunc w851393) ((A j).map i) / RatFunc.X ^ e) = ⊤
  high : ∃ j, e < (A j).natDegree
  low : e = 0 ∨ ∃ j, (A j).coeff 0 ≠ 0

def w533758 {E : Type} [Field E] (i : E →+* w851393) (e : ℕ) (A : Fin 2 → E[X]) (z : Fin 2 → ℤ) : Prop :=
  ∃! u : w851393, (e = 0 ∨ u ≠ 0) ∧ ∀ j, (z j : w851393) * u ^ e = ((A j).map i).eval u

def w060762 {E : Type} [Field E] [NumberField E] (e : ℕ) (A : Fin 2 → E[X]) : Prop :=
  finrank ℚ E = 2 ∧ 0 < e ∧ ∃ (σ : E ≃ₐ[ℚ] E) (ν : ℚ), σ ≠ 1 ∧ ν ≠ 0 ∧ ∀ j, (A j).natDegree ≤ 2 * e ∧
    ∀ k ≤ 2 * e, (A j).coeff (2 * e - k) * (ν : E) ^ e = σ ((A j).coeff k) * (ν : E) ^ k

def w272108 : Prop := ∀ (δ H : ℕ) (f : MvPolynomial (Fin 2) ℤ) (z : Fin 2 → ℤ), v686540 f δ H → f ≠ 0 →
  MvPolynomial.eval z f = 0 → ∃ f₁, f₁ ∣ f ∧ Irreducible (MvPolynomial.map (Int.castRingHom ℚ) f₁) ∧
    v686540 f₁ δ (H + 10 * (δ + 1) ^ 2) ∧ MvPolynomial.eval z f₁ = 0

def v935882 : Prop := ∀ (f : MvPolynomial (Fin 2) ℤ) (z : Fin 2 → ℤ),
  Irreducible (MvPolynomial.map (Int.castRingHom ℚ) f) → ¬ Irreducible (MvPolynomial.map (Int.castRingHom w851393) f) →
    MvPolynomial.eval z f = 0 → ∀ j, MvPolynomial.eval z (MvPolynomial.pderiv j f) = 0

def w892412 : Prop := ∀ (δ H : ℕ) (f : MvPolynomial (Fin 2) ℤ) (z : Fin 2 → ℤ), v686540 f δ H →
  Irreducible (MvPolynomial.map (Int.castRingHom ℚ) f) → MvPolynomial.eval z f = 0 →
    (∀ j, MvPolynomial.eval z (MvPolynomial.pderiv j f) = 0) → ∀ j, |z j| ≤ 2 ^ ((δ + 2) ^ 20 * (H + 1))

def w071360 (A B Q : w851393[X]) : Set (Option w851393) := {r | ∃ P ∈ [A, B], P ≠ 0 ∧
  match r with
  | none => Q.natDegree < P.natDegree
  | some c => P.rootMultiplicity c < Q.rootMultiplicity c}

def w116025 (f : MvPolynomial (Fin 2) ℤ) (δ L : ℕ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (i : E →+* w851393) (A B Q : E[X]), Q ≠ 0 ∧
    (∀ P ∈ [A, B, Q], P.natDegree ≤ δ ∧ ∀ k, ht (P.coeff k) ≤ L) ∧
    (w071360 (A.map i) (B.map i) (Q.map i)).encard ≤ 2 ∧
    let r := fun P : E[X] => algebraMap w851393[X] (RatFunc w851393) (P.map i) / algebraMap w851393[X] (RatFunc w851393) (Q.map i)
    MvPolynomial.aeval ![r A, r B] f = 0 ∧ IntermediateField.adjoin w851393 {r A, r B} = ⊤

def v291673 : Prop := ∀ (δ L : ℕ) (f : MvPolynomial (Fin 2) ℤ), w116025 f δ L →
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (i : E →+* w851393) (e : ℕ) (A : Fin 2 → E[X]),
      v674092 f i δ e ((δ + 2) ^ 20 * (L + 1)) A

def w913071 : Prop := ∀ (δ e L : ℕ) (f : MvPolynomial (Fin 2) ℤ) (E : Type) [Field E] [NumberField E]
  (i : E →+* w851393) (A : Fin 2 → E[X]) (z : Fin 2 → ℤ), Irreducible (MvPolynomial.map (Int.castRingHom w851393) f) →
    v674092 f i δ e L A → MvPolynomial.eval z f = 0 → (∃ j, MvPolynomial.eval z (MvPolynomial.pderiv j f) ≠ 0) →
    w533758 i e A z

def w814650 : Prop := ∀ (δ e L L' : ℕ) (f : MvPolynomial (Fin 2) ℤ) (E : Type) [Field E] [NumberField E]
  (i i' : E →+* w851393) (A A' : Fin 2 → E[X]), Irreducible (MvPolynomial.map (Int.castRingHom w851393) f) →
    v674092 f i δ e L A → v674092 f i' δ e L' A' → ∃ α β : w851393, α ≠ 0 ∧ (e ≠ 0 → β = 0) ∧
      ((∀ j, C (α ^ e) * (A' j).map i' = ((A j).map i).comp (C α * X + C β)) ∨
        (e ≠ 0 ∧ ∀ j, (A j).natDegree ≤ 2 * e ∧ (A' j).natDegree ≤ 2 * e ∧
          ∀ k ≤ 2 * e, i' ((A' j).coeff (2 * e - k)) * α ^ e = i ((A j).coeff k) * α ^ k))

def v633830 : Prop := ∀ (δ e L : ℕ) (f : MvPolynomial (Fin 2) ℤ) (E : Type) [Field E] [NumberField E]
  (i : E →+* w851393) (A : Fin 2 → E[X]), Irreducible (MvPolynomial.map (Int.castRingHom w851393) f) → v674092 f i δ e L A →
    (∃ A' : Fin 2 → ℚ[X], v674092 f (algebraMap ℚ w851393) δ e ((δ + 2) ^ 20 * (L + 1)) A') ∨
    ∃ (E' : Type) (_ : Field E') (_ : NumberField E') (i' : E' →+* w851393) (A' : Fin 2 → E'[X]),
      v674092 f i' δ e ((δ + 2) ^ 20 * (L + 1)) A' ∧ w060762 e A'
def w631774 : Prop := w814650 → v633830

def w902415 : Prop := ∀ (δ L : ℕ) (f : MvPolynomial (Fin 2) ℤ) (A : Fin 2 → ℚ[X]) (z : Fin 2 → ℤ),
  v674092 f (algebraMap ℚ w851393) δ 0 L A → w533758 (algebraMap ℚ w851393) 0 A z → w288281 f z ((δ + 2) ^ 30 * (L + 1))

def w557051 : Prop := ∀ (δ e L : ℕ) (f : MvPolynomial (Fin 2) ℤ) (A : Fin 2 → ℚ[X]) (z : Fin 2 → ℤ), 0 < e →
  v674092 f (algebraMap ℚ w851393) δ e L A → w533758 (algebraMap ℚ w851393) e A z →
    ∀ j, |z j| ≤ 2 ^ ((δ + 2) ^ 30 * (L + 1))

def w806029 (f : MvPolynomial (Fin 2) ℤ) (z : Fin 2 → ℤ) (δ k : ℕ) : Prop :=
  ∃ (D : ℤ) (M : ℕ) (c : Fin 2 → ℕ → ℤ√D) (u : ℤ√D), ¬ IsSquare D ∧ |D| ≤ 2 ^ k ∧ 0 < M ∧ M ≤ 2 ^ k ∧ u.norm ≠ 0 ∧
    |u.norm| ≤ 2 ^ k ∧ (∀ j r, |(c j r).re| ≤ 2 ^ k ∧ |(c j r).im| ≤ 2 ^ k) ∧ (∃ j r, 0 < r ∧ r ≤ δ ∧ c j r ≠ 0) ∧
    (∀ j, M * z j = (∑ r ∈ Finset.range (δ + 1), c j r * u ^ r).re) ∧
    ∀ (u' : ℤ√D) (w : Fin 2 → ℤ), u'.norm = u.norm →
      (∀ j, M * w j = (∑ r ∈ Finset.range (δ + 1), c j r * u' ^ r).re) → MvPolynomial.eval w f = 0

def w269422 : Prop := ∀ (δ e L : ℕ) (f : MvPolynomial (Fin 2) ℤ) (E : Type) [Field E] [NumberField E]
  (i : E →+* w851393) (A : Fin 2 → E[X]) (z : Fin 2 → ℤ), v674092 f i δ e L A → w060762 e A → w533758 i e A z →
    w806029 f z δ ((δ + 2) ^ 20 * (L + 1))

def w125967 : Prop := ∀ D : ℕ, ¬ IsSquare D → ∃ a b : ℕ, 0 < b ∧ a ^ 2 = D * b ^ 2 + 1 ∧ a ≤ 2 ^ (1000 * D ^ 5)

def w597838 : Prop := ∀ (δ k : ℕ) (f : MvPolynomial (Fin 2) ℤ) (z : Fin 2 → ℤ), w806029 f z δ k →
  w288281 f z ((δ + 2) ^ 10 * (k + 1))
def w800048 : Prop := w125967 → w597838

def w870039 : Prop := ∀ (δ H : ℕ) (f : MvPolynomial (Fin 2) ℤ) (z : Fin 2 → ℤ), v686540 f δ H →
  MvPolynomial.eval z f = 0 → w288281 f z (v436608 δ H)
def w934984 : Prop := ∀ (δ H : ℕ) (f : MvPolynomial (Fin 2) ℤ), v686540 f δ H →
  Irreducible (MvPolynomial.map (Int.castRingHom w851393) f) →
    (∀ z : Fin 2 → ℤ, MvPolynomial.eval z f = 0 → ∀ j, |z j| ≤ 2 ^ ((15 * (δ + 1)) ^ (45 * 10 ^ 15) * (H + 1))) ∨
    (∃ a b : ℤ, a ≠ 0 ∧ f = MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b) ∨
    w116025 f δ ((δ + 2) ^ 200 * (H + 1))
def w948294 : Prop := w934984 → w272108 → v935882 → w892412 → v291673 → w913071 → v633830 →
  w902415 → w557051 → w269422 → w597838 → w870039
def w848932 : Prop := w870039 → w376862 ∧ w406100
def w485358 : Prop := w406100 → w489765

end w439130.w660845
