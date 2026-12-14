import P.M03121

noncomputable section

namespace w439130.w559789.Field

open Classical MvPolynomial w439130.w469703 w439130.w057554 w439130.w559789.w451509 IntermediateField NumberField Height Module
open IsDedekindDomain w208215

namespace w123870

def w098652 {L : Type} [Field L] [Algebra ℂ L] (x e : L) : Prop :=
  @IsIntegral (Polynomial ℂ) L _ _ (Polynomial.aeval x).toRingHom.toAlgebra e

def w003084 (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) (B : ℕ) (e : L) : Prop :=
  ∃ P : MvPolynomial (Fin 2) ℂ, P.totalDegree ≤ B ∧ aeval ![x, y] P = Polynomial.aeval x f ^ (2 * n ^ 2) * e

def w026548 (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y e : L) : Prop :=
  w003084 n f x y (w354734 n) e ∧ ∃ r : Fin n → Polynomial ℂ, (∀ j, (r j).natDegree ≤ w354734 n) ∧
    e ^ n + ∑ j, Polynomial.aeval x (r j) * e ^ (j : ℕ) = 0

def w365865 (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y ϖ : L)
    (ε : Fin 4 → Fin 7 → L) : Prop :=
  ∃ (γ η : L) (E : Fin 4 → Fin 7 → Fin 4 → L), w026548 n f x y γ ∧ w026548 n f x y η ∧
    (∀ i a j, w026548 n f x y (E i a j)) ∧ ϖ ^ n = Polynomial.aeval x f * γ ∧
    ∑ i, ∑ a, ε i a = 1 + Polynomial.aeval x f * η ∧
    ∀ i a, a ≠ 0 → ε i a * v957874 c 1 x y i = ϖ * E i a 0 + Polynomial.aeval x f * E i a 1 ∧
      ε i a * ϖ ^ (a : ℕ) = v957874 c 1 x y i * E i a 2 + Polynomial.aeval x f ^ 7 * E i a 3

def w361960 (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y ϖ : L) (ε : Fin 4 → Fin 7 → L) :
    Prop :=
  ∃ (A U : MvPolynomial (Fin 2) ℂ) (r : Polynomial ℂ) (E : Fin 4 → Fin 7 → Fin 2 → L),
    (∀ i a j, w026548 n f x y (E i a j)) ∧ A.totalDegree ≤ w354734 n ∧ U.totalDegree ≤ w354734 n ∧
    A.totalDegree + 2 * v258725 n < v258725 n * f.natDegree ∧ r.Monic ∧ r.natDegree ≤ w354734 n ∧
    aeval ![x, y] U * aeval ![x, y] A = Polynomial.aeval x r ∧
    ∀ i a, ε i a * aeval ![x, y] A = ϖ ^ (v258725 n / v490912 a) * E i a 0 + Polynomial.aeval x f ^ v258725 n * E i a 1

def w882319 (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) :
    Prop :=
  ∃ (ϖ : L) (ε : Fin 4 → Fin 7 → L), w026548 n f x y ϖ ∧ (∀ i a, w026548 n f x y (ε i a)) ∧
    w365865 n c f x y ϖ ε ∧ w361960 n f x y ϖ ε

def w948463 (Φ : MvPolynomial (Fin 2) ℂ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) : Prop :=
  ∀ P : MvPolynomial (Fin 2) ℂ, aeval ![x, y] P = 0 → Φ ∣ P

def w763522 (n : ℕ) (Φ : MvPolynomial (Fin 2) ℂ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L]
    (x y : L) : Prop :=
  ∀ e, w098652 x e → ∃ P : MvPolynomial (Fin 2) ℂ, (∀ m ∈ P.support, m 1 < Φ.totalDegree) ∧
    aeval ![x, y] P = Polynomial.aeval x f ^ (2 * n ^ 2) * e

def v900284 (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) : Prop :=
  ∀ e, w098652 x e → ∀ m : ℕ, ∃ e' w, w098652 x e' ∧ w098652 x w ∧ e = e' + Polynomial.aeval x f ^ m * w ∧
    w003084 n f x y ((m + 2 * n ^ 2) * f.natDegree + n) e'

def w865072 (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) : Prop :=
  ∀ e, w098652 x e → ∀ (G : Polynomial ℂ) (Q : MvPolynomial (Fin 2) ℂ) (B : ℕ), G ≠ 0 → Q.totalDegree ≤ B →
    aeval ![x, y] Q = Polynomial.aeval x G * (Polynomial.aeval x f ^ (2 * n ^ 2) * e) → w003084 n f x y B e

def w835462 (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) : Prop :=
  ∀ e (D : ℕ), w098652 x e → w003084 n f x y D e → n * (D + n) ≤ w354734 n → w026548 n f x y e

def w360380 (n : ℕ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) : Prop :=
  ∀ A : MvPolynomial (Fin 2) ℂ, aeval ![x, y] A ≠ 0 → ∃ (U : MvPolynomial (Fin 2) ℂ) (r : Polynomial ℂ),
    r.Monic ∧ aeval ![x, y] U * aeval ![x, y] A = Polynomial.aeval x r ∧
    U.totalDegree ≤ 2 * n * (A.totalDegree + n) ∧ r.natDegree ≤ n * (A.totalDegree + n)

def w591434 (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x : L) (T : Finset (Valuation L Γ)) : Prop :=
  ∀ v, v ∈ T ↔ w877358 ℂ v ∧ (∃ t, w875373 (v t) = 1) ∧ v (Polynomial.aeval x f) < 1

def w539031 (c : Fin 4 → Fin 3 → ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) (T : Finset (Valuation L Γ))
    (cl : Valuation L Γ → Fin 4 × Fin 7) : Prop :=
  ∀ v ∈ T, ((cl v).2 = 0 ∨ w875373 (v (v957874 c 1 x y (cl v).1)) = (cl v).2) ∧ ∀ g : Fin 2 → L,
    (∀ j, v (g j) ≤ 1) → ∃ q : Fin 2 → ℂ, q ≠ 0 ∧ v (∑ j, q j • g j) < 1

def w698872 (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x : L) (T : Finset (Valuation L Γ)) :
    Prop :=
  ∀ u w : L, w098652 x u → w098652 x w → ∀ m : ℕ, (∀ v ∈ T, u = 0 ∨ (w ≠ 0 ∧ w875373 (v w) ≤ w875373 (v u)) ∨
    (m : ℤ) * w875373 (v (Polynomial.aeval x f)) ≤ w875373 (v u)) →
    ∃ b c, w098652 x b ∧ w098652 x c ∧ u = w * b + Polynomial.aeval x f ^ m * c

def w469005 (Φ : MvPolynomial (Fin 2) ℂ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x : L)
    (T : Finset (Valuation L Γ)) : Prop :=
  (∀ v ∈ T, ∀ e, w098652 x e → v e ≤ 1) ∧ (∀ v ∈ T, w875373 (v (Polynomial.aeval x f)) ≤ Φ.totalDegree) ∧
  ∀ (τ : Valuation L Γ → L) (m : ℕ), (∀ v ∈ T, v (τ v) ≤ 1) →
    ∃ e, w098652 x e ∧ ∀ v ∈ T, e = τ v ∨ (m : ℤ) ≤ w875373 (v (e - τ v))

def w026782 (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) (T : Finset (Valuation L Γ))
    (cl : Valuation L Γ → Fin 4 × Fin 7) : Prop :=
  ∃ A : MvPolynomial (Fin 2) ℂ, A.totalDegree + 2 * v258725 n < v258725 n * f.natDegree ∧ aeval ![x, y] A ≠ 0 ∧
    ∀ v ∈ T, ((v258725 n / v490912 (cl v).2 : ℕ) : ℤ) ≤ w875373 (v (aeval ![x, y] A))

def w448097 (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) (T : Finset (Valuation L Γ)) :
    Prop :=
  ∀ u w : L, w098652 x u → w098652 x w → ∀ m w496364 w700898 : ℕ, w003084 n f x y w496364 u → w003084 n f x y w700898 w → m ≤ v258725 n →
    w496364 + w700898 ≤ 10 ^ 5 * n ^ 6 → (∀ v ∈ T, u = 0 ∨ (w ≠ 0 ∧ w875373 (v w) ≤ w875373 (v u)) ∨
      (m : ℤ) * w875373 (v (Polynomial.aeval x f)) ≤ w875373 (v u)) →
    ∃ b c, w026548 n f x y b ∧ w026548 n f x y c ∧ u = w * b + Polynomial.aeval x f ^ m * c

def w644963 (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (T : Finset (Valuation L Γ)) (cl : Valuation L Γ → Fin 4 × Fin 7) (ϖ : L) (ε : Fin 4 → Fin 7 → L) : Prop :=
  w098652 x ϖ ∧ w003084 n f x y (30 * n ^ 4) ϖ ∧ w026548 n f x y ϖ ∧
  (∀ i a, w098652 x (ε i a) ∧ w003084 n f x y (1600 * n ^ 4) (ε i a) ∧ w026548 n f x y (ε i a)) ∧
  ∀ v ∈ T, w875373 (v ϖ) = 1 ∧ ∀ i a, (cl v = (i, a) → ε i a = 1 ∨ (v258725 n : ℤ) ≤ w875373 (v (ε i a - 1))) ∧
    (cl v ≠ (i, a) → ε i a = 0 ∨ (v258725 n : ℤ) ≤ w875373 (v (ε i a)))

theorem w969858 (m : Fin 2 →₀ ℕ) : (m.sum fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

theorem w684711 {R L : Type} [CommRing R] [Field L] [Algebra R L] (x y : L)
    (Q : MvPolynomial (Fin 2) R) :
    aeval ![x, y] Q = ∑ s ∈ Q.support, algebraMap R L (Q.coeff s) * (x ^ (s 0) * y ^ (s 1)) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  simp [Fin.prod_univ_two]

theorem w079414 {R : Type} [CommSemiring R] (Q : MvPolynomial (Fin 2) R)
    (s : Fin 2 →₀ ℕ) (hs : s ∈ Q.support) : s 0 + s 1 ≤ Q.totalDegree := by
  have := MvPolynomial.le_totalDegree hs
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this

theorem w496061 {R : Type} [CommRing R] [IsDedekindDomain R] {u w g : R} (hu : u ≠ 0)
    (hg : g ≠ 0) (h : ∀ P : IsDedekindDomain.HeightOneSpectrum R, g ∈ P.asIdeal →
      (w ≠ 0 ∧ multiplicity P.asIdeal (Ideal.span {w}) ≤ multiplicity P.asIdeal (Ideal.span {u})) ∨
      multiplicity P.asIdeal (Ideal.span {g}) ≤ multiplicity P.asIdeal (Ideal.span {u})) :
    ∃ b c, u = w * b + g * c := by
  have hgs : Ideal.span {g} ≠ ⊥ := by simpa using hg
  have hus : Ideal.span {u} ≠ ⊥ := by simpa using hu
  have hI : Ideal.span {w} ⊔ Ideal.span {g} ≠ ⊥ := ne_bot_of_le_ne_bot hgs le_sup_right
  have hdvd : Ideal.span {w} ⊔ Ideal.span {g} ∣ Ideal.span {u} := by
    rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hI hus,
      Multiset.le_iff_count]
    intro K
    by_cases hK : K ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {w} ⊔ Ideal.span {g})
    · have hpr : Prime K := UniqueFactorizationMonoid.prime_of_normalized_factor K hK
      have w068509 : K ≠ ⊥ := hpr.ne_zero
      let P : IsDedekindDomain.HeightOneSpectrum R := ⟨K, Ideal.isPrime_of_prime hpr, w068509⟩
      change Multiset.count P.asIdeal _ ≤ Multiset.count P.asIdeal _
      rw [P.count_normalizedFactors_eq_multiplicity hI,
        P.count_normalizedFactors_eq_multiplicity hus]
      have w882498 := P.multiplicity_le_of_ideal_ge
        (le_sup_right : Ideal.span {g} ≤ Ideal.span {w} ⊔ Ideal.span {g}) hgs
      by_cases w220496 : g ∈ P.asIdeal
      · rcases h P w220496 with ⟨hw, hwu⟩ | hgu
        · have hws : Ideal.span {w} ≠ ⊥ := by simpa using hw
          exact (P.multiplicity_le_of_ideal_ge
            (le_sup_left : Ideal.span {w} ≤ Ideal.span {w} ⊔ Ideal.span {g}) hws).trans hwu
        · exact w882498.trans hgu
      · have h0 : multiplicity P.asIdeal (Ideal.span {g}) = 0 := by
          refine multiplicity_eq_zero_of_not_dvd ?_
          rw [Ideal.dvd_span_singleton]
          exact w220496
        omega
    · rw [Multiset.count_eq_zero.mpr hK]
      exact Nat.zero_le _
  have hmem : u ∈ Ideal.span {w} ⊔ Ideal.span {g} :=
    Ideal.le_of_dvd hdvd (Ideal.mem_span_singleton_self u)
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  exact ⟨b, c, by rw [← hyz]; ring⟩

def w771032 : ℤ →+ ℝ ×ₗ ℤ where
  toFun k := toLex (0, k)
  map_zero' := rfl
  map_add' a b := by
    rw [← toLex_add, Prod.mk_add_mk, add_zero]

def w337256 : WithZero (Multiplicative ℤ) →*₀ Γ :=
  WithZero.map' (AddMonoidHom.toMultiplicative w771032)

theorem w793008 (k : ℤ) :
    w337256 (WithZero.exp k) =
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) :=
  rfl

theorem w378588 (k : ℤ) : w875373 (w337256 (WithZero.exp k)) = -k ∧
    w553964 (w337256 (WithZero.exp k)) = 0 := by
  rw [w793008]
  constructor
  · simp only [w875373, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
    rfl
  · simp only [w553964, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
    rfl

theorem w184253 : Monotone w337256 := by
  intro a b hab
  rcases eq_or_ne a 0 with rfl | ha
  · rw [map_zero]
    exact zero_le
  have hb : b ≠ 0 := by
    rintro rfl
    exact ha (le_antisymm hab zero_le)
  rw [← WithZero.exp_log ha, ← WithZero.exp_log hb] at hab ⊢
  rw [WithZero.exp_le_exp] at hab
  rw [w793008, w793008, WithZero.coe_le_coe, Multiplicative.ofAdd_le,
    Prod.Lex.toLex_le_toLex]
  exact Or.inr ⟨rfl, hab⟩

theorem w334984 {a : WithZero (Multiplicative ℤ)} (ha : a < 1) : w337256 a < 1 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [map_zero]
    exact zero_lt_one
  rw [← WithZero.exp_log ha0] at ha ⊢
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at ha
  rw [← map_one w337256, ← WithZero.exp_zero, w793008, w793008,
    WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
  exact Or.inr ⟨rfl, ha⟩

def w236138 {R : Type} (L : Type) [CommRing R] [IsDedekindDomain R] [Field L] [Algebra R L]
    [IsFractionRing R L] (P : IsDedekindDomain.HeightOneSpectrum R) : Valuation L Γ :=
  (P.valuation L).map w337256 w184253

theorem w533778 {R L : Type} [CommRing R] [IsDedekindDomain R] [Field L] [Algebra R L]
    [IsFractionRing R L] (P : IsDedekindDomain.HeightOneSpectrum R) :
    (∀ g, w553964 (w236138 L P g) = 0) ∧ (∃ t, w875373 (w236138 L P t) = 1) ∧
    (∀ r : R, r ≠ 0 →
      w875373 (w236138 L P (algebraMap R L r)) = multiplicity P.asIdeal (Ideal.span {r})) ∧
    (∀ r : R, r ∈ P.asIdeal → w236138 L P (algebraMap R L r) < 1) ∧
    (∀ r : R, w236138 L P (algebraMap R L r) ≤ 1) := by
  refine ⟨fun g => ?_, ?_, fun r hr => ?_, fun r hr => ?_, fun r => ?_⟩
  · rw [w236138, Valuation.map_apply]
    rcases eq_or_ne (P.valuation L g) 0 with h | h
    · rw [h, map_zero]
      simp [w553964]
    · rw [← WithZero.exp_log h]
      exact (w378588 _).2
  · obtain ⟨π, hπ⟩ := P.valuation_exists_uniformizer L
    refine ⟨π, ?_⟩
    rw [w236138, Valuation.map_apply, hπ, (w378588 _).1]
    rfl
  · rw [w236138, Valuation.map_apply, P.valuation_of_algebraMap,
      P.intValuation_eq_exp_neg_multiplicity hr, (w378588 _).1, neg_neg]
  · rw [w236138, Valuation.map_apply]
    exact w334984 ((P.valuation_lt_one_iff_mem (K := L) r).mpr hr)
  · rw [w236138, Valuation.map_apply, ← map_one w337256]
    exact w184253 (P.valuation_le_one (K := L) r)

theorem w463318 (r : ℝ) (k : ℤ) :
    w875373 ((Multiplicative.ofAdd (toLex (r, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -k := by
  unfold w875373
  rw [dite_cond_eq_false (eq_false WithZero.coe_ne_zero), WithZero.unzero_coe]
  simp

theorem w102976 (a b : ℤ) :
    ((Multiplicative.ofAdd (toLex ((0 : ℝ), a)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ≤
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), b)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ↔ a ≤ b := by
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  simp

theorem w941312 (a b : ℤ) :
    ((Multiplicative.ofAdd (toLex ((0 : ℝ), a)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) <
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), b)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ↔ a < b := by
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
  simp

theorem w648220 (a b : ℤ) :
    ((Multiplicative.ofAdd (toLex ((0 : ℝ), a)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) *
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), b)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) =
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), a + b)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  rw [← WithZero.coe_mul, ← ofAdd_add, ← toLex_add]
  simp

theorem w020660 :
    (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  rw [← WithZero.coe_one]
  rfl

theorem w628947 (γ : Γ) (h0 : γ ≠ 0) (hl : w553964 γ = 0) :
    γ = ((Multiplicative.ofAdd (toLex ((0 : ℝ), -w875373 γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨⟨r, k⟩, rfl⟩ : ∃ q : ℝ × ℤ, u = Multiplicative.ofAdd (toLex q) :=
    ⟨ofLex (Multiplicative.toAdd u), by simp⟩
  have hr : r = 0 := by
    unfold w553964 at hl
    rw [dite_cond_eq_false (eq_false WithZero.coe_ne_zero), WithZero.unzero_coe] at hl
    simpa using hl
  subst hr
  rw [w463318]
  simp

theorem w207010 {L : Type} [Field L] {v : Valuation L Γ} (w573381 : ∀ g, w553964 (v g) = 0) (g : L)
    (hg : g ≠ 0) : ∃ k : ℤ, v g =
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), -k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ∧ w875373 (v g) = k :=
  ⟨w875373 (v g), w628947 (v g) ((Valuation.ne_zero_iff v).mpr hg) (w573381 g), rfl⟩

theorem w587178 {L : Type} [Field L] {v : Valuation L Γ} (w573381 : ∀ g, w553964 (v g) = 0) (g : L)
    (M : ℤ) : (g = 0 ∨ M ≤ w875373 (v g)) ↔
      v g ≤ ((Multiplicative.ofAdd (toLex ((0 : ℝ), -M)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  by_cases hg : g = 0
  · subst hg
    simp
  · obtain ⟨k, hk, hk'⟩ := w207010 w573381 g hg
    rw [hk', hk, w102976]
    simp only [hg, false_or]
    omega

theorem w025021 {L : Type} [Field L] {v : Valuation L Γ} (w573381 : ∀ g, w553964 (v g) = 0) :
    (∀ g : L, g ≠ 0 →
      v g = ((Multiplicative.ofAdd (toLex ((0 : ℝ), -w875373 (v g))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)) ∧
    (∀ g h : L, g ≠ 0 → h ≠ 0 → w875373 (v (g * h)) = w875373 (v g) + w875373 (v h)) ∧
    (∀ g : L, g ≠ 0 → w875373 (v g⁻¹) = -w875373 (v g)) ∧
    (∀ g : L, g ≠ 0 → (v g ≤ 1 ↔ 0 ≤ w875373 (v g))) ∧
    (∀ g : L, g ≠ 0 → (v g < 1 ↔ 0 < w875373 (v g))) ∧
    (∀ g : L, g ≠ 0 → (v g = 1 ↔ w875373 (v g) = 0)) ∧
    (∀ g h : L, g ≠ 0 → h ≠ 0 → (v g ≤ v h ↔ w875373 (v h) ≤ w875373 (v g))) ∧
    (∀ (M : ℤ) (g h : L), (g = 0 ∨ M ≤ w875373 (v g)) → (h = 0 ∨ M ≤ w875373 (v h)) →
      g + h = 0 ∨ M ≤ w875373 (v (g + h))) ∧
    ∀ {ι : Type} (S : Finset ι) (g : ι → L) (M : ℤ), (∀ i ∈ S, g i = 0 ∨ M ≤ w875373 (v (g i))) →
      ∑ i ∈ S, g i = 0 ∨ M ≤ w875373 (v (∑ i ∈ S, g i)) := by
  refine ⟨fun g hg => w628947 (v g) ((Valuation.ne_zero_iff v).mpr hg) (w573381 g), ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro g h hg hh
    obtain ⟨k, hk, hk'⟩ := w207010 w573381 g hg
    obtain ⟨l, hl, hl'⟩ := w207010 w573381 h hh
    rw [hk', hl', map_mul, hk, hl, w648220, w463318]
    ring
  · intro g hg
    obtain ⟨k, hk, hk'⟩ := w207010 w573381 g hg
    obtain ⟨l, hl, hl'⟩ := w207010 w573381 g⁻¹ (inv_ne_zero hg)
    have h1 : v (g⁻¹ * g) = 1 := by rw [inv_mul_cancel₀ hg, map_one]
    rw [map_mul, hl, hk, w648220, w020660, WithZero.coe_inj,
      Multiplicative.ofAdd.injective.eq_iff, toLex_inj] at h1
    simp only [Prod.mk.injEq, true_and] at h1
    rw [hk', hl']
    omega
  · intro g hg
    obtain ⟨k, hk, hk'⟩ := w207010 w573381 g hg
    rw [hk', hk, w020660, w102976]
    omega
  · intro g hg
    obtain ⟨k, hk, hk'⟩ := w207010 w573381 g hg
    rw [hk', hk, w020660, w941312]
    omega
  · intro g hg
    obtain ⟨k, hk, hk'⟩ := w207010 w573381 g hg
    rw [hk', hk, w020660, WithZero.coe_inj, Multiplicative.ofAdd.injective.eq_iff, toLex_inj]
    simp only [Prod.mk.injEq, true_and]
    omega
  · intro g h hg hh
    obtain ⟨k, hk, hk'⟩ := w207010 w573381 g hg
    obtain ⟨l, hl, hl'⟩ := w207010 w573381 h hh
    rw [hk', hl', hk, hl, w102976]
    omega
  · intro M g h hg hh
    exact (w587178 w573381 _ M).2
      (v.map_add_le ((w587178 w573381 g M).1 hg) ((w587178 w573381 h M).1 hh))
  · intro ι S g M hS
    exact (w587178 w573381 _ M).2
      (v.map_sum_le fun i hi => (w587178 w573381 (g i) M).1 (hS i hi))

theorem w753764 {L : Type} [Field L] (v : Valuation L Γ) (g : Polynomial L) (z : L)
    (hc : ∀ i, v (g.coeff i) ≤ 1) (hl : v g.leadingCoeff = 1) (hz : 1 < v z) :
    v (g.eval z) = v z ^ g.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ]
  have hlead : v (g.coeff g.natDegree * z ^ g.natDegree) = v z ^ g.natDegree := by
    rw [map_mul, map_pow, Polynomial.coeff_natDegree, hl, one_mul]
  rw [← hlead]
  apply Valuation.map_add_eq_of_lt_right
  rw [hlead]
  apply v.map_sum_lt (pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hz)))
  intro i hi
  rw [Finset.mem_range] at hi
  rw [map_mul, map_pow]
  calc v (g.coeff i) * v z ^ i ≤ v z ^ i := mul_le_of_le_one_left' (hc i)
    _ < v z ^ g.natDegree := pow_lt_pow_right₀ hz hi

theorem w646587 : w875373 (0 : Γ) = 0 := by
  simp [w875373]

theorem w268445 {L : Type} [Field L] {v : Valuation L Γ} (w573381 : ∀ g, w553964 (v g) = 0)
    {t : L} (w846707 : t ≠ 0) (j : ℕ) : w875373 (v (t ^ j)) = (j : ℤ) * w875373 (v t) := by
  obtain ⟨-, hA2, -⟩ := w025021 w573381
  induction j with
  | zero =>
    have h1 := hA2 1 1 one_ne_zero one_ne_zero
    rw [mul_one] at h1
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    linarith
  | succ j ih =>
    rw [pow_succ, hA2 _ _ (pow_ne_zero _ w846707) w846707, ih]
    push_cast
    ring

theorem w842090 {R : Type} [CommRing R] (P : MvPolynomial (Fin 2) ℤ) (D : ℕ) (u : R)
    (hP : ∀ m ∈ P.support, m 0 + m 1 ≤ D) :
    (aeval ![Polynomial.C u, Polynomial.X] P).natDegree ≤ D ∧
      (aeval ![Polynomial.C u, Polynomial.X] P).coeff D = (P.coeff (Finsupp.single 1 D) : R) := by
  have hsum : aeval ![Polynomial.C u, Polynomial.X] P = ∑ m ∈ P.support,
      Polynomial.C ((P.coeff m : R) * u ^ (m 0)) * Polynomial.X ^ (m 1) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]
    simp [Polynomial.C_mul, Polynomial.C_pow, mul_assoc]
  refine ⟨?_, ?_⟩
  · rw [hsum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := hP m hm; omega)
  · rw [hsum, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single (Finsupp.single 1 D)]
    · simp
    · intro m hm w713276
      rw [if_neg]
      intro hD
      have h0 : m 0 = 0 := by have := hP m hm; omega
      apply w713276
      ext i
      fin_cases i <;> simp [h0, hD]
    · intro hm
      rw [MvPolynomial.notMem_support_iff] at hm
      simp [hm]

theorem w592530 {K E : Type} [Field K] [Field E] [Algebra K E] (x' : K) (y : E)
    (P : MvPolynomial (Fin 2) ℤ) :
    Polynomial.aeval y (aeval ![Polynomial.C x', Polynomial.X] P) =
      aeval ![algebraMap K E x', y] P := by
  rw [show Polynomial.aeval y (aeval ![Polynomial.C x', Polynomial.X] P) =
    ((Polynomial.aeval y).restrictScalars ℤ) (aeval ![Polynomial.C x', Polynomial.X] P) from rfl,
    MvPolynomial.comp_aeval_apply]
  refine congrArg (fun g : Fin 2 → E => aeval g P) (funext fun i => ?_)
  fin_cases i <;> simp

theorem w519022 {L : Type} [Field L] {v : Valuation L Γ} (w573381 : ∀ g, w553964 (v g) = 0)
    (g : L) (hg : g ≠ 0) (n : ℕ) : w875373 (v (g ^ n)) = n * w875373 (v g) := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    exact ((w025021 w573381).2.2.2.2.2.1 1 one_ne_zero).1 (map_one v)
  | succ n ih =>
    rw [pow_succ, (w025021 w573381).2.1 _ _ (pow_ne_zero n hg) hg, ih]
    push_cast
    ring

theorem w732558 {L : Type} [Field L] {v v' : Valuation L Γ} (w573381 : ∀ g, w553964 (v g) = 0)
    (hv' : ∀ g, w553964 (v' g) = 0) (h : ∀ g, v g ≤ 1 → v' g ≤ 1) (g k : L) (hg : g ≠ 0) (hk : k ≠ 0)
    (hle : w875373 (v k) ≤ w875373 (v g)) : w875373 (v' k) ≤ w875373 (v' g) := by
  obtain ⟨-, m1, w674330, l1, -⟩ := w025021 w573381
  obtain ⟨-, w066881, w399631, w079641, -⟩ := w025021 hv'
  have hk' : k⁻¹ ≠ 0 := inv_ne_zero hk
  have hgk : g * k⁻¹ ≠ 0 := mul_ne_zero hg hk'
  have h1 : v (g * k⁻¹) ≤ 1 := by
    rw [l1 _ hgk, m1 _ _ hg hk', w674330 _ hk]
    omega
  have h2 := (w079641 _ hgk).1 (h _ h1)
  rw [w066881 _ _ hg hk', w399631 _ hk] at h2
  omega

theorem w015917 {L : Type} [Field L] {v v' : Valuation L Γ} (w573381 : ∀ g, w553964 (v g) = 0)
    (hv' : ∀ g, w553964 (v' g) = 0) (ht : ∃ t, w875373 (v t) = 1) (ht' : ∃ t, w875373 (v' t) = 1) (w713276 : v ≠ v') :
    ∃ g, v g ≤ 1 ∧ 1 < v' g := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t, ht⟩ := ht
  obtain ⟨t', ht'⟩ := ht'
  have w846707 : t ≠ 0 := by
    rintro rfl
    simp [w875373] at ht
  have w842969 : t' ≠ 0 := by
    rintro rfl
    simp [w875373] at ht'
  obtain ⟨e1, -, w674330, l1, -⟩ := w025021 w573381
  obtain ⟨e2, -, w399631, w079641, -⟩ := w025021 hv'
  have hk : 0 ≤ w875373 (v' t) := (w079641 t w846707).1 (hcon t ((l1 t w846707).2 (by omega)))
  have pos : ∀ g : L, g ≠ 0 → ∀ n : ℕ, w875373 (v g) = n → w875373 (v' g) = n * w875373 (v' t) := by
    intro g hg n hn
    have hp := pow_ne_zero n w846707
    have q : w875373 (v (t ^ n)) = n := by rw [w519022 w573381 t w846707, ht, mul_one]
    have a1 := w732558 w573381 hv' hcon g (t ^ n) hg hp (le_of_eq (q.trans hn.symm))
    have a2 := w732558 w573381 hv' hcon (t ^ n) g hp hg (le_of_eq (hn.trans q.symm))
    rw [w519022 hv' t w846707] at a1 a2
    exact le_antisymm a2 a1
  have key : ∀ g : L, g ≠ 0 → w875373 (v' g) = w875373 (v' t) * w875373 (v g) := by
    intro g hg
    obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg (w875373 (v g))
    · rw [pos g hg n hn, hn]
      ring
    · have hi := pos g⁻¹ (inv_ne_zero hg) n (by rw [w674330 g hg, hn, neg_neg])
      rw [w399631 g hg] at hi
      rw [hn]
      linear_combination (-1 : ℤ) * hi
  have w578897 : w875373 (v' t) = 1 := by
    have := key t' w842969
    rw [ht'] at this
    exact Int.eq_one_of_mul_eq_one_right hk this.symm
  apply w713276
  apply Valuation.ext
  intro g
  by_cases hg : g = 0
  · simp [hg]
  · have e : w875373 (v' g) = w875373 (v g) := by rw [key g hg, w578897, one_mul]
    rw [e1 g hg, e2 g hg, e]

theorem w643745 {L : Type} [Field L] {u : Valuation L Γ} (hu : ∀ g, w553964 (u g) = 0)
    {z : L} (hz : z ≠ 0) (m : ℕ) : w875373 (u (z ^ m)) = m * w875373 (u z) := by
  induction m with
  | zero =>
    simpa using ((w025021 hu).2.2.2.2.2.1 1 one_ne_zero).1 (map_one u)
  | succ k ih =>
    rw [pow_succ, (w025021 hu).2.1 _ _ (pow_ne_zero _ hz) hz, ih]
    push_cast; ring

theorem w785718 {L : Type} [Field L] {v : Valuation L Γ} (w573381 : ∀ g, w553964 (v g) = 0)
    {g : L} (hg : g ≠ 0) (k : ℕ) : w875373 (v (g ^ k)) = k * w875373 (v g) := by
  have w234091 := w025021 w573381
  induction k with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    exact (w234091.2.2.2.2.2.1 1 one_ne_zero).1 (map_one v)
  | succ k ih =>
    rw [pow_succ, w234091.2.1 _ _ (pow_ne_zero _ hg) hg, ih]
    push_cast
    ring

theorem w171625 {L : Type} [Field L] {v : Valuation L Γ} (w573381 : ∀ g, w553964 (v g) = 0)
    {g : L} (hg : g ≠ 0) (k : ℕ) : w875373 (v (g ^ k)) = k * w875373 (v g) := by
  obtain ⟨-, hmul, -⟩ := w025021 w573381
  induction k with
  | zero =>
    have h := hmul 1 1 one_ne_zero one_ne_zero
    rw [mul_one] at h
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    omega
  | succ k ih =>
    rw [pow_succ, hmul _ _ (pow_ne_zero _ hg) hg, ih]
    push_cast
    ring

theorem w374021 {L : Type} [Field L] {v : Valuation L Γ} (w573381 : ∀ g, w553964 (v g) = 0)
    {g h : L} (hg : g ≠ 0) (hh : h ≠ 0) : w875373 (v (g / h)) = w875373 (v g) - w875373 (v h) := by
  obtain ⟨-, hmul, hinv, -⟩ := w025021 w573381
  rw [div_eq_mul_inv, hmul _ _ hg (inv_ne_zero hh), hinv _ hh]
  ring

def w131318 (a : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex ((0 : ℝ), a)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem w317554 {a b : ℤ} : w131318 a ≤ w131318 b ↔ a ≤ b := by
  simp [w131318, Prod.Lex.toLex_le_toLex]

theorem w451467 {a b : ℤ} : w131318 a < w131318 b ↔ a < b := by
  simp [w131318, Prod.Lex.toLex_lt_toLex]

theorem w739442 (a b : ℤ) : w131318 a * w131318 b = w131318 (a + b) := by
  simp only [w131318, ← WithZero.coe_mul, ← ofAdd_add]
  rw [show toLex ((0 : ℝ), a) + toLex ((0 : ℝ), b) = toLex ((0 : ℝ) + 0, a + b) from rfl, add_zero]

theorem w029776 : w131318 0 = 1 := rfl

theorem w697165 {γ : Γ} (h0 : γ ≠ 0) (hl : w553964 γ = 0) : γ = w131318 (-w875373 γ) := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [w553964, w875373, WithZero.coe_ne_zero, not_false_eq_true, dite_eq_right,
    WithZero.unzero_coe] at hl ⊢
  simp only [neg_neg, w131318]
  congr 1
  have hu : u = Multiplicative.ofAdd
      (toLex ((ofLex (Multiplicative.toAdd u)).1, (ofLex (Multiplicative.toAdd u)).2)) := rfl
  conv_lhs => rw [hu]
  rw [hl]

theorem w781159 {L : Type} [Field L] {v : Valuation L Γ}
    {t : L} (ht : w875373 (v t) = 1) : t ≠ 0 := by
  rintro rfl
  simp [w875373] at ht

theorem w699640 {L : Type} [Field L] {v : Valuation L Γ} {z : L} (hz : 1 < v z) {ι : Type}
    (s : Finset ι) (b : ι → L) (k : ι → ℕ) (i0 : ι) (w802658 : i0 ∈ s) (w055743 : v (b i0) = 1)
    (hb : ∀ i ∈ s, i ≠ i0 → k i < k i0 ∧ v (b i) ≤ 1) :
    v (∑ i ∈ s, b i * z ^ k i) = v z ^ k i0 := by
  rw [← Finset.add_sum_erase s _ w802658]
  have hlead : v (b i0 * z ^ k i0) = v z ^ k i0 := by rw [map_mul, w055743, one_mul, map_pow]
  rw [v.map_add_eq_of_lt_left, hlead]
  rw [hlead]
  apply v.map_sum_lt' (pow_pos (zero_lt_one.trans hz) _)
  intro i hi
  obtain ⟨hk, w521748⟩ := hb i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
  rw [map_mul, map_pow]
  calc v (b i) * v z ^ k i ≤ 1 * v z ^ k i := by gcongr
    _ = v z ^ k i := one_mul _
    _ < v z ^ k i0 := pow_lt_pow_right₀ hz hk

theorem w255104 (n : ℕ) (a : Fin 7) : v258725 n / v490912 a = 84 / v490912 a * (n ^ 2 + n + 1) := by
  unfold v258725
  generalize n ^ 2 + n + 1 = R
  fin_cases a <;> simp [v490912] <;> omega

theorem w997995 {R S de F n : ℕ} (hR : R = n ^ 2 + n + 1) (hde : de ≤ n) (h1 : 0 < de)
    (hs : S + 168 * de < 84 * de * F) :
    R * S < (84 * R * F - 2 * (84 * R) - 1 + 2 - de) * de ∧
      84 * R * F - 2 * (84 * R) - 1 + 2 * (84 * R) < 84 * R * F ∧ 3 ≤ F := by
  have hF : 3 ≤ F := by
    by_contra h
    push Not at h
    have : 84 * de * F ≤ 84 * de * 2 := Nat.mul_le_mul_left _ (by omega)
    omega
  obtain ⟨G, rfl⟩ : ∃ G, F = G + 3 := ⟨F - 3, by omega⟩
  have e0 : 84 * R * (G + 3) = 84 * (R * G) + 252 * R := by ring
  have e1 : 84 * de * (G + 3) = 84 * (de * G) + 252 * de := by ring
  rw [e1] at hs
  rw [e0]
  have hR1 : n ≤ R := by rw [hR]; omega
  have w181426 : de * de < R + de := by
    have : de * de ≤ n * n := Nat.mul_le_mul hde hde
    rw [hR]
    nlinarith
  refine ⟨?_, by omega, by omega⟩
  have e2 : 84 * (R * G) + 252 * R - 2 * (84 * R) - 1 + 2 - de =
      84 * (R * G) + 84 * R + 1 - de := by
    omega
  rw [e2]
  have w484462 : de ≤ 84 * (R * G) + 84 * R + 1 := by omega
  zify [w484462]
  have hS : (S : ℤ) + 1 ≤ 84 * (de * G) + 84 * de := by
    exact_mod_cast (by omega : S + 1 ≤ 84 * (de * G) + 84 * de)
  have w498591 : (de : ℤ) * de < R + de := by exact_mod_cast w181426
  nlinarith [mul_le_mul_of_nonneg_left hS (by positivity : (0 : ℤ) ≤ R)]

theorem w617291 {n d m w496364 w700898 : ℕ} (hd : d ≤ 6 * n ^ 2) (hm : m ≤ v258725 n)
    (hB : w496364 + w700898 ≤ 10 ^ 5 * n ^ 6) :
    n * (2 * n ^ 2 * d + w496364 + w700898 + ((m + 2 * n ^ 2) * d + n) + n) ≤ w354734 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  unfold w354734
  unfold v258725 at hm
  have w424745 : m * d ≤ (84 * (n ^ 2 + n + 1)) * (6 * n ^ 2) := Nat.mul_le_mul hm hd
  have w453312 : n ^ 2 * d ≤ n ^ 2 * (6 * n ^ 2) := Nat.mul_le_mul_left _ hd
  have p1 : n ≤ n ^ 6 := by
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ 6 := Nat.pow_le_pow_right hn (by norm_num)
  have p2 : n ^ 2 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by norm_num)
  have w042049 : n ^ 3 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by norm_num)
  have w182631 : n ^ 4 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by norm_num)
  have w660186 : 2 * n ^ 2 * d + w496364 + w700898 + ((m + 2 * n ^ 2) * d + n) + n ≤ 101600 * n ^ 6 := by
    nlinarith
  calc n * (2 * n ^ 2 * d + w496364 + w700898 + ((m + 2 * n ^ 2) * d + n) + n)
      ≤ n * (101600 * n ^ 6) := Nat.mul_le_mul_left _ w660186
    _ ≤ (9 * n) ^ 7 := by ring_nf; nlinarith [Nat.zero_le (n ^ 7)]

theorem w474051 (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) : w875373 (a * b) = w875373 a + w875373 b := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [w875373, ← WithZero.coe_mul, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe,
    toAdd_mul, ofLex_add, Prod.snd_add, neg_add]

theorem w945038 (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) (hl : w553964 a = w553964 b) :
    a ≤ b ↔ w875373 b ≤ w875373 a := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [w553964, w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff, hl]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact absurd h (lt_irrefl _)
    · omega
  · intro h
    exact Or.inr ⟨rfl, by omega⟩

theorem w662000 {L : Type} [Field L] {v : Valuation L Γ} (w573381 : ∀ g, w553964 (v g) = 0) {g h : L}
    (hg : g ≠ 0) (hh : h ≠ 0) : v g ≤ v h ↔ w875373 (v h) ≤ w875373 (v g) :=
  w945038 _ _ ((Valuation.ne_zero_iff v).2 hg) ((Valuation.ne_zero_iff v).2 hh)
    ((w573381 g).trans (w573381 h).symm)

theorem w198155 {L : Type} [Field L] {v : Valuation L Γ} (w573381 : ∀ g, w553964 (v g) = 0) {g h : L}
    {k : ℤ} (hg : g = 0 ∨ k ≤ w875373 (v g)) (hh : h = 0 ∨ k ≤ w875373 (v h)) :
    g + h = 0 ∨ k ≤ w875373 (v (g + h)) := by
  by_cases hg0 : g = 0
  · subst hg0
    simpa using hh
  by_cases w767044 : h = 0
  · subst w767044
    simpa using hg
  by_cases hs : g + h = 0
  · exact Or.inl hs
  right
  have hg' := hg.resolve_left hg0
  have hh' := hh.resolve_left w767044
  rcases le_max_iff.1 (v.map_add g h) with hm | hm
  · exact hg'.trans ((w662000 w573381 hs hg0).1 hm)
  · exact hh'.trans ((w662000 w573381 hs w767044).1 hm)

theorem w409194 {L : Type} [Field L] {v : Valuation L Γ} (w573381 : ∀ g, w553964 (v g) = 0)
    (h1 : w875373 (v 1) = 0) {F e e' w τ : L} {k : ℕ} (hF : v F < 1) (hw : v w ≤ 1)
    (he : e = e' + F ^ k * w) (ha : e = τ ∨ (k : ℤ) ≤ w875373 (v (e - τ))) :
    e' = τ ∨ (k : ℤ) ≤ w875373 (v (e' - τ)) := by
  have hk : F ^ k * w = 0 ∨ (k : ℤ) ≤ w875373 (v (F ^ k * w)) := by
    by_cases h0 : F ^ k * w = 0
    · exact Or.inl h0
    right
    have w612022 : F ^ k ≠ 0 := left_ne_zero_of_mul h0
    have hw0 : w ≠ 0 := right_ne_zero_of_mul h0
    rw [map_mul,
      w474051 _ _ ((Valuation.ne_zero_iff v).2 w612022) ((Valuation.ne_zero_iff v).2 hw0)]
    have hw' : 0 ≤ w875373 (v w) := by
      have := (w662000 w573381 hw0 one_ne_zero).1 (hw.trans_eq (map_one v).symm)
      rwa [h1] at this
    have w462571 : ∀ j : ℕ, F ^ j ≠ 0 → (j : ℤ) ≤ w875373 (v (F ^ j)) := by
      intro j
      induction j with
      | zero => intro _; rw [pow_zero, h1]; simp
      | succ j ih =>
        intro hj
        have hF0 : F ≠ 0 := fun h => hj (by simp [h])
        have hj' : F ^ j ≠ 0 := pow_ne_zero _ hF0
        rw [pow_succ, map_mul,
          w474051 _ _ ((Valuation.ne_zero_iff v).2 hj') ((Valuation.ne_zero_iff v).2 hF0)]
        have w203289 : 1 ≤ w875373 (v F) := by
          by_contra hc
          have : v 1 ≤ v F := (w662000 w573381 one_ne_zero hF0).2 (by rw [h1]; omega)
          rw [map_one] at this
          exact absurd hF (not_lt.2 this)
        push_cast
        linarith [ih hj']
    linarith [w462571 k w612022]
  have hsub : e' - τ = (e - τ) + -(F ^ k * w) := by rw [he]; ring
  have hg : e - τ = 0 ∨ (k : ℤ) ≤ w875373 (v (e - τ)) := by
    rcases ha with h | h
    · left; rw [h, sub_self]
    · right; exact h
  have hh : -(F ^ k * w) = 0 ∨ (k : ℤ) ≤ w875373 (v (-(F ^ k * w))) := by
    rcases hk with h | h
    · left; rw [h, neg_zero]
    · right; rwa [Valuation.map_neg]
  rcases w198155 w573381 hg hh with h | h
  · left
    rw [← hsub] at h
    exact sub_eq_zero.1 h
  · right
    rwa [← hsub] at h

theorem w134838 {n d : ℕ} (hd : d ≤ 6 * n ^ 2) : (2 + 2 * n ^ 2) * d + n ≤ 30 * n ^ 4 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hd
    simp [hd]
  have h1 : n ≤ n ^ 4 := by
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  have h2 : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  calc (2 + 2 * n ^ 2) * d + n ≤ (2 + 2 * n ^ 2) * (6 * n ^ 2) + n := by gcongr
    _ ≤ 30 * n ^ 4 := by nlinarith

theorem w323985 {n d : ℕ} (hd : d ≤ 6 * n ^ 2) :
    (v258725 n + 2 * n ^ 2) * d + n ≤ 1600 * n ^ 4 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hd
    simp [hd]
  have h1 : n ≤ n ^ 4 := by
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  have h2 : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  have h3 : n ^ 3 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  calc (v258725 n + 2 * n ^ 2) * d + n ≤ (v258725 n + 2 * n ^ 2) * (6 * n ^ 2) + n := by gcongr
    _ ≤ 1600 * n ^ 4 := by unfold v258725; nlinarith

theorem w354729 {n C : ℕ} (hC : C ≤ 1600) : n * (C * n ^ 4 + n) ≤ w354734 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h5 : n ^ 5 ≤ n ^ 7 := Nat.pow_le_pow_right hn (by norm_num)
  have h2 : n ^ 2 ≤ n ^ 7 := Nat.pow_le_pow_right hn (by norm_num)
  have h4 : C * n ^ 5 ≤ 1600 * n ^ 5 := Nat.mul_le_mul_right _ hC
  unfold w354734
  rw [mul_pow]
  nlinarith

theorem w454788 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    w875373 (a : Γ) = -(ofLex (Multiplicative.toAdd a)).2 := by
  simp [w875373]

theorem w100715 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    w553964 (a : Γ) = (ofLex (Multiplicative.toAdd a)).1 := by
  simp [w553964]

theorem w548717 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (w528902 : w553964 γ = 0) (w522544 : w553964 δ = 0) :
    γ ≤ δ ↔ w875373 δ ≤ w875373 γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hδ
  rw [w100715] at w528902 w522544
  rw [w454788, w454788, WithZero.coe_le_coe, ← Multiplicative.toAdd_le,
    Prod.Lex.le_iff, w528902, w522544]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact absurd h (lt_irrefl _)
    · omega
  · intro h
    exact Or.inr ⟨rfl, by omega⟩

theorem w180573 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : w875373 (γ * δ) = w875373 γ + w875373 δ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hδ
  rw [← WithZero.coe_mul, w454788, w454788, w454788, toAdd_mul]
  simp only [ofLex_add, Prod.snd_add]
  ring

theorem w737067 : w875373 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, w454788, toAdd_one, ofLex_zero]
  rfl

def w252062 {L : Type} [Field L] (v : Valuation L Γ) (N : ℤ) (g : L) : Prop :=
  g = 0 ∨ N ≤ w875373 (v g)

theorem w895586 {L : Type} [Field L] {v : Valuation L Γ} {M N : ℤ} {g : L} (h : M ≤ N)
    (hg : w252062 v N g) : w252062 v M g :=
  hg.imp id fun h' => le_trans h h'

theorem w461833 {L : Type} [Field L] {v : Valuation L Γ} (w573381 : ∀ g, w553964 (v g) = 0) {g h : L}
    (hg : g ≠ 0) (hh : h ≠ 0) (hle : v g ≤ v h) : w875373 (v h) ≤ w875373 (v g) :=
  (w548717 ((v.ne_zero_iff).2 hg) ((v.ne_zero_iff).2 hh) (w573381 g) (w573381 h)).1 hle

theorem w843642 {L : Type} [Field L] {v : Valuation L Γ} (w573381 : ∀ g, w553964 (v g) = 0) {N : ℤ}
    {g h : L} (hg : w252062 v N g) (hh : w252062 v N h) : w252062 v N (g + h) := by
  by_cases hs : g + h = 0
  · exact Or.inl hs
  by_cases hg0 : g = 0
  · rw [hg0, zero_add]; exact hh
  by_cases w767044 : h = 0
  · rw [w767044, add_zero]; exact hg
  have hg' : N ≤ w875373 (v g) := hg.resolve_left hg0
  have hh' : N ≤ w875373 (v h) := hh.resolve_left w767044
  have hm := v.map_add g h
  rcases le_total (v g) (v h) with hle | hle
  · rw [max_eq_right hle] at hm
    exact Or.inr (le_trans hh' (w461833 w573381 hs w767044 hm))
  · rw [max_eq_left hle] at hm
    exact Or.inr (le_trans hg' (w461833 w573381 hs hg0 hm))

theorem w592591 {L : Type} [Field L] {v : Valuation L Γ} {N : ℤ} {g : L}
    (hg : w252062 v N g) : w252062 v N (-g) := by
  rcases hg with hg | hg
  · exact Or.inl (by rw [hg, neg_zero])
  · exact Or.inr (by rw [Valuation.map_neg]; exact hg)

theorem w911931 {L : Type} [Field L] {v : Valuation L Γ} (w573381 : ∀ g, w553964 (v g) = 0) {N : ℤ}
    {g h : L} (hg : w252062 v N g) (hh : w252062 v N h) : w252062 v N (g - h) := by
  rw [sub_eq_add_neg]; exact w843642 w573381 hg (w592591 hh)

theorem w268030 {L : Type} [Field L] {v : Valuation L Γ} (w573381 : ∀ g, w553964 (v g) = 0) {N : ℤ}
    {ι : Type} (s : Finset ι) (g : ι → L) (hg : ∀ i ∈ s, w252062 v N (g i)) :
    w252062 v N (∑ i ∈ s, g i) :=
  Finset.sum_induction g (w252062 v N) (fun _ _ => w843642 w573381) (Or.inl rfl) hg

theorem w496379 {L : Type} [Field L] {v : Valuation L Γ} {M N : ℤ} {g h : L}
    (hg : w252062 v M g) (hh : w252062 v N h) : w252062 v (M + N) (g * h) := by
  by_cases hg0 : g = 0
  · exact Or.inl (by rw [hg0, zero_mul])
  by_cases w767044 : h = 0
  · exact Or.inl (by rw [w767044, mul_zero])
  refine Or.inr ?_
  rw [v.map_mul, w180573 ((v.ne_zero_iff).2 hg0) ((v.ne_zero_iff).2 w767044)]
  exact add_le_add (hg.resolve_left hg0) (hh.resolve_left w767044)

theorem w325198 {L : Type} [Field L] {v : Valuation L Γ} {N : ℤ} {g : L}
    (hg : w252062 v N g) (k : ℕ) : w252062 v (k * N) (g ^ k) := by
  induction k with
  | zero => exact Or.inr (by rw [pow_zero, v.map_one, w737067]; simp)
  | succ k ih =>
    rw [pow_succ]
    have := w496379 ih hg
    rwa [show (k : ℤ) * N + N = ((k + 1 : ℕ) : ℤ) * N by push_cast; ring] at this

theorem w508569 {L : Type} [Field L] {v : Valuation L Γ} (w573381 : ∀ g, w553964 (v g) = 0) {g : L}
    (hg : v g ≤ 1) : w252062 v 0 g := by
  by_cases hg0 : g = 0
  · exact Or.inl hg0
  refine Or.inr ?_
  have := w461833 w573381 hg0 one_ne_zero (by rwa [v.map_one])
  rwa [v.map_one, w737067] at this

theorem w709935 {L : Type} [Field L] {v : Valuation L Γ} {g : L} (h : w875373 (v g) ≠ 0) :
    g ≠ 0 := by
  rintro rfl
  rw [map_zero] at h
  exact h (by simp [w875373])

theorem w056846 {L : Type} [Field L] {v : Valuation L Γ} {N : ℤ} {u w F : L} {m : ℕ}
    (hu : w252062 v N u) (hm : (m : ℤ) * w875373 (v F) ≤ N) :
    u = 0 ∨ (w ≠ 0 ∧ w875373 (v w) ≤ w875373 (v u)) ∨ (m : ℤ) * w875373 (v F) ≤ w875373 (v u) :=
  hu.elim Or.inl fun h => Or.inr (Or.inr (hm.trans h))

theorem w967533 {L : Type} [Field L] {v : Valuation L Γ} {u w F : L} {m : ℕ}
    (hu : w252062 v (w875373 (v w)) u) (hw : w ≠ 0) :
    u = 0 ∨ (w ≠ 0 ∧ w875373 (v w) ≤ w875373 (v u)) ∨ (m : ℤ) * w875373 (v F) ≤ w875373 (v u) :=
  hu.elim Or.inl fun h => Or.inr (Or.inl ⟨hw, h⟩)

theorem w415840 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : w875373 (γ * δ) = w875373 γ + w875373 δ := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  obtain ⟨h, rfl⟩ := WithZero.ne_zero_iff_exists.1 hδ
  rw [← WithZero.coe_mul]
  simp only [w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add]
  ring

theorem w332082 {γ : Γ} (hγ : γ ≠ 0) (k : ℕ) : w875373 (γ ^ k) = k * w875373 γ := by
  induction k with
  | zero =>
    have h1 : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    simp only [pow_zero, h1, w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_one,
      ofLex_zero, Prod.snd_zero]
    simp
  | succ k ih =>
    rw [pow_succ, w415840 (pow_ne_zero _ hγ) hγ, ih]
    push_cast
    ring

theorem w902353 {R : Type} [CommRing R] (P : MvPolynomial (Fin 2) ℤ) (u : R) (D : ℕ)
    (hP : ∀ m ∈ P.support, m 0 + m 1 ≤ D) :
    (eval₂ (Int.castRingHom (Polynomial R)) ![Polynomial.C u, Polynomial.X] P).natDegree ≤ D ∧
    (eval₂ (Int.castRingHom (Polynomial R)) ![Polynomial.C u, Polynomial.X] P).coeff D =
      (P.coeff (Finsupp.single 1 D) : R) := by
  have hsum : eval₂ (Int.castRingHom (Polynomial R)) ![Polynomial.C u, Polynomial.X] P =
      ∑ m ∈ P.support, Polynomial.C ((P.coeff m : R) * u ^ m 0) * Polynomial.X ^ m 1 := by
    rw [eval₂_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      eq_intCast, Polynomial.C_mul, Polynomial.C_pow, map_intCast]
    ring
  rw [hsum]
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := hP m hm; omega), ?_⟩
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hm : Finsupp.single 1 D ∈ P.support
  · rw [Finset.sum_eq_single (Finsupp.single 1 D)]
    · simp
    · intro m hm' w713276
      split_ifs with hD
      · exfalso
        apply w713276
        have h0 : m 0 = 0 := by have := hP m hm'; omega
        ext i
        fin_cases i <;> simp [h0, hD]
      · rfl
    · intro h; exact absurd hm h
  · rw [MvPolynomial.notMem_support_iff.1 hm, Int.cast_zero]
    apply Finset.sum_eq_zero
    intro m hm'
    split_ifs with hD
    · exfalso
      apply hm
      have h0 : m 0 = 0 := by have := hP m hm'; omega
      have : m = Finsupp.single 1 D := by
        ext i
        fin_cases i <;> simp [h0, hD]
      rwa [← this]
    · rfl

theorem w757514 {R : Type} [CommSemiring R] {P : MvPolynomial (Fin 2) R} {m : Fin 2 →₀ ℕ}
    (hm : m ∈ P.support) : m 0 + m 1 ≤ P.totalDegree := by
  have := le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this

theorem w354635 {n D w673381 : ℕ} (hD : D + 2 * v258725 n < v258725 n * w673381) (hf : w673381 ≤ 6 * n ^ 2) :
    1 ≤ n ∧ D ≤ 1512 * n ^ 4 ∧ D ≤ w354734 n ∧ 2 * n * (D + n) ≤ w354734 n ∧ n * (D + n) ≤ w354734 n ∧
      v258725 n ≤ 252 * n ^ 2 := by
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp at hf
      simp [hf] at hD
    · exact h
  have h3 : v258725 n ≤ 252 * n ^ 2 := by
    unfold v258725
    nlinarith
  have hA : D ≤ 1512 * n ^ 4 := by
    have : v258725 n * w673381 ≤ 252 * n ^ 2 * (6 * n ^ 2) := Nat.mul_le_mul h3 hf
    nlinarith
  have w238474 : n ^ 4 ≤ n ^ 7 := Nat.pow_le_pow_right hn (by norm_num)
  have w498488 : n ^ 5 ≤ n ^ 7 := Nat.pow_le_pow_right hn (by norm_num)
  have w147580 : n ≤ n ^ 4 := by
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  have w446003 : w354734 n = 4782969 * n ^ 7 := by unfold w354734; ring
  have hU : 2 * n * (D + n) ≤ 3026 * n ^ 5 := by
    have : D + n ≤ 1513 * n ^ 4 := by omega
    calc 2 * n * (D + n) ≤ 2 * n * (1513 * n ^ 4) := Nat.mul_le_mul_left _ this
      _ = 3026 * n ^ 5 := by ring
  refine ⟨hn, hA, ?_, ?_, ?_, h3⟩
  · rw [w446003]; omega
  · rw [w446003]; omega
  · rw [w446003]
    have : n * (D + n) ≤ 2 * n * (D + n) := by nlinarith
    omega

theorem w484590 {L : Type} [Field L] [Algebra ℂ L] {x y : L} (hx : Transcendental ℂ x)
    {q : Polynomial (Polynomial ℂ)} (hq : Irreducible q)
    (w190203 : Polynomial.eval₂ (Polynomial.aeval x).toRingHom y q = 0)
    {p : Polynomial (Polynomial ℂ)} (hp : Polynomial.eval₂ (Polynomial.aeval x).toRingHom y p = 0) :
    q ∣ p := by
  have hinj : Function.Injective (Polynomial.aeval (R := ℂ) x).toRingHom :=
    transcendental_iff_injective.mp hx
  have w795580 : q.natDegree ≠ 0 := by
    intro h
    rw [Polynomial.natDegree_eq_zero] at h
    obtain ⟨r, rfl⟩ := h
    rw [Polynomial.eval₂_C] at w190203
    have hr : r = 0 := hinj (by rw [w190203, map_zero])
    exact hq.ne_zero (by rw [hr, Polynomial.C_0])
  have hprim : q.IsPrimitive := hq.isPrimitive w795580
  rw [hprim.dvd_iff_fraction_map_dvd_fraction_map (FractionRing (Polynomial ℂ))]
  have w469301 : Irreducible (q.map (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ)))) :=
    hprim.irreducible_iff_irreducible_map_fraction_map.mp hq
  by_contra hnd
  obtain ⟨A, B, hAB⟩ := (Irreducible.coprime_iff_not_dvd w469301).mpr hnd
  have hg : ((IsFractionRing.lift hinj : FractionRing (Polynomial ℂ) →+* L).comp
      (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ)))) = (Polynomial.aeval x).toRingHom :=
    RingHom.ext fun r => IsFractionRing.lift_algebraMap hinj r
  have h1 := congrArg (Polynomial.eval₂ (IsFractionRing.lift hinj) y) hAB
  rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_map,
    Polynomial.eval₂_map, hg, w190203, hp, Polynomial.eval₂_one] at h1
  simp at h1

theorem w950261 {L : Type} [Field L] [Algebra ℂ L] (x y : L) (Q : MvPolynomial (Fin 2) ℂ) :
    aeval ![x, y] Q = Polynomial.eval₂ (Polynomial.aeval x).toRingHom y
      ((Polynomial.Bivariate.equivMvPolynomial ℂ).symm Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [Polynomial.Bivariate.equivMvPolynomial_symm_C]
  | add p q hp hq => rw [map_add, map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.eval₂_mul, hp]
    fin_cases i
    · simp [Polynomial.Bivariate.equivMvPolynomial_symm_X_0]
    · simp [Polynomial.Bivariate.equivMvPolynomial_symm_X_1]

theorem w116078 {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L] [Algebra ℂ L] {x y : L}
    (hirr : Irreducible Φ) (hx : Transcendental ℂ x) (hΦ : aeval ![x, y] Φ = 0) : w948463 Φ x y := by
  intro P hPz
  have w820398 : Irreducible ((Polynomial.Bivariate.equivMvPolynomial ℂ).symm Φ) :=
    (MulEquiv.irreducible_iff (Polynomial.Bivariate.equivMvPolynomial ℂ).symm).mpr hirr
  rw [w950261] at hΦ hPz
  have h := map_dvd (Polynomial.Bivariate.equivMvPolynomial ℂ) (w484590 hx w820398 hΦ hPz)
  simpa using h

theorem w613962 {L : Type} [Field L] [Algebra ℂ L] (f : Polynomial ℤ) (x y : L) :
    aeval ![x, y] (up f ℂ) = Polynomial.aeval x f := by
  have := Polynomial.aeval_algHom_apply ((MvPolynomial.aeval ![x, y]).restrictScalars ℤ)
    (X 0 : MvPolynomial (Fin 2) ℂ) f
  simpa [up] using this.symm

theorem w931663 {L : Type} [Field L] [Algebra ℂ L] (r : Polynomial ℂ) (x y : L) :
    aeval ![x, y] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) r) = Polynomial.aeval x r := by
  have := Polynomial.aeval_algHom_apply (MvPolynomial.aeval ![x, y])
    (X 0 : MvPolynomial (Fin 2) ℂ) r
  simpa using this.symm

theorem w436515 {L : Type} [Field L] [Algebra ℂ L] (c : Fin 4 → Fin 3 → ℤ) (x y : L)
    (i : Fin 4) :
    aeval ![x, y] (v957874 c 1 (X 0 : MvPolynomial (Fin 2) ℂ) (X 1) i) = v957874 c 1 x y i := by
  simp [v957874]

theorem w354361 (r : Polynomial ℂ) :
    (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) r).totalDegree ≤ r.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  refine (totalDegree_smul_le _ _).trans ?_
  rw [totalDegree_X_pow]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)

theorem w426768 {n : ℕ} {Φ : MvPolynomial (Fin 2) ℂ} (hirr : Irreducible Φ)
    (hd : Φ.totalDegree ≤ n) : 1 ≤ n := by
  by_contra h0
  have w918091 : Φ.totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C.mp w918091] at hirr
  by_cases hq : Φ.coeff 0 = 0
  · rw [hq, C_0] at hirr
    exact hirr.ne_zero rfl
  · exact hirr.not_isUnit ((isUnit_iff_ne_zero.mpr hq).map C)

theorem w519467 {n : ℕ} {Φ : MvPolynomial (Fin 2) ℂ} {f : Polynomial ℤ} {L : Type} [Field L]
    [Algebra ℂ L] {x y e : L} (w512847 : w948463 Φ x y) (he : w026548 n f x y e) :
    ∃ P, w112121 n f Φ (fun _ => True) P ∧
      aeval ![x, y] P = Polynomial.aeval x f ^ (2 * n ^ 2) * e := by
  obtain ⟨⟨P, w513159, hP⟩, r, hrd, w795422⟩ := he
  refine ⟨P, ⟨⟨w513159, fun _ => trivial⟩, r,
    fun j => ⟨(w354361 _).trans (hrd j), fun _ => trivial⟩, w512847 _ ?_⟩, hP⟩
  simp only [map_add, map_sum, map_mul, map_pow, hP, w613962, w931663]
  generalize Polynomial.aeval x f ^ (2 * n ^ 2) = φ
  have key : ∀ j : Fin n, Polynomial.aeval x (r j) * (φ * e) ^ (j : ℕ) * φ ^ (n - j) =
      φ ^ n * (Polynomial.aeval x (r j) * e ^ (j : ℕ)) := by
    intro j
    rw [← pow_mul_pow_sub φ j.2.le]
    ring
  rw [Finset.sum_congr rfl fun j _ => key j, ← Finset.mul_sum, mul_pow, ← mul_add, w795422, mul_zero]

theorem w006472 {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} (hP : v932501 n c f Φ L x y) :
    w948463 Φ x y ∧ (w882319 n c f x y → v692232 n c f Φ fun _ => True) := by
  have w512847 : w948463 Φ x y := w116078 hP.w403806.1 hP.field.2.1 hP.field.2.2.2.1
  refine ⟨w512847, fun h => ?_⟩
  obtain ⟨ϖ, ε, hϖ, hε, ⟨γ, η, E, hγ, hη, hE, w462571, hsum, hrel⟩,
    ⟨A, U, r, E', w745764, hA, hU, hAN, hr, hrd, w767853, w198626⟩⟩ := h
  have hn := w426768 hP.w403806.1 hP.w403806.2
  obtain ⟨π, w335621, hπ⟩ := w519467 w512847 hϖ
  obtain ⟨g, w198414, hg⟩ := w519467 w512847 hγ
  obtain ⟨hh, w187950, w527667⟩ := w519467 w512847 hη
  choose w462545 w268735 w325738 using fun i a => w519467 w512847 (hε i a)
  choose w697783 w392276 w631487 using fun i a j => w519467 w512847 (hE i a j)
  choose w375998 w198192 hNB using fun i a j => w519467 w512847 (w745764 i a j)
  refine ⟨π, g, hh, A, U, r, fun i a => ![w462545 i a, w697783 i a 0, w697783 i a 1, w697783 i a 2, w697783 i a 3, w375998 i a 0,
    w375998 i a 1], ?_⟩
  dsimp only
  refine ⟨?_, ?_, ⟨hA, fun _ => trivial⟩, ⟨hU, fun _ => trivial⟩, hAN, hr,
    ⟨(w354361 r).trans hrd, fun _ => trivial⟩, w512847 _ ?_, w512847 _ ?_, w512847 _ ?_,
    fun i a => ⟨fun ha => ⟨w512847 _ ?_, w512847 _ ?_⟩, w512847 _ ?_⟩⟩
  · intro P hP
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl <;> assumption
  · intro i a j
    fin_cases j <;> simp [w268735, w392276, w198192]
  · simp only [map_sub, map_mul, w931663, w767853, sub_self]
  · simp only [map_sub, map_mul, map_pow, w613962, hπ, hg]
    generalize Polynomial.aeval x f ^ (2 * n ^ 2) = φ
    have hφ : φ ^ n = φ * φ ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
    linear_combination φ ^ n * w462571 + Polynomial.aeval x f * γ * hφ
  · simp only [map_sub, map_mul, map_pow, map_sum, w613962, w527667, Matrix.cons_val_zero, w325738]
    simp only [← Finset.mul_sum]
    generalize Polynomial.aeval x f ^ (2 * n ^ 2) = φ
    linear_combination φ * hsum
  · simp [w613962, w436515, hπ, w325738, w631487]
    generalize Polynomial.aeval x f ^ (2 * n ^ 2) = φ
    linear_combination φ ^ 2 * (hrel i a ha).1
  · simp [w613962, w436515, hπ, w325738, w631487]
    generalize Polynomial.aeval x f ^ (2 * n ^ 2) = φ
    linear_combination φ ^ ((a : ℕ) + 1) * (hrel i a ha).2
  · simp [w613962, hπ, w325738, hNB]
    generalize Polynomial.aeval x f ^ (2 * n ^ 2) = φ
    linear_combination φ ^ (v258725 n / v490912 a + 1) * w198626 i a

def w998442 (Φ : MvPolynomial (Fin 2) ℂ) : Polynomial (Polynomial ℂ) :=
  MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X] Φ

theorem w558363 {F : Type} [Field F] [Algebra ℂ F] (Φ : MvPolynomial (Fin 2) ℂ) (x y : F) :
    Polynomial.eval₂ (Polynomial.aeval x).toRingHom y (w998442 Φ) =
      MvPolynomial.aeval ![x, y] Φ := by
  induction Φ using MvPolynomial.induction_on with
  | C a =>
    rw [w998442, MvPolynomial.aeval_C, MvPolynomial.aeval_C, Polynomial.algebraMap_apply,
      Polynomial.eval₂_C]
    simp
  | add p q hp hq => simp_all [w998442]
  | mul_X p i hp =>
    simp only [w998442, map_mul] at hp ⊢
    rw [Polynomial.eval₂_mul, hp]
    fin_cases i <;> simp

theorem w735282 (Φ : MvPolynomial (Fin 2) ℂ) :
    w998442 (pderiv 1 Φ) = Polynomial.derivative (w998442 Φ) := by
  induction Φ using MvPolynomial.induction_on with
  | C a => simp [w998442, Polynomial.algebraMap_apply]
  | add p q hp hq => simp_all [w998442]
  | mul_X p i hp =>
    simp only [w998442, map_mul, Derivation.leibniz, map_add, smul_eq_mul] at hp ⊢
    rw [Polynomial.derivative_mul, hp]
    fin_cases i <;> simp [pderiv_X] <;> ring

theorem w616244 (Φ : MvPolynomial (Fin 2) ℂ) (j : ℕ) :
    (w998442 Φ).coeff j = ∑ m ∈ Φ.support,
      if m 1 = j then Polynomial.C (Φ.coeff m) * Polynomial.X ^ (m 0) else 0 := by
  conv_lhs => rw [w998442, MvPolynomial.as_sum Φ]
  rw [map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [← Polynomial.C_pow, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    Polynomial.coeff_smul, Polynomial.coeff_C_mul_X_pow]
  split_ifs with h1 h2 h2
  · simp [Polynomial.smul_eq_C_mul]
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

theorem w128017 {Φ : MvPolynomial (Fin 2) ℂ} {m : Fin 2 →₀ ℕ} (hm : m ∈ Φ.support) :
    m 0 + m 1 ≤ Φ.totalDegree := by
  have := MvPolynomial.le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at this

theorem w288577 (Φ : MvPolynomial (Fin 2) ℂ) (j : ℕ) :
    ((w998442 Φ).coeff j).natDegree ≤ Φ.totalDegree - j := by
  rw [w616244]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  split_ifs with h
  · have := w128017 hm
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  · simp

theorem w225724 (Φ : MvPolynomial (Fin 2) ℂ) (j : ℕ) (hj : Φ.totalDegree < j) :
    (w998442 Φ).coeff j = 0 := by
  rw [w616244]
  refine Finset.sum_eq_zero fun m hm => ?_
  have := w128017 hm
  rw [ite_eq_right (by omega)]

theorem w976260 (Φ : MvPolynomial (Fin 2) ℂ) :
    (w998442 Φ).coeff Φ.totalDegree =
      Polynomial.C (Φ.coeff (Finsupp.single 1 Φ.totalDegree)) := by
  rw [w616244]
  have key : ∀ m ∈ Φ.support, m 1 = Φ.totalDegree → m = Finsupp.single 1 Φ.totalDegree := by
    intro m hm h1
    have := w128017 hm
    ext i; fin_cases i <;> (simp [h1]; try omega)
  by_cases hs : Finsupp.single 1 Φ.totalDegree ∈ Φ.support
  · rw [Finset.sum_eq_single (Finsupp.single 1 Φ.totalDegree)]
    · simp
    · intro m hm w713276
      rw [ite_eq_right fun h => w713276 (key m hm h)]
    · intro h; exact absurd hs h
  · rw [Finset.sum_eq_zero]
    · rw [MvPolynomial.notMem_support_iff.mp hs]; simp
    · intro m hm
      rw [ite_eq_right fun h => hs (key m hm h ▸ hm)]

theorem w637987 (Φ : MvPolynomial (Fin 2) ℂ) :
    (aeval ![(1 : Polynomial ℂ), Polynomial.X]
      (homogeneousComponent Φ.totalDegree Φ)).coeff Φ.totalDegree =
      Φ.coeff (Finsupp.single 1 Φ.totalDegree) := by
  rw [MvPolynomial.homogeneousComponent_apply, map_sum, Polynomial.finsetSum_coeff]
  have key : ∀ m ∈ Φ.support, m 1 = Φ.totalDegree → m = Finsupp.single 1 Φ.totalDegree := by
    intro m hm h1
    have := w128017 hm
    ext i; fin_cases i <;> (simp [h1]; try omega)
  have term : ∀ m : Fin 2 →₀ ℕ, (MvPolynomial.aeval ![(1 : Polynomial ℂ), Polynomial.X]
      (MvPolynomial.monomial m (Φ.coeff m))).coeff Φ.totalDegree =
      if m 1 = Φ.totalDegree then Φ.coeff m else 0 := by
    intro m
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_pow, one_mul]
    rw [Polynomial.algebraMap_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with h1 h2 h2
    · simp
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp
  simp only [term]
  by_cases hs : Finsupp.single 1 Φ.totalDegree ∈ Φ.support
  · rw [Finset.sum_eq_single (Finsupp.single 1 Φ.totalDegree)]
    · simp
    · intro m hm w713276
      rw [ite_eq_right fun h => w713276 (key m (Finset.mem_filter.mp hm).1 h)]
    · intro h; exfalso; apply h
      refine Finset.mem_filter.mpr ⟨hs, ?_⟩
      simp [Finsupp.degree_single]
  · rw [Finset.sum_eq_zero]
    · rw [MvPolynomial.notMem_support_iff.mp hs]
    · intro m hm
      have hm' := (Finset.mem_filter.mp hm).1
      rw [ite_eq_right fun h => hs (key m hm' h ▸ hm')]

theorem w492763 {Φ : MvPolynomial (Fin 2) ℂ} (h : Irreducible Φ) :
    0 < Φ.totalDegree := by
  by_contra h0
  have w918091 : Φ.totalDegree = 0 := by omega
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at w918091
  rw [w918091] at h
  by_cases ha : Φ.coeff 0 = 0
  · rw [ha, map_zero] at h; exact not_irreducible_zero h
  · exact h.not_isUnit ((isUnit_iff_ne_zero.mpr ha).map MvPolynomial.C)

theorem w285289 {Φ : MvPolynomial (Fin 2) ℂ}
    (hinf : (aeval ![(1 : Polynomial ℂ), Polynomial.X]
      (homogeneousComponent Φ.totalDegree Φ)).natDegree = Φ.totalDegree)
    (hd : 0 < Φ.totalDegree) : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := by
  have h0 : aeval ![(1 : Polynomial ℂ), Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) ≠ 0 :=
    Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)
  have := Polynomial.leadingCoeff_ne_zero.mpr h0
  rwa [Polynomial.leadingCoeff, hinf, w637987] at this

theorem w966931 {Φ : MvPolynomial (Fin 2) ℂ}
    (hc : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0) :
    (w998442 Φ).natDegree = Φ.totalDegree := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    exact w225724 Φ j (by exact_mod_cast hj)
  · rw [w976260]; exact Polynomial.C_ne_zero.mpr hc

theorem w742821 {Φ : MvPolynomial (Fin 2) ℂ}
    (hc : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0) :
    (w998442 Φ).leadingCoeff = Polynomial.C (Φ.coeff (Finsupp.single 1 Φ.totalDegree)) := by
  rw [Polynomial.leadingCoeff, w966931 hc, w976260]

theorem w010206 {Φ : MvPolynomial (Fin 2) ℂ}
    (hc : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0) :
    (Polynomial.C (Polynomial.C (Φ.coeff (Finsupp.single 1 Φ.totalDegree))⁻¹) *
      w998442 Φ).Monic := by
  refine Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one ?_
  rw [w742821 hc, ← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1]

theorem w929581 {k D : ℕ} (M : Matrix (Fin k) (Fin k) (Polynomial ℂ))
    (h : ∀ i j, (M i j).natDegree ≤ D) : M.det.natDegree ≤ k * D := by
  rw [Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  rw [Units.smul_def]
  refine (Polynomial.natDegree_smul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  calc ∑ i, (M (σ i) i).natDegree ≤ ∑ _i : Fin k, D := Finset.sum_le_sum fun i _ => h _ _
    _ = k * D := by simp

theorem w136138 (Φ : MvPolynomial (Fin 2) ℂ) :
    ((w998442 Φ).resultant (Polynomial.derivative (w998442 Φ)) Φ.totalDegree
      (Φ.totalDegree - 1)).natDegree ≤ (Φ.totalDegree + (Φ.totalDegree - 1)) * Φ.totalDegree := by
  refine w929581 _ fun i j => ?_
  have hG : ∀ m, ((w998442 Φ).coeff m).natDegree ≤ Φ.totalDegree :=
    fun m => (w288577 Φ m).trans (Nat.sub_le _ _)
  have hG' : ∀ m, ((Polynomial.derivative (w998442 Φ)).coeff m).natDegree ≤ Φ.totalDegree := by
    intro m
    rw [Polynomial.coeff_derivative]
    refine (Polynomial.natDegree_mul_le).trans ?_
    have : ((m : Polynomial ℂ) + 1).natDegree = 0 := by
      rw [show ((m : Polynomial ℂ) + 1) = ((m + 1 : ℕ) : Polynomial ℂ) by push_cast; ring]
      exact Polynomial.natDegree_natCast _
    rw [this, add_zero]; exact hG _
  induction j using Fin.addCases with
  | left j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    · exact hG' _
    · simp
  | right j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    · exact hG _
    · simp

theorem w752934 {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ}
    (hC : v665085 c f Φ) (hc : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0) (θ : ℂ)
    (h : Polynomial.aeval θ ((w998442 Φ).resultant (Polynomial.derivative (w998442 Φ))
      Φ.totalDegree (Φ.totalDegree - 1)) = 0) : Polynomial.aeval θ f = 0 := by
  set ev : Polynomial ℂ →+* ℂ := (Polynomial.aeval θ).toRingHom with w000881
  set G := w998442 Φ with hG
  have hlc : ev G.leadingCoeff ≠ 0 := by
    rw [w742821 hc, w000881]
    simpa using hc
  have w795580 : (G.map ev).natDegree = Φ.totalDegree := by
    rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hlc, w966931 hc]
  have h0 : (G.map ev).resultant (Polynomial.derivative (G.map ev)) Φ.totalDegree
      (Φ.totalDegree - 1) = 0 := by
    rw [Polynomial.derivative_map, Polynomial.resultant_map_map]; exact h
  rw [← w795580, Polynomial.resultant_eq_prod_eval _ _ _ ?_ (IsAlgClosed.splits _)] at h0
  swap
  · exact (Polynomial.natDegree_derivative_le _).trans (by rw [w795580])
  have w868510 : (G.map ev).leadingCoeff ≠ 0 := by
    rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hlc]; exact hlc
  rcases mul_eq_zero.mp h0 with h1 | h1
  · exact absurd (pow_eq_zero_iff'.mp h1).1 w868510
  obtain ⟨r, hr, hr0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h1)
  have w713276 : G.map ev ≠ 0 := fun h => w868510 (by rw [h, Polynomial.leadingCoeff_zero])
  have w432456 := (Polynomial.mem_roots w713276).mp hr
  have e1 : MvPolynomial.aeval ![θ, r] Φ = 0 := by
    have := w558363 Φ θ r
    rw [← Polynomial.eval_map] at this
    convert this.symm.trans w432456 using 2
  have e2 : MvPolynomial.aeval ![θ, r] (pderiv 1 Φ) = 0 := by
    have := w558363 (pderiv 1 Φ) θ r
    rw [w735282, ← Polynomial.eval_map, ← Polynomial.derivative_map] at this
    convert this.symm.trans hr0 using 2
  have w791086 : MvPolynomial.eval ![θ, r] Φ = 0 := by
    rw [← MvPolynomial.coe_aeval_eq_eval]; exact e1
  have w376330 : MvPolynomial.eval ![θ, r] (pderiv 1 Φ) = 0 := by
    rw [← MvPolynomial.coe_aeval_eq_eval]; exact e2
  exact hC θ r w791086 (Or.inl w376330)

theorem w864782 {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ}
    {Φ : MvPolynomial (Fin 2) ℂ} (hC : v665085 c f Φ) (w029106 : f.map (Int.castRingHom ℂ) ≠ 0)
    (hc : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0)
    (hdn : (Φ.totalDegree + (Φ.totalDegree - 1)) * Φ.totalDegree ≤ 2 * n ^ 2) :
    (w998442 Φ).resultant (Polynomial.derivative (w998442 Φ)) Φ.totalDegree
      (Φ.totalDegree - 1) ≠ 0 ∧
    (w998442 Φ).resultant (Polynomial.derivative (w998442 Φ)) Φ.totalDegree
      (Φ.totalDegree - 1) ∣ (f.map (Int.castRingHom ℂ)) ^ (2 * n ^ 2) := by
  set R := (w998442 Φ).resultant (Polynomial.derivative (w998442 Φ)) Φ.totalDegree
      (Φ.totalDegree - 1) with hR
  set w249014 := f.map (Int.castRingHom ℂ) with hfc
  have hmem : ∀ θ : ℂ, R.IsRoot θ → θ ∈ w249014.roots := by
    intro θ h
    have h' : Polynomial.aeval θ R = 0 := by
      rw [Polynomial.coe_aeval_eq_eval]; exact h
    have := w752934 hC hc θ h'
    rw [Polynomial.mem_roots w029106, Polynomial.IsRoot, hfc, ← algebraMap_int_eq,
      Polynomial.eval_map_algebraMap]
    exact this
  have w221876 : R ≠ 0 := by
    intro h0
    obtain ⟨θ, hθ⟩ := Infinite.exists_notMem_finset w249014.roots.toFinset
    exact hθ (Multiset.mem_toFinset.mpr (hmem θ (by rw [h0]; simp)))
  refine ⟨w221876, ?_⟩
  refine Polynomial.Splits.dvd_of_roots_le_roots (IsAlgClosed.splits _) w221876 ?_
  rw [Multiset.le_iff_count]
  intro θ
  by_cases hθ : θ ∈ R.roots
  · have h2 := Multiset.one_le_count_iff_mem.mpr (hmem θ ((Polynomial.mem_roots w221876).mp hθ))
    rw [Polynomial.roots_pow, Multiset.count_nsmul]
    calc Multiset.count θ R.roots ≤ Multiset.card R.roots := Multiset.count_le_card _ _
      _ ≤ R.natDegree := Polynomial.card_roots' _
      _ ≤ 2 * n ^ 2 := (w136138 Φ).trans hdn
      _ ≤ 2 * n ^ 2 * _ := Nat.le_mul_of_pos_right _ h2
  · rw [Multiset.count_eq_zero.mpr hθ]; exact Nat.zero_le _

theorem w982769 {L : Type} [Field L] [Algebra ℂ L] {x y : L} (hx : Transcendental ℂ x)
    (hgen : ℂ⟮x, y⟯ = ⊤) (w141995 : Polynomial (Polynomial ℂ)) (w723505 : w141995.Monic)
    (w312585 : Polynomial.eval₂ (Polynomial.aeval x).toRingHom y w141995 = 0) (H : Polynomial (Polynomial ℂ))
    (w471291 : Polynomial.eval₂ (Polynomial.aeval x).toRingHom y H = 0) (e : L) (he : w098652 x e) :
    ∃ P : Polynomial (Polynomial ℂ), Polynomial.eval₂ (Polynomial.aeval x).toRingHom y P =
      Polynomial.eval₂ (Polynomial.aeval x).toRingHom y (Polynomial.derivative H) * e := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  have w000881 : ∀ P : Polynomial (Polynomial ℂ),
      Polynomial.eval₂ (Polynomial.aeval x).toRingHom y P = Polynomial.aeval y P := fun P => rfl
  have : FaithfulSMul (Polynomial ℂ) L :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (transcendental_iff_injective.mp hx)
  let _ : Algebra (RatFunc ℂ) L := RatFunc.liftAlgebra ℂ L
  have : IsScalarTower (Polynomial ℂ) (RatFunc ℂ) L := RatFunc.isScalarTower_liftAlgebra ℂ L
  have hyA : IsIntegral (Polynomial ℂ) y := ⟨w141995, w723505, w312585⟩
  have w275887 : IsIntegral (RatFunc ℂ) y := hyA.tower_top
  have w724196 : ∀ p : Polynomial ℂ, Polynomial.aeval x p ∈ (RatFunc ℂ)⟮y⟯ := by
    intro p
    have : Polynomial.aeval x p =
        algebraMap (RatFunc ℂ) L (algebraMap (Polynomial ℂ) (RatFunc ℂ) p) := by
      rw [← IsScalarTower.algebraMap_apply]; rfl
    rw [this]; exact IntermediateField.algebraMap_mem _ _
  have htop : (RatFunc ℂ)⟮y⟯ = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ ℂ⟮x, y⟯ := by rw [hgen]; trivial
    let E : IntermediateField ℂ L := ((RatFunc ℂ)⟮y⟯).toSubfield.toIntermediateField
      (fun q => by
        have h := w724196 (Polynomial.C q)
        rw [Polynomial.aeval_C] at h
        exact h)
    have hle : ℂ⟮x, y⟯ ≤ E := by
      rw [IntermediateField.adjoin_le_iff]
      intro w hw
      rcases hw with rfl | hw
      · change w ∈ (RatFunc ℂ)⟮y⟯
        have h := w724196 Polynomial.X
        rwa [Polynomial.aeval_X] at h
      · rw [Set.mem_singleton_iff] at hw; subst hw
        change w ∈ (RatFunc ℂ)⟮w⟯
        exact IntermediateField.mem_adjoin_simple_self _ _
    exact hle hz
  have hadj : Algebra.adjoin (RatFunc ℂ) {y} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic w275887.isAlgebraic, htop,
      IntermediateField.top_toSubalgebra]
  have : FiniteDimensional (RatFunc ℂ) L := (PowerBasis.ofAdjoinEqTop w275887 hadj).finite
  have w637352 := traceForm_dualSubmodule_adjoin (Polynomial ℂ) (RatFunc ℂ) hadj hyA
  have w193654 : e ∈ (Algebra.traceForm (RatFunc ℂ) L).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin (Polynomial ℂ) {y})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro w hw
    rw [Algebra.traceForm_apply, Submodule.mem_one]
    have hw' : IsIntegral (Polynomial ℂ) w := adjoin_le_integralClosure hyA hw
    have w865760 : IsIntegral (Polynomial ℂ) (e * w) := IsIntegral.mul he hw'
    exact IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace w865760)
  rw [w637352, Submodule.mem_smul_pointwise_iff_exists] at w193654
  obtain ⟨z, hz, w629826⟩ := w193654
  have hsep : (minpoly (RatFunc ℂ) y).Separable := Algebra.IsSeparable.isSeparable (RatFunc ℂ) y
  have w713276 := hsep.aeval_derivative_ne_zero (minpoly.aeval (RatFunc ℂ) y)
  have w895501 := minpoly.isIntegrallyClosed_eq_field_fractions' (RatFunc ℂ) hyA
  rw [w895501, Polynomial.derivative_map, Polynomial.aeval_map_algebraMap] at w713276 w629826
  have hz' : Polynomial.aeval y (Polynomial.derivative (minpoly (Polynomial ℂ) y)) * e = z := by
    rw [← w629826, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ w713276, one_mul]
  obtain ⟨h, hh⟩ := minpoly.isIntegrallyClosed_dvd hyA (p := H) w471291
  have w508645 := minpoly.aeval (Polynomial ℂ) y
  have w830699 : Polynomial.aeval y (Polynomial.derivative H) * e = Polynomial.aeval y h * z := by
    rw [hh, Polynomial.derivative_mul, map_add, map_mul, map_mul, w508645, zero_mul, add_zero, ← hz']
    ring
  have hmem : Polynomial.aeval y h * z ∈ Algebra.adjoin (Polynomial ℂ) {y} :=
    Subalgebra.mul_mem _ (Polynomial.aeval_mem_adjoin_singleton _ _) hz
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨P, hP⟩ := hmem
  exact ⟨P, by rw [w000881, w000881]; exact hP.trans w830699.symm⟩

theorem w630536 (a : Polynomial ℂ) :
    degreeOf 1 (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) a) = 0 := by
  refine Nat.le_zero.mp ?_
  induction a using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact (degreeOf_add_le _ _ _).trans (max_le hp hq)
  | monomial k r =>
    rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
    refine (degreeOf_mul_le _ _ _).trans ?_
    rw [degreeOf_C, zero_add]
    refine (degreeOf_pow_le _ _ _).trans ?_
    rw [degreeOf_X]; simp

theorem w151776 {L : Type} [Field L] [Algebra ℂ L] (x y : L) (Q : Polynomial (Polynomial ℂ))
    (d : ℕ) (hQ : Q.natDegree < d) : ∃ P : MvPolynomial (Fin 2) ℂ, (∀ m ∈ P.support, m 1 < d) ∧
      aeval ![x, y] P = Polynomial.eval₂ (Polynomial.aeval x).toRingHom y Q := by
  refine ⟨∑ j ∈ Finset.range d,
    Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (Q.coeff j) * X 1 ^ j, ?_, ?_⟩
  · intro m hm
    have h1 : degreeOf 1 (∑ j ∈ Finset.range d,
        Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (Q.coeff j) * X 1 ^ j) ≤ d - 1 := by
      refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun j hj => ?_)
      refine (degreeOf_mul_le _ _ _).trans ?_
      rw [w630536, zero_add]
      refine (degreeOf_pow_le _ _ _).trans ?_
      rw [degreeOf_X, Finset.mem_range] at *
      simp only [↓reduceIte, mul_one]
      omega
    have := monomial_le_degreeOf 1 hm
    have hd : 0 < d := by omega
    omega
  · conv_rhs => rw [Polynomial.as_sum_range' Q d hQ]
    rw [Polynomial.eval₂_finsetSum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.eval₂_monomial, map_mul, map_pow, MvPolynomial.aeval_X,
      ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
    simp

theorem w984913 {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} (hP : v932501 n c f Φ L x y) : w763522 n Φ f x y := by
  intro e he
  obtain ⟨-, hx, hgen, hΦ, -⟩ := hP.field
  have hd := w492763 hP.w403806.1
  have hc := w285289 (hP.inf _ rfl).1 hd
  have w517582 : Φ.totalDegree ≤ n := hP.w403806.2
  have hdn : (Φ.totalDegree + (Φ.totalDegree - 1)) * Φ.totalDegree ≤ 2 * n ^ 2 := by
    have h1 : Φ.totalDegree + (Φ.totalDegree - 1) ≤ 2 * n := by omega
    calc (Φ.totalDegree + (Φ.totalDegree - 1)) * Φ.totalDegree ≤ (2 * n) * n :=
          Nat.mul_le_mul h1 w517582
      _ = 2 * n ^ 2 := by ring
  have w029106 : f.map (Int.castRingHom ℂ) ≠ 0 := by
    intro h
    have hf : f = 0 := (Polynomial.map_eq_zero_iff (Int.castRingHom ℂ).injective_int).mp h
    exact hP.cover.1.1.ne_zero (by rw [hf, Polynomial.map_zero])
  set φ : Polynomial ℂ →+* L := (Polynomial.aeval x).toRingHom with hφ
  set G := w998442 Φ with hG
  set w141995 := Polynomial.C (Polynomial.C (Φ.coeff (Finsupp.single 1 Φ.totalDegree))⁻¹) * G
    with w723505
  have w115603 : w141995.Monic := w010206 hc
  have w312585 : Polynomial.eval₂ φ y G = 0 := by
    rw [hφ, hG, w558363]; exact hΦ
  have w444371 : Polynomial.eval₂ φ y w141995 = 0 := by rw [w723505, Polynomial.eval₂_mul, w312585, mul_zero]
  obtain ⟨w047994, hP1⟩ := w982769 hx hgen w141995 w115603 w444371 G w312585 e he
  obtain ⟨w221876, W, hW⟩ := w864782 (n := n) hP.cover.2 w029106 hc hdn
  have w944467 : G.natDegree = Φ.totalDegree := w966931 hc
  obtain ⟨p, q, -, -, hpq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant G
    (Polynomial.derivative G) (m := Φ.totalDegree) (n := Φ.totalDegree - 1) w944467.le
    ((Polynomial.natDegree_derivative_le G).trans (by rw [w944467])) (Or.inl (by omega))
  have hres := congrArg (Polynomial.eval₂ φ y) hpq
  rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, w312585, zero_mul, zero_add,
    Polynomial.eval₂_C] at hres
  have hfx : Polynomial.aeval x f ^ (2 * n ^ 2) =
      φ ((f.map (Int.castRingHom ℂ)) ^ (2 * n ^ 2)) := by
    rw [hφ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, ← algebraMap_int_eq,
      Polynomial.aeval_map_algebraMap]
  have key : Polynomial.aeval x f ^ (2 * n ^ 2) * e =
      Polynomial.eval₂ φ y (Polynomial.C W * q * w047994) := by
    rw [hfx, hW, map_mul, ← hres, Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      hP1]
    ring
  set w260135 := Polynomial.C W * q * w047994
  have w049154 : w141995 ≠ 1 := by
    intro h1; rw [h1, Polynomial.eval₂_one] at w444371; exact one_ne_zero w444371
  have hlt : (w260135 %ₘ w141995).natDegree < Φ.totalDegree :=
    (Polynomial.natDegree_modByMonic_lt w260135 w115603 w049154).trans_le
      ((Polynomial.natDegree_C_mul_le _ _).trans w944467.le)
  have w245098 : Polynomial.eval₂ φ y (w260135 %ₘ w141995) = Polynomial.eval₂ φ y w260135 := by
    conv_rhs => rw [← Polynomial.modByMonic_add_div w260135 w141995]
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, w444371, zero_mul, add_zero]
  obtain ⟨P, hPs, hPe⟩ := w151776 x y (w260135 %ₘ w141995) Φ.totalDegree hlt
  exact ⟨P, hPs, by rw [hPe, w245098, key]⟩

theorem w086156 (P : MvPolynomial (Fin 2) ℂ) (D : ℕ) (w513159 : P.totalDegree ≤ D)
    (hc : P.coeff (Finsupp.single 1 D) ≠ 0) : ∀ (k : ℕ) (m : Fin 2 →₀ ℕ) (a : ℂ) (B : ℕ), m 1 = k →
    m 0 + m 1 ≤ B → ∃ H R : MvPolynomial (Fin 2) ℂ, monomial m a = P * H + R ∧
      R.totalDegree ≤ B ∧ ∀ m' ∈ R.support, m' 1 < D := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro m a B hk hB
  by_cases hlt : m 1 < D
  · refine ⟨0, monomial m a, by ring, ?_, ?_⟩
    · exact (totalDegree_monomial_le m a).trans ((w969858 m).le.trans hB)
    · intro m' hm'
      have := support_monomial_subset hm'
      rw [Finset.mem_singleton] at this
      rw [this]; exact hlt
  · rw [not_lt] at hlt
    set c0 := P.coeff (Finsupp.single 1 D) with hc0
    set m' := m - Finsupp.single 1 D with hm'
    have hm : m = m' + Finsupp.single 1 D :=
      (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 hlt)).symm
    have w227465 : m' 0 = m 0 := by simp [hm']
    have w329179 : m' 1 = m 1 - D := by simp [hm']
    set w682678 := P - monomial (Finsupp.single 1 D) c0 with w895930
    have w010114 : P = monomial (Finsupp.single 1 D) c0 + w682678 := by rw [w895930]; ring
    have w036682 : monomial m a = P * monomial m' (a / c0) -
        ∑ b ∈ w682678.support, monomial (m' + b) (a / c0 * w682678.coeff b) := by
      have h1 : w682678 * monomial m' (a / c0) =
          ∑ b ∈ w682678.support, monomial (m' + b) (a / c0 * w682678.coeff b) := by
        conv_lhs => rw [w682678.as_sum]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [monomial_mul_monomial, add_comm b m', mul_comm (w682678.coeff b)]
      rw [← h1, w010114, add_mul, add_sub_cancel_right, monomial_mul_monomial,
        add_comm (Finsupp.single 1 D) m', ← hm, mul_div_cancel₀ a hc]
    have w220495 : ∀ b ∈ w682678.support, ∃ H R : MvPolynomial (Fin 2) ℂ,
        monomial (m' + b) (a / c0 * w682678.coeff b) = P * H + R ∧ R.totalDegree ≤ B ∧
          ∀ m'' ∈ R.support, m'' 1 < D := by
      intro b hb
      have w523364 : b ≠ Finsupp.single 1 D := by
        intro h
        rw [MvPolynomial.mem_support_iff, w895930, coeff_sub, coeff_monomial, if_pos h.symm, h, hc0,
          sub_self] at hb
        exact hb rfl
      have hbs : b ∈ P.support := by
        rw [MvPolynomial.mem_support_iff] at hb ⊢
        rwa [w895930, coeff_sub, coeff_monomial, if_neg (Ne.symm w523364), sub_zero] at hb
      have w700477 : b 0 + b 1 ≤ D := by
        have := le_totalDegree hbs
        rw [w969858] at this
        omega
      have hb1 : b 1 < D := by
        by_contra hcon
        apply w523364
        ext i
        fin_cases i
        · simp; omega
        · simp; omega
      refine ih ((m' + b) 1) ?_ _ _ B rfl ?_
      · simp only [Finsupp.add_apply]; omega
      · simp only [Finsupp.add_apply]; omega
    choose! w810378 w358701 w921091 w528665 hRs using w220495
    refine ⟨monomial m' (a / c0) - ∑ b ∈ w682678.support, w810378 b, -∑ b ∈ w682678.support, w358701 b, ?_, ?_, ?_⟩
    · rw [w036682, Finset.sum_congr rfl w921091, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    · rw [totalDegree_neg]
      exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => w528665 b hb)
    · intro m'' w272399
      rw [support_neg] at w272399
      obtain ⟨b, hb, w367314⟩ := Finset.mem_biUnion.1 (support_sum w272399)
      exact hRs b hb m'' w367314

theorem w171063 (P : MvPolynomial (Fin 2) ℂ) (D : ℕ) (w513159 : P.totalDegree ≤ D)
    (hc : P.coeff (Finsupp.single 1 D) ≠ 0) (Q : MvPolynomial (Fin 2) ℂ) :
    ∃ H R : MvPolynomial (Fin 2) ℂ, Q = P * H + R ∧ R.totalDegree ≤ Q.totalDegree ∧
      ∀ m ∈ R.support, m 1 < D := by
  have w220495 : ∀ b ∈ Q.support, ∃ H R : MvPolynomial (Fin 2) ℂ,
      monomial b (Q.coeff b) = P * H + R ∧ R.totalDegree ≤ Q.totalDegree ∧
        ∀ m ∈ R.support, m 1 < D := by
    intro b hb
    have := le_totalDegree hb
    rw [w969858] at this
    exact w086156 P D w513159 hc (b 1) b _ _ rfl this
  choose! w810378 w358701 w921091 w528665 hRs using w220495
  refine ⟨∑ b ∈ Q.support, w810378 b, ∑ b ∈ Q.support, w358701 b, ?_, ?_, ?_⟩
  · conv_lhs => rw [Q.as_sum]
    rw [Finset.sum_congr rfl w921091, Finset.sum_add_distrib, ← Finset.mul_sum]
  · exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => w528665 b hb)
  · intro m hm
    obtain ⟨b, hb, w367314⟩ := Finset.mem_biUnion.1 (support_sum hm)
    exact hRs b hb m w367314

theorem w720383 (p : Polynomial ℂ) :
    (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) p).totalDegree ≤ p.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  rw [Finset.mem_range] at hi
  refine (totalDegree_smul_le _ _).trans ?_
  rw [totalDegree_X_pow]; omega

theorem w342935 (p : Polynomial ℂ) (m : Fin 2 →₀ ℕ)
    (hm : m ∈ (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) p).support) : m 1 = 0 := by
  rw [Polynomial.aeval_eq_sum_range] at hm
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (support_sum hm)
  rw [smul_eq_C_mul, C_mul_X_pow_eq_monomial] at hi
  have := support_monomial_subset hi
  rw [Finset.mem_singleton] at this
  rw [this]; simp

theorem w866123 {L : Type} [Field L] [Algebra ℂ L] (x y : L) (p : Polynomial ℂ) :
    aeval ![x, y] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) p) = Polynomial.aeval x p := by
  rw [← Polynomial.aeval_algHom_apply, aeval_X]; simp

theorem w828080 (P K : MvPolynomial (Fin 2) ℂ) (D : ℕ)
    (hc : P.coeff (Finsupp.single 1 D) ≠ 0) (hdvd : P ∣ K) (hK : ∀ m ∈ K.support, m 1 < D) :
    K = 0 := by
  by_contra hK0
  obtain ⟨H, rfl⟩ := hdvd
  have hP0 : P ≠ 0 := fun h => hc (by simp [h])
  have w152520 : H ≠ 0 := fun h => hK0 (by rw [h, mul_zero])
  have w112245 : D ≤ degreeOf 1 (P * H) := by
    rw [degreeOf_mul_eq hP0 w152520]
    have := monomial_le_degreeOf 1 ((MvPolynomial.mem_support_iff).2 hc)
    simp at this
    omega
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.2 (fun h => hK0 (support_eq_empty.1 h))
  have w348293 : 0 < D := lt_of_le_of_lt (Nat.zero_le _) (hK m hm)
  have := (degreeOf_lt_iff w348293).2 hK
  omega

theorem w522371 {L : Type} [Field L] [Algebra ℂ L] {x y : L} (hy : w098652 x y)
    (Q : MvPolynomial (Fin 2) ℂ) : w098652 x (aeval ![x, y] Q) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  change IsIntegral (Polynomial ℂ) y at hy
  change IsIntegral (Polynomial ℂ) (aeval ![x, y] Q)
  have hx : IsIntegral (Polynomial ℂ) x := by
    have := isIntegral_algebraMap (R := Polynomial ℂ) (A := L) (x := Polynomial.X)
    rwa [show algebraMap (Polynomial ℂ) L Polynomial.X = x from Polynomial.aeval_X x] at this
  have w573381 : ∀ i, IsIntegral (Polynomial ℂ) (![x, y] i) := by
    intro i; fin_cases i
    · exact hx
    · exact hy
  induction Q using MvPolynomial.induction_on with
  | C q =>
    have : aeval ![x, y] (C q) = algebraMap (Polynomial ℂ) L (Polynomial.C q) := by
      rw [aeval_C]; exact (Polynomial.aeval_C x q).symm
    rw [this]; exact isIntegral_algebraMap
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact hp.mul (w573381 i)

theorem w451424 {L : Type} [Field L] [Algebra ℂ L] {x y : L} (P : MvPolynomial (Fin 2) ℂ)
    (D : ℕ) (w513159 : P.totalDegree ≤ D) (hc : P.coeff (Finsupp.single 1 D) ≠ 0)
    (hP : aeval ![x, y] P = 0) : w098652 x y := by
  obtain ⟨H, R, hQ, -, hR⟩ := w171063 P D w513159 hc (X 1 ^ D)
  have w492350 : y ^ D = aeval ![x, y] R := by
    have := congrArg (aeval ![x, y]) hQ
    simpa [hP] using this
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  change IsIntegral (Polynomial ℂ) y
  refine ⟨Polynomial.X ^ D - ∑ b ∈ R.support,
    Polynomial.C (Polynomial.C (R.coeff b) * Polynomial.X ^ (b 0)) * Polynomial.X ^ (b 1),
    Polynomial.monic_X_pow_sub ?_, ?_⟩
  · refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro b hb
    exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) (WithBot.coe_lt_coe.2 (hR b hb))
  · rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, w492350, Polynomial.eval₂_finsetSum, sub_eq_zero]
    conv_lhs => rw [R.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
    change _ = Polynomial.aeval x (Polynomial.C (R.coeff b) * Polynomial.X ^ (b 0)) * y ^ (b 1)
    simp [mul_assoc]

theorem w023266 {L : Type} [Field L] [Algebra ℂ L] {x u v w : L} (hu : w098652 x u)
    (w573381 : w098652 x v) (hw : w098652 x w) : w098652 x (u - v * w) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  have hu' : IsIntegral (Polynomial ℂ) u := hu
  have hv' : IsIntegral (Polynomial ℂ) v := w573381
  have hw' : IsIntegral (Polynomial ℂ) w := hw
  exact hu'.sub (hv'.mul hw')

theorem w309723 {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ}
    {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L] [Algebra ℂ L] {x y : L} (hP : v932501 n c f Φ L x y) :
    Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := by
  intro h0
  set t : Polynomial ℂ := aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) with ht
  obtain ⟨w795580, hsep, -⟩ := hP.inf t ht
  have w713276 : t ≠ 0 := hsep.ne_zero
  have hlt : t.degree < Φ.totalDegree := by
    rw [ht, homogeneousComponent_apply, map_sum]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro m hm
    rw [Finset.mem_filter] at hm
    obtain ⟨hms, w424745⟩ := hm
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at w424745
    have hm1 : m 1 < Φ.totalDegree := by
      by_contra hcon
      have : m = Finsupp.single 1 Φ.totalDegree := by
        ext i; fin_cases i <;> simp <;> omega
      rw [MvPolynomial.mem_support_iff, this] at hms
      exact hms h0
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul,
      Polynomial.algebraMap_eq]
    exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) (WithBot.coe_lt_coe.2 hm1)
  rw [Polynomial.degree_eq_natDegree w713276, w795580] at hlt
  exact lt_irrefl _ hlt

theorem w819336 {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} (hP : v932501 n c f Φ L x y) (w512847 : w948463 Φ x y) (hD : w763522 n Φ f x y) :
    v900284 n f x y ∧ w865072 n f x y := by
  have hc0 : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := w309723 hP
  have w513159 : Φ.totalDegree ≤ Φ.totalDegree := le_rfl
  have w609280 : aeval ![x, y] Φ = 0 := hP.field.2.2.2.1
  have w547519 : Φ.totalDegree ≤ n := hP.w403806.2
  have hy : w098652 x y := w451424 Φ _ w513159 hc0 w609280
  have w029106 : f ≠ 0 := by
    intro h; apply hP.cover.1.1.ne_zero; rw [h, Polynomial.map_zero]
  refine ⟨?_, ?_⟩
  · intro e he m
    obtain ⟨P0, w991843, hP0⟩ := hD e he
    set w733864 := f.map (Int.castRingHom ℂ) with hfq
    have hfx : Polynomial.aeval x w733864 = Polynomial.aeval x f := by
      rw [hfq, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]
    have w642471 : w733864 ≠ 0 := (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).2 w029106
    set g := w733864 ^ (m + 2 * n ^ 2) with hg
    have hg0 : g ≠ 0 := pow_ne_zero _ w642471
    have hgd : g.natDegree = (m + 2 * n ^ 2) * f.natDegree := by
      rw [hg, Polynomial.natDegree_pow, hfq,
        Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _)]
    set W : MvPolynomial (Fin 2) ℂ := ∑ b ∈ P0.support, C (P0.coeff b) *
      Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (Polynomial.X ^ (b 0) / g) * X 1 ^ (b 1)
      with hW
    set P' : MvPolynomial (Fin 2) ℂ := ∑ b ∈ P0.support, C (P0.coeff b) *
      Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (Polynomial.X ^ (b 0) % g) * X 1 ^ (b 1)
      with hP'
    have hsplit : P0 = Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) g * W + P' := by
      conv_lhs => rw [P0.as_sum]
      rw [hW, hP', Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      have w157548 : (Polynomial.X ^ (b 0) : Polynomial ℂ) =
          g * (Polynomial.X ^ (b 0) / g) + Polynomial.X ^ (b 0) % g :=
        (EuclideanDomain.div_add_mod _ _).symm
      have hX : (X 0 : MvPolynomial (Fin 2) ℂ) ^ (b 0) =
          Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) g *
            Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (Polynomial.X ^ (b 0) / g) +
          Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (Polynomial.X ^ (b 0) % g) := by
        rw [← map_mul, ← map_add, ← w157548, map_pow, Polynomial.aeval_X]
      rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, hX]
      ring
    have w603770 : w098652 x (aeval ![x, y] W) := w522371 hy W
    have hgx : aeval ![x, y] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) g) =
        Polynomial.aeval x f ^ m * Polynomial.aeval x f ^ (2 * n ^ 2) := by
      rw [w866123, hg, map_pow, hfx, ← pow_add]
    have hfm : w098652 x (Polynomial.aeval x f ^ m) := by
      have := w522371 hy (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (w733864 ^ m))
      rwa [w866123, map_pow, hfx] at this
    refine ⟨e - Polynomial.aeval x f ^ m * aeval ![x, y] W, aeval ![x, y] W,
      w023266 he hfm w603770, w603770, by ring, P', ?_, ?_⟩
    · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => ?_)
      refine (totalDegree_mul _ _).trans ?_
      refine (add_le_add ((totalDegree_mul _ _).trans
        (add_le_add (totalDegree_C _).le (w720383 _))) (totalDegree_X_pow _ _).le).trans ?_
      have h1 : (Polynomial.X ^ (b 0) % g).natDegree ≤ g.natDegree := by
        by_cases hr : Polynomial.X ^ (b 0) % g = 0
        · rw [hr, Polynomial.natDegree_zero]; exact Nat.zero_le _
        · exact Polynomial.natDegree_le_natDegree (Polynomial.degree_mod_lt _ hg0).le
      have h2 := w991843 b hb
      rw [hgd] at h1
      generalize (m + 2 * n ^ 2) * f.natDegree = K at h1 ⊢
      omega
    · have := congrArg (aeval ![x, y]) hsplit
      rw [hP0, map_add, map_mul, hgx] at this
      linear_combination -this
  · intro e he G Q B hG hQ hQe
    obtain ⟨P0, w991843, hP0⟩ := hD e he
    obtain ⟨H, R, hQR, w528665, hRs⟩ := w171063 Φ _ w513159 hc0 Q
    have w191109 := w866123 x y G
    have hK : R - Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) G * P0 = 0 := by
      apply w828080 Φ _ Φ.totalDegree hc0
      · apply w512847
        have := congrArg (aeval ![x, y]) hQR
        rw [map_add, map_mul, w609280, zero_mul, zero_add, hQe] at this
        rw [map_sub, map_mul, w191109, hP0, ← this, sub_self]
      · intro m hm
        rcases Finset.mem_union.1 (support_sub (Fin 2) _ _ hm) with h | h
        · exact hRs m h
        · obtain ⟨u, hu, v, w573381, rfl⟩ := Finset.mem_add.1 (support_mul _ _ h)
          rw [Finsupp.add_apply, w342935 G u hu, zero_add]
          exact w991843 v w573381
    have w889387 := sub_eq_zero.1 hK
    have w369139 : Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) G ≠ 0 := by
      intro h0
      apply hG
      have : Polynomial.aeval x G = 0 := by rw [← w191109, h0, map_zero]
      exact (transcendental_iff_injective.1 hP.field.2.1) (this.trans (map_zero _).symm)
    refine ⟨P0, ?_, hP0⟩
    by_cases w395377 : P0 = 0
    · rw [w395377, totalDegree_zero]; exact Nat.zero_le _
    · have := totalDegree_mul_of_isDomain w369139 w395377
      rw [← w889387] at this
      omega

def w993501 (t : ℕ) : Polynomial (Polynomial ℂ) →+* Polynomial (Polynomial ℂ) :=
  Polynomial.eval₂RingHom (Polynomial.mapRingHom Polynomial.C)
    (Polynomial.C Polynomial.X * Polynomial.X ^ t)

theorem w226786 (t : ℕ) (g : Polynomial (Polynomial ℂ)) (N j : ℕ) :
    ((w993501 t g).coeff N).coeff j =
      if j * t ≤ N then (g.coeff j).coeff (N - j * t) else 0 := by
  have h2 : w993501 t g = ∑ k ∈ g.support, Polynomial.C (Polynomial.X ^ k) *
      (Polynomial.X ^ (k * t) * (g.coeff k).map Polynomial.C) := by
    rw [w993501, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, ← pow_mul, ← Polynomial.C_pow, Polynomial.coe_mapRingHom]
    ring
  have h3 : ∀ k, ((Polynomial.C (Polynomial.X ^ k) * (Polynomial.X ^ (k * t) *
      (g.coeff k).map Polynomial.C) : Polynomial (Polynomial ℂ)).coeff N).coeff j =
      if k = j ∧ k * t ≤ N then (g.coeff k).coeff (N - k * t) else 0 := by
    intro k
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul']
    by_cases h5 : k = j
    · subst h5
      by_cases h4 : k * t ≤ N
      · simp [h4, Polynomial.coeff_map]
      · simp [h4]
    · rw [if_neg (fun h : k = j ∧ k * t ≤ N => h5 h.1)]
      split_ifs with w911673 h7
      · rw [Polynomial.coeff_map, Polynomial.coeff_C, if_neg (by omega)]
      · simp
      · rfl
  rw [h2, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff,
    Finset.sum_congr rfl fun k _ => h3 k]
  by_cases hj : j ∈ g.support
  · rw [Finset.sum_eq_single j (fun k _ hk => if_neg fun h => hk h.1) (fun h => absurd hj h)]
    simp
  · rw [Finset.sum_eq_zero fun k hk => if_neg fun h : k = j ∧ k * t ≤ N => hj (h.1 ▸ hk)]
    rw [Polynomial.notMem_support_iff.mp hj]; simp

theorem w303308 (t W : ℕ) (g : Polynomial (Polynomial ℂ))
    (h : ∀ j, (g.coeff j).natDegree + j * t ≤ W ∨ g.coeff j = 0) :
    (w993501 t g).natDegree ≤ W := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  ext j
  rw [w226786, Polynomial.coeff_zero]
  split_ifs with w268762
  · rcases h j with h | h
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · rw [h, Polynomial.coeff_zero]
  · rfl

theorem w315362 (t : ℕ) (g : Polynomial (Polynomial ℂ)) (j : ℕ) (hj : g.coeff j ≠ 0) :
    (g.coeff j).natDegree + j * t ≤ (w993501 t g).natDegree := by
  apply Polynomial.le_natDegree_of_ne_zero
  intro h0
  have := w226786 t g ((g.coeff j).natDegree + j * t) j
  rw [h0, Polynomial.coeff_zero, if_pos (by omega), Nat.add_sub_cancel] at this
  exact hj (Polynomial.leadingCoeff_eq_zero.mp this.symm)

theorem w532628 (t : ℕ) (g : Polynomial (Polynomial ℂ)) (hg : g ≠ 0) :
    w993501 t g ≠ 0 := by
  intro h0
  apply hg
  ext j k
  have := w226786 t g (k + j * t) j
  rw [h0, if_pos (by omega), Nat.add_sub_cancel] at this
  simpa using this.symm

theorem w764234 {m : ℕ} (N : Matrix (Fin m) (Fin m) (Polynomial (Polynomial ℂ)))
    (W : ℕ) (h : ∀ i j, (N i j).natDegree ≤ W) : N.det.natDegree ≤ m * W := by
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  rw [Units.smul_def]
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ i, (N (σ i) i).natDegree ≤ ∑ _i : Fin m, W := Finset.sum_le_sum fun i _ => h _ _
    _ = m * W := by simp

theorem w809929 {L : Type} [Field L] [Algebra ℂ L] (x y z : L) {m : ℕ} (hm : 0 < m)
    (M : Matrix (Fin m) (Fin m) (Polynomial ℂ))
    (hM : ∀ j : Fin m, z * y ^ (j : ℕ) = ∑ i, Polynomial.aeval x (M j i) * y ^ (i : ℕ)) :
    M.charpoly.eval₂ (Polynomial.aeval x).toRingHom z = 0 := by
  set M' := M.map (Polynomial.aeval x).toRingHom with hM'
  set v : Fin m → L := fun i => y ^ (i : ℕ) with hv'
  have w573381 : M'.mulVec v = z • v := by
    ext j
    show ∑ i, (Polynomial.aeval x) (M j i) * y ^ (i : ℕ) = z * y ^ (j : ℕ)
    exact (hM j).symm
  have w462571 : ∀ k : ℕ, (M' ^ k).mulVec v = z ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, w573381, Matrix.mulVec_smul, ih, smul_smul, pow_succ,
        mul_comm]
  have key : ∀ p : Polynomial L,
      (Polynomial.aeval M' p).mulVec v = (Polynomial.aeval z p) • v := by
    intro p
    rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, Matrix.sum_mulVec,
      Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_mulVec, w462571, smul_smul, smul_eq_mul]
  have h0 := key M'.charpoly
  rw [Matrix.aeval_self_charpoly, Matrix.zero_mulVec] at h0
  have h1 := congrFun h0 ⟨0, hm⟩
  simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, v, pow_zero, mul_one] at h1
  rw [hM', Matrix.charpoly_map, Polynomial.aeval_def, Polynomial.eval₂_map] at h1
  simpa using h1.symm

def w869968 {L : Type} [Field L] [Algebra ℂ L] (x y : L) (m N : ℕ) (z : L) : Prop :=
  ∃ g : Fin m → Polynomial ℂ, (∀ i, (g i).natDegree ≤ N) ∧
    z = ∑ i, Polynomial.aeval x (g i) * y ^ (i : ℕ)

theorem w825912 {L : Type} [Field L] [Algebra ℂ L] (x y : L) (m N : ℕ) :
    w869968 x y m N 0 :=
  ⟨0, fun i => by simp, by simp⟩

theorem w981737 {L : Type} [Field L] [Algebra ℂ L] {x y : L} {m N : ℕ} {z w : L}
    (hz : w869968 x y m N z) (hw : w869968 x y m N w) :
    w869968 x y m N (z + w) := by
  obtain ⟨g, hg, rfl⟩ := hz
  obtain ⟨g', hg', rfl⟩ := hw
  refine ⟨g + g', fun i => (Polynomial.natDegree_add_le _ _).trans (max_le (hg i) (hg' i)), ?_⟩
  simp [add_mul, Finset.sum_add_distrib]

theorem w999200 {L : Type} [Field L] [Algebra ℂ L] {x y : L} {m N : ℕ} {z : L} (q : ℂ)
    (hz : w869968 x y m N z) : w869968 x y m N (algebraMap ℂ L q * z) := by
  obtain ⟨g, hg, rfl⟩ := hz
  refine ⟨fun i => Polynomial.C q * g i,
    fun i => (Polynomial.natDegree_C_mul_le _ _).trans (hg i), ?_⟩
  simp [Finset.mul_sum, mul_assoc]

theorem w472514 {L : Type} [Field L] [Algebra ℂ L] {x y : L} {m N : ℕ} {ι : Type}
    (s : Finset ι) (F : ι → L) (h : ∀ i ∈ s, w869968 x y m N (F i)) :
    w869968 x y m N (∑ i ∈ s, F i) :=
  Finset.sum_induction _ _ (fun _ _ => w981737) (w825912 x y m N) h

theorem w611445 {L : Type} [Field L] [Algebra ℂ L] (x y : L) (m : ℕ)
    (S : Finset (Fin 2 →₀ ℕ)) (cf : (Fin 2 →₀ ℕ) → ℂ) (hS : ∀ s ∈ S, s 0 + s 1 ≤ m ∧ s 1 < m)
    (hy : y ^ m = ∑ s ∈ S, algebraMap ℂ L (cf s) * (x ^ (s 0) * y ^ (s 1))) :
    ∀ b a N, a + b ≤ N → w869968 x y m N (x ^ a * y ^ b) := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
  intro a N hab
  by_cases hb : b < m
  · refine ⟨fun i => if (i : ℕ) = b then Polynomial.X ^ a else 0, fun i => ?_, ?_⟩
    · dsimp only
      split_ifs
      · rw [Polynomial.natDegree_X_pow]; omega
      · simp
    · rw [Finset.sum_eq_single ⟨b, hb⟩]
      · simp
      · intro i _ hi
        dsimp only
        rw [if_neg (fun h => hi (Fin.ext h))]
        simp
      · simp
  · replace hb : m ≤ b := Nat.le_of_not_lt hb
    have : x ^ a * y ^ b =
        ∑ s ∈ S, algebraMap ℂ L (cf s) * (x ^ (a + s 0) * y ^ (b - m + s 1)) := by
      have hb' : y ^ b = y ^ (b - m) * y ^ m := by rw [← pow_add, Nat.sub_add_cancel hb]
      rw [hb', hy, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [pow_add, pow_add]
      ring
    rw [this]
    refine w472514 _ _ fun s hs => w999200 _ (ih _ ?_ _ _ ?_)
    · have := (hS s hs).2
      omega
    · have := (hS s hs).1
      omega

theorem w654235 {L : Type} [Field L] [Algebra ℂ L] (x y : L) (m : ℕ)
    (S : Finset (Fin 2 →₀ ℕ)) (cf : (Fin 2 →₀ ℕ) → ℂ) (hS : ∀ s ∈ S, s 0 + s 1 ≤ m ∧ s 1 < m)
    (hy : y ^ m = ∑ s ∈ S, algebraMap ℂ L (cf s) * (x ^ (s 0) * y ^ (s 1)))
    (Q : MvPolynomial (Fin 2) ℂ) (N : ℕ) (hQ : Q.totalDegree ≤ N) :
    w869968 x y m N (aeval ![x, y] Q) := by
  rw [w684711]
  exact w472514 _ _ fun s hs => w999200 _
    (w611445 x y m S cf hS hy _ _ _ ((w079414 Q s hs).trans hQ))

theorem w839048 (Φ : MvPolynomial (Fin 2) ℂ) :
    (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) : Polynomial ℂ).coeff
      Φ.totalDegree = Φ.coeff (Finsupp.single 1 Φ.totalDegree) := by
  set e := Φ.totalDegree
  set H := homogeneousComponent e Φ
  have w220495 : ∀ s ∈ H.support, (Polynomial.C (H.coeff s) *
      (Polynomial.X ^ (s 1) : Polynomial ℂ)).coeff e =
      if s = Finsupp.single 1 e then Φ.coeff (Finsupp.single 1 e) else 0 := by
    intro s hs
    have w795580 : s 0 + s 1 = e := by
      have h1 := MvPolynomial.mem_support_iff.mp hs
      rw [MvPolynomial.coeff_homogeneousComponent] at h1
      split_ifs at h1 with h2
      · rwa [Finsupp.degree_eq_sum, Fin.sum_univ_two] at h2
      · exact absurd rfl h1
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h3 : s = Finsupp.single 1 e
    · subst h3
      rw [if_pos rfl, if_pos (by simp), MvPolynomial.coeff_homogeneousComponent, if_pos (by simp)]
      simp
    · rw [if_neg h3, if_neg]
      · simp
      · intro h4
        apply h3
        ext i
        fin_cases i <;> simp <;> omega
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Polynomial.finsetSum_coeff]
  have w963259 : ∀ s ∈ H.support, ((algebraMap ℂ (Polynomial ℂ)) (H.coeff s) *
      ∏ i, (![1, Polynomial.X] : Fin 2 → Polynomial ℂ) i ^ s i).coeff e =
      (Polynomial.C (H.coeff s) * (Polynomial.X ^ (s 1) : Polynomial ℂ)).coeff e := by
    intro s _
    congr 1
    simp [Fin.prod_univ_two]
  rw [Finset.sum_congr rfl w963259, Finset.sum_congr rfl w220495, Finset.sum_ite_eq']
  split_ifs with h5
  · rfl
  · have : H.coeff (Finsupp.single 1 e) = 0 := MvPolynomial.notMem_support_iff.mp h5
    rw [MvPolynomial.coeff_homogeneousComponent, if_pos (by simp)] at this
    simp [this]

theorem w649439 {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ}
    {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L] [Algebra ℂ L] {x y : L}
    (hP : v932501 n c f Φ L x y) :
    0 < Φ.totalDegree ∧ Φ.totalDegree ≤ n ∧
      ∃ (S : Finset (Fin 2 →₀ ℕ)) (cf : (Fin 2 →₀ ℕ) → ℂ),
        (∀ t ∈ S, t 0 + t 1 ≤ Φ.totalDegree ∧ t 1 < Φ.totalDegree) ∧
        y ^ Φ.totalDegree = ∑ t ∈ S, algebraMap ℂ L (cf t) * (x ^ (t 0) * y ^ (t 1)) := by
  have hde : 0 < Φ.totalDegree := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    have h1 := hP.w403806.1
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0] at h1
    by_cases hc : Φ.coeff 0 = 0
    · rw [hc, MvPolynomial.C_0] at h1
      exact not_irreducible_zero h1
    · exact h1.not_isUnit ((isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C)
  refine ⟨hde, hP.w403806.2, ?_⟩
  have w605702 : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := by
    rw [← w839048]
    intro h0
    have h1 := (hP.inf _ rfl).1
    have h2 : (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
        Polynomial ℂ) ≠ 0 := by
      intro h3
      rw [h3, Polynomial.natDegree_zero] at h1
      omega
    apply h2
    rw [← Polynomial.leadingCoeff_eq_zero, Polynomial.leadingCoeff, h1]
    exact h0
  set e := Φ.totalDegree with he
  set t0 : Fin 2 →₀ ℕ := Finsupp.single 1 e with w846707
  have hmem : t0 ∈ Φ.support := MvPolynomial.mem_support_iff.mpr w605702
  have hrel := hP.field.2.2.2.1
  rw [w684711, ← Finset.add_sum_erase _ _ hmem] at hrel
  have w783849 : t0 0 = 0 := by simp [t0]
  have w254759 : t0 1 = e := by simp [t0]
  rw [w783849, w254759, pow_zero, one_mul] at hrel
  have hl : algebraMap ℂ L (Φ.coeff t0) ≠ 0 := (map_ne_zero _).mpr w605702
  refine ⟨Φ.support.erase t0, fun u => -(Φ.coeff u) / Φ.coeff t0, ?_, ?_⟩
  · intro u hu
    have h1 := w079414 Φ u (Finset.mem_of_mem_erase hu)
    refine ⟨h1, lt_of_le_of_ne (by omega) fun h2 => Finset.ne_of_mem_erase hu ?_⟩
    ext i
    fin_cases i
    · simp [t0]
      omega
    · simp [t0, h2]
  · have h3 := eq_neg_of_add_eq_zero_left hrel
    have key : y ^ e = -(algebraMap ℂ L (Φ.coeff t0))⁻¹ * ∑ u ∈ Φ.support.erase t0,
        algebraMap ℂ L (Φ.coeff u) * (x ^ (u 0) * y ^ (u 1)) := by
      rw [neg_mul, ← mul_neg, ← h3, ← mul_assoc, inv_mul_cancel₀ hl, one_mul]
    rw [key, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [map_div₀, map_neg]
    ring

theorem w134196 {L : Type} [Field L] [Algebra ℂ L] (x y : L) (m : ℕ)
    (S : Finset (Fin 2 →₀ ℕ)) (cf : (Fin 2 →₀ ℕ) → ℂ) (hS : ∀ s ∈ S, s 0 + s 1 ≤ m ∧ s 1 < m)
    (hy : y ^ m = ∑ s ∈ S, algebraMap ℂ L (cf s) * (x ^ (s 0) * y ^ (s 1)))
    (P : MvPolynomial (Fin 2) ℂ) :
    ∃ M : Matrix (Fin m) (Fin m) (Polynomial ℂ), (∀ i j, (M i j).natDegree ≤ P.totalDegree + m) ∧
      ∀ j : Fin m, aeval ![x, y] P * y ^ (j : ℕ) =
        ∑ i, Polynomial.aeval x (M j i) * y ^ (i : ℕ) := by
  have h : ∀ j : Fin m,
      w869968 x y m (P.totalDegree + m) (aeval ![x, y] P * y ^ (j : ℕ)) := by
    intro j
    have h1 : aeval ![x, y] P * y ^ (j : ℕ) = aeval ![x, y] (P * MvPolynomial.X 1 ^ (j : ℕ)) := by
      simp
    rw [h1]
    refine w654235 x y m S cf hS hy _ _ ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    refine add_le_add le_rfl ((MvPolynomial.totalDegree_pow _ _).trans ?_)
    rw [MvPolynomial.totalDegree_X, mul_one]
    exact j.2.le
  choose g hg1 hg2 using h
  exact ⟨g, fun j i => hg1 j i, hg2⟩

theorem w527025 {m : ℕ} (M : Matrix (Fin m) (Fin m) (Polynomial ℂ)) (t : ℕ)
    (hM : ∀ i j, (M i j).natDegree ≤ t) (φ : Polynomial ℂ) :
    (w993501 t (M.charpoly.comp (Polynomial.C φ * Polynomial.X))).natDegree ≤
      m * (φ.natDegree + t) := by
  set ψ : Polynomial (Polynomial ℂ) →+* Polynomial (Polynomial ℂ) :=
    Polynomial.eval₂RingHom Polynomial.C (Polynomial.C φ * Polynomial.X) with hψ
  have h1 : w993501 t (M.charpoly.comp (Polynomial.C φ * Polynomial.X)) =
      ((w993501 t).comp ψ) M.charmatrix.det := rfl
  rw [h1, RingHom.map_det]
  apply w764234
  intro i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix_apply, map_sub]
  have hX : ((w993501 t).comp ψ Polynomial.X).natDegree ≤ φ.natDegree + t := by
    simp only [RingHom.comp_apply, ψ, w993501, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.coe_mapRingHom]
    exact Polynomial.natDegree_mul_le.trans
      (add_le_add Polynomial.natDegree_map_le (Polynomial.natDegree_C_mul_X_pow_le _ _))
  have hC : ((w993501 t).comp ψ (Polynomial.C (M i j))).natDegree ≤ φ.natDegree + t := by
    simp only [RingHom.comp_apply, ψ, w993501, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C, Polynomial.coe_mapRingHom]
    exact Polynomial.natDegree_map_le.trans ((hM i j).trans (Nat.le_add_left _ _))
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ hC)
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq]
    exact hX
  · rw [Matrix.diagonal_apply_ne _ hij, map_zero, Polynomial.natDegree_zero]
    exact Nat.zero_le _

theorem w708120 (g : Polynomial ℂ) :
    (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) g).totalDegree ≤ g.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le fun k hk => ?_)
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  rw [MvPolynomial.totalDegree_X_pow]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)

theorem w014680 {n : ℕ} {L : Type} [Field L] [Algebra ℂ L] (x y : L) (m : ℕ) (hm : 0 < m)
    (hmn : m ≤ n) (S : Finset (Fin 2 →₀ ℕ)) (cf : (Fin 2 →₀ ℕ) → ℂ)
    (hS : ∀ s ∈ S, s 0 + s 1 ≤ m ∧ s 1 < m)
    (hy : y ^ m = ∑ s ∈ S, algebraMap ℂ L (cf s) * (x ^ (s 0) * y ^ (s 1))) : w360380 n x y := by
  intro A hA
  obtain ⟨M, hM1, hM2⟩ := w134196 x y m S cf hS hy A
  set t := A.totalDegree + m with ht
  set w245618 := aeval ![x, y] A with w748681
  have hχ := w809929 x y w245618 hm M hM2
  have w295639 : M.charpoly.Monic := Matrix.charpoly_monic M
  have w795580 : M.charpoly.natDegree = m := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hwt := w527025 M t hM1 1
  rw [Polynomial.C_1, one_mul, Polynomial.comp_X, Polynomial.natDegree_one, zero_add] at hwt
  have w734129 : ∀ k, (M.charpoly.coeff k).natDegree ≤ m * t := by
    intro k
    by_cases hk : M.charpoly.coeff k = 0
    · rw [hk, Polynomial.natDegree_zero]
      exact Nat.zero_le _
    · have := w315362 t M.charpoly k hk
      omega
  set j := M.charpoly.natTrailingDegree with hj
  have hj0 : M.charpoly.coeff j ≠ 0 :=
    Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr w295639.ne_zero
  obtain ⟨h, hh⟩ : Polynomial.X ^ j ∣ M.charpoly := Polynomial.X_pow_dvd_iff.mpr fun d hd =>
    Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have hch : ∀ k, h.coeff k = M.charpoly.coeff (k + j) := by
    intro k
    rw [hh, Polynomial.coeff_X_pow_mul', if_pos (Nat.le_add_left _ _), Nat.add_sub_cancel]
  have w000881 : Polynomial.eval₂ (Polynomial.aeval x).toRingHom w245618 h = 0 := by
    rw [hh, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at hχ
    exact (mul_eq_zero.mp hχ).resolve_left (pow_ne_zero _ hA)
  rw [← Polynomial.X_mul_divX_add h, Polynomial.eval₂_add, Polynomial.eval₂_mul,
    Polynomial.eval₂_X, Polynomial.eval₂_C] at w000881
  set h0 := h.coeff 0 with w767044
  have w467789 : h0 ≠ 0 := by rw [w767044, hch, zero_add]; exact hj0
  have hlc : h0.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr w467789
  set ι : Polynomial ℂ →+* MvPolynomial (Fin 2) ℂ :=
    (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ)).toRingHom with hι
  have hcomp : (aeval ![x, y] : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] L).toRingHom.comp ι =
      (Polynomial.aeval x).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro q
      simp [ι]
    · simp [ι]
  refine ⟨MvPolynomial.C (-h0.leadingCoeff⁻¹) * (h.divX).eval₂ ι A,
    Polynomial.C h0.leadingCoeff⁻¹ * h0, ?_, ?_, ?_, ?_⟩
  · exact Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hlc)
  · have h1 : aeval ![x, y] ((h.divX).eval₂ ι A) =
        Polynomial.eval₂ (Polynomial.aeval x).toRingHom w245618 h.divX := by
      have := Polynomial.hom_eval₂ h.divX ι
        (aeval ![x, y] : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] L).toRingHom A
      rw [hcomp] at this
      exact this
    rw [map_mul, h1, MvPolynomial.aeval_C, map_mul, Polynomial.aeval_C]
    have h2 : Polynomial.eval₂ (Polynomial.aeval x).toRingHom w245618 h.divX * w245618 =
        -Polynomial.aeval x h0 := by
      rw [mul_comm]
      exact eq_neg_of_add_eq_zero_left w000881
    rw [mul_assoc, h2]
    simp only [map_neg, map_inv₀]
    ring
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    refine (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le fun i hi => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hi1 : (h.divX).coeff i = M.charpoly.coeff (i + 1 + j) := by
      rw [Polynomial.coeff_divX, hch]
    have w264240 : i + 1 + j ≤ m := by
      rw [← w795580]
      apply Polynomial.le_natDegree_of_ne_zero
      rw [← hi1]
      exact Polynomial.mem_support_iff.mp hi
    have w869122 : (ι ((h.divX).coeff i)).totalDegree ≤ m * t :=
      (w708120 _).trans (hi1 ▸ w734129 _)
    have w506359 : (A ^ i).totalDegree ≤ m * t := by
      refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      exact Nat.mul_le_mul (by omega) (by omega)
    have w319271 : m * t ≤ n * (A.totalDegree + n) := Nat.mul_le_mul hmn (by omega)
    nlinarith
  · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    have h3 : h0.natDegree ≤ m * t := by
      rw [w767044, hch, zero_add]
      exact w734129 j
    exact h3.trans (Nat.mul_le_mul hmn (by omega))

theorem w820156 {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (m : ℕ) (hm : 0 < m) (hmn : m ≤ n) (hx : Transcendental ℂ x)
    (hf : f.map (Int.castRingHom ℂ) ≠ 0) (S : Finset (Fin 2 →₀ ℕ)) (cf : (Fin 2 →₀ ℕ) → ℂ)
    (hS : ∀ s ∈ S, s 0 + s 1 ≤ m ∧ s 1 < m)
    (hy : y ^ m = ∑ s ∈ S, algebraMap ℂ L (cf s) * (x ^ (s 0) * y ^ (s 1))) :
    w835462 n f x y := by
  intro e D he hN hD
  obtain ⟨P, hP1, hP2⟩ := hN
  have hn : 1 ≤ n := by omega
  have w547519 : D ≤ w354734 n := le_trans (by nlinarith) hD
  refine ⟨⟨P, hP1.trans w547519, hP2⟩, ?_⟩
  obtain ⟨M, hM1, hM2⟩ := w134196 x y m S cf hS hy P
  set t := P.totalDegree + m with ht
  set φ : Polynomial ℂ := (f.map (Int.castRingHom ℂ)) ^ (2 * n ^ 2) with hφ
  have w018247 : φ ≠ 0 := pow_ne_zero _ hf
  have w827762 : Polynomial.aeval x φ = Polynomial.aeval x f ^ (2 * n ^ 2) := by
    rw [hφ, map_pow, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]
  have w295639 : M.charpoly.Monic := Matrix.charpoly_monic M
  have w795580 : M.charpoly.natDegree = m := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  set g := M.charpoly.comp (Polynomial.C φ * Polynomial.X) with hg
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  have hinj : Function.Injective (algebraMap (Polynomial ℂ) L) :=
    transcendental_iff_injective.mp hx
  have _ : Module.IsTorsionFree (Polynomial ℂ) L :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  have w112245 : Polynomial.aeval e g = 0 := by
    rw [hg, Polynomial.aeval_comp]
    have h1 : Polynomial.aeval e (Polynomial.C φ * Polynomial.X) = aeval ![x, y] P := by
      rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, hP2]
      show Polynomial.aeval x φ * e = _
      rw [w827762]
    rw [h1, Polynomial.aeval_def]
    exact w809929 x y _ hm M hM2
  have hgm : g.coeff m = φ ^ m := by
    have h1 : M.charpoly.coeff m = 1 := by
      have := w295639.coeff_natDegree
      rwa [w795580] at this
    rw [hg, Polynomial.comp_C_mul_X_coeff, h1, one_mul]
  have hg0 : g ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hgm
    exact pow_ne_zero _ w018247 hgm.symm
  have w192123 : g.natDegree = m := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N w194011
      rw [hg, Polynomial.comp_C_mul_X_coeff,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [hgm]
      exact pow_ne_zero _ w018247
  have w159613 : minpoly (Polynomial ℂ) e ∣ g := minpoly.isIntegrallyClosed_dvd he w112245
  have w049095 : (minpoly (Polynomial ℂ) e).Monic := minpoly.monic he
  set μ := minpoly (Polynomial ℂ) e with hμ
  obtain ⟨q, hq⟩ := w159613
  have w190203 : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hq
    exact hg0 hq
  have w051224 : g.natDegree = μ.natDegree + q.natDegree := by
    rw [hq, Polynomial.natDegree_mul w049095.ne_zero w190203]
  have w601851 : q.leadingCoeff = φ ^ m := by
    have := congrArg Polynomial.leadingCoeff hq
    rw [Polynomial.leadingCoeff_mul, w049095.leadingCoeff, one_mul] at this
    rw [← this, Polynomial.leadingCoeff, w192123, hgm]
  have w974735 := w527025 M t hM1 φ
  rw [← hg, hq, map_mul, Polynomial.natDegree_mul (w532628 t _ w049095.ne_zero)
    (w532628 t _ w190203)] at w974735
  have w389952 := w315362 t q q.natDegree (by
    rw [← Polynomial.leadingCoeff]; exact Polynomial.leadingCoeff_ne_zero.mpr w190203)
  rw [← Polynomial.leadingCoeff, w601851, Polynomial.natDegree_pow] at w389952
  have w492108 : m = μ.natDegree + q.natDegree := by rw [← w192123, w051224]
  have w887305 : (w993501 t μ).natDegree ≤ μ.natDegree * t := by
    have e1 : m * (φ.natDegree + t) = m * φ.natDegree + μ.natDegree * t + q.natDegree * t := by
      rw [w492108]; ring
    nlinarith
  have w808889 : ∀ k, (μ.coeff k).natDegree ≤ m * t := by
    intro k
    by_cases hk : μ.coeff k = 0
    · rw [hk, Polynomial.natDegree_zero]
      exact Nat.zero_le _
    · have := w315362 t μ k hk
      have : μ.natDegree * t ≤ m * t := Nat.mul_le_mul_right _ (by omega)
      omega
  have w441133 : μ.natDegree ≤ n := by omega
  set p := Polynomial.X ^ (n - μ.natDegree) * μ with hp
  have hpmon : p.Monic := (Polynomial.monic_X_pow _).mul w049095
  have hpdeg : p.natDegree = n := by
    rw [hp, (Polynomial.monic_X_pow _).natDegree_mul w049095, Polynomial.natDegree_X_pow]
    omega
  have hpe : Polynomial.aeval e p = 0 := by
    rw [hp, map_mul, minpoly.aeval, mul_zero]
  refine ⟨fun k => p.coeff k, fun k => ?_, ?_⟩
  · show (p.coeff k).natDegree ≤ w354734 n
    rw [hp, Polynomial.coeff_X_pow_mul']
    have hmt : m * t ≤ w354734 n := le_trans (Nat.mul_le_mul hmn (by omega)) hD
    split_ifs
    · exact (w808889 _).trans hmt
    · rw [Polynomial.natDegree_zero]
      exact Nat.zero_le _
  · have hpn : p.coeff n = 1 := by rw [← hpdeg]; exact hpmon.coeff_natDegree
    rw [Polynomial.aeval_eq_sum_range, hpdeg, Finset.sum_range_succ, hpn, one_smul] at hpe
    have h2 : ∀ k ∈ Finset.range n,
        p.coeff k • e ^ k = Polynomial.aeval x (p.coeff k) * e ^ k := fun k _ =>
      Algebra.smul_def _ _
    rw [Finset.sum_congr rfl h2] at hpe
    rw [Fin.sum_univ_eq_sum_range (fun k => Polynomial.aeval x (p.coeff k) * e ^ k) n, add_comm]
    exact hpe

theorem w833426 {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} (hP : v932501 n c f Φ L x y) : w835462 n f x y ∧ w360380 n x y := by
  obtain ⟨hde, hdn, S, cf, hS, hy⟩ := w649439 hP
  have w029106 : f ≠ 0 := fun h => hP.cover.1.1.ne_zero (by rw [h, Polynomial.map_zero])
  have hf : f.map (Int.castRingHom ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (Int.cast_injective (α := ℂ))).mpr w029106
  exact ⟨w820156 x y _ hde hdn hP.field.2.1 hf S cf hS hy,
    w014680 x y _ hde hdn S cf hS hy⟩

theorem w899222 {L : Type} [Field L] [Algebra ℂ L] [Algebra (Polynomial ℂ) L] {x y : L}
    (halg : ∀ g : (Polynomial ℂ), algebraMap (Polynomial ℂ) L g = Polynomial.aeval x g)
    (hx : Transcendental ℂ x) (hxy : ℂ⟮x, y⟯ = ⊤) (hy : IsAlgebraic ℂ⟮x⟯ y) :
    IsDedekindDomain (integralClosure (Polynomial ℂ) L) ∧
      IsFractionRing (integralClosure (Polynomial ℂ) L) L := by
  let e := RatFunc.algEquivOfTranscendental x hx
  let _ : Algebra (Polynomial ℂ) ℂ⟮x⟯ :=
    (e.toRingHom.comp (algebraMap (Polynomial ℂ) (RatFunc ℂ))).toAlgebra
  let e' : RatFunc ℂ ≃ₐ[(Polynomial ℂ)] ℂ⟮x⟯ :=
    AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective e.toRingHom (EquivLike.bijective e))
      (fun g => rfl)
  have : IsFractionRing (Polynomial ℂ) ℂ⟮x⟯ := IsLocalization.isLocalization_of_algEquiv _ e'
  have : IsScalarTower (Polynomial ℂ) ℂ⟮x⟯ L := IsScalarTower.of_algebraMap_eq (fun g => by
    rw [halg, RingHom.algebraMap_toAlgebra]
    show Polynomial.aeval x g = ((e (algebraMap (Polynomial ℂ) (RatFunc ℂ) g) : ℂ⟮x⟯) : L)
    rw [RatFunc.algEquivOfTranscendental_algebraMap]
    simp)
  have : FiniteDimensional ℂ⟮x⟯ L := by
    have h1 : FiniteDimensional ℂ⟮x⟯ ℂ⟮x⟯⟮y⟯ := adjoin.finiteDimensional hy.isIntegral
    have h2 : ℂ⟮x⟯⟮y⟯ = ⊤ := by
      rw [eq_top_iff]
      intro z _
      have hz : z ∈ ℂ⟮x, y⟯ := hxy ▸ trivial
      have hle : ℂ⟮x, y⟯ ≤ (ℂ⟮x⟯⟮y⟯).restrictScalars ℂ := by
        rw [adjoin_le_iff]
        intro t ht
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
        rcases ht with h | h
        · rw [h, SetLike.mem_coe, mem_restrictScalars]
          exact IntermediateField.algebraMap_mem (ℂ⟮x⟯⟮y⟯) ⟨x, mem_adjoin_simple_self ℂ x⟩
        · rw [h, SetLike.mem_coe, mem_restrictScalars]
          exact mem_adjoin_simple_self _ _
      exact (mem_restrictScalars ℂ).mp (hle hz)
    rw [h2] at h1
    exact Module.Finite.equiv (IntermediateField.topEquiv (F := ℂ⟮x⟯) (E := L)).toLinearEquiv
  exact ⟨integralClosure.isDedekindDomain (Polynomial ℂ) ℂ⟮x⟯ L,
    IsIntegralClosure.isFractionRing_of_finite_extension (Polynomial ℂ) ℂ⟮x⟯ L _⟩

theorem w156938 {L : Type} [Field L] [Algebra ℂ L] {x y : L} {P : MvPolynomial (Fin 2) ℂ}
    (hx : Transcendental ℂ x) (hP : P ≠ 0) (h0 : MvPolynomial.aeval ![x, y] P = 0) :
    IsAlgebraic ℂ⟮x⟯ y := by
  let w374815 : ℂ⟮x⟯ := ⟨x, mem_adjoin_simple_self ℂ x⟩
  let ρ : MvPolynomial (Fin 2) ℂ →+* Polynomial (ℂ⟮x⟯) :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap ℂ ℂ⟮x⟯)) ![Polynomial.C w374815, Polynomial.X]
  have key : ∀ (t : L) (Q : MvPolynomial (Fin 2) ℂ),
      Polynomial.eval₂ (algebraMap ℂ⟮x⟯ L) t (ρ Q) =
        MvPolynomial.eval₂ (algebraMap ℂ L) ![x, t] Q := by
    intro t Q
    have h := MvPolynomial.eval₂_comp_left (Polynomial.eval₂RingHom (algebraMap ℂ⟮x⟯ L) t)
      (Polynomial.C.comp (algebraMap ℂ ℂ⟮x⟯)) ![Polynomial.C w374815, Polynomial.X] Q
    rw [Polynomial.coe_eval₂RingHom] at h
    refine h.trans ?_
    congr 1
    · exact RingHom.ext fun c => by simp
    · funext i
      fin_cases i <;> simp [w374815]
  refine ⟨ρ P, ?_, ?_⟩
  · intro hQ
    apply hP
    apply MvPolynomial.funext
    intro v
    rw [map_zero]
    let pr : (Polynomial ℂ) := MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, Polynomial.C (v 1)] P
    have e1 : Polynomial.aeval x pr =
        MvPolynomial.eval₂ (algebraMap ℂ L) ![x, algebraMap ℂ L (v 1)] P := by
      have h := MvPolynomial.eval₂_comp_left (Polynomial.aeval x).toRingHom Polynomial.C
        ![Polynomial.X, Polynomial.C (v 1)] P
      refine h.trans ?_
      congr 1
      · exact RingHom.ext fun c => by simp
      · funext i
        fin_cases i <;> simp
    have h1 : Polynomial.aeval x pr = 0 := by
      rw [e1, ← key, hQ, Polynomial.eval₂_zero]
    have h2 : pr = 0 := by
      by_contra w713276
      exact hx ⟨pr, w713276, h1⟩
    have e2 : Polynomial.eval (v 0) pr = MvPolynomial.eval v P := by
      have h := MvPolynomial.eval₂_comp_left (Polynomial.evalRingHom (v 0)) Polynomial.C
        ![Polynomial.X, Polynomial.C (v 1)] P
      refine h.trans ?_
      show _ = MvPolynomial.eval₂ (RingHom.id ℂ) v P
      congr 1
      · exact RingHom.ext fun c => by simp
      · funext i
        fin_cases i <;> simp
    rw [← e2, h2, Polynomial.eval_zero]
  · rw [Polynomial.aeval_def, key, ← MvPolynomial.aeval_def]
    exact h0


theorem w684399 {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} {T : Finset (Valuation L Γ)} (hP : v932501 n c f Φ L x y) (hT : w591434 f x T) : w698872 f x T := by
  intro u w hu hw m w500537
  let alg : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  have hx : Transcendental ℂ x := hP.field.2.1
  obtain ⟨w375812, w257526⟩ :=
    w899222 (L := L) (y := y) (fun g => rfl) hx hP.field.2.2.1
      (w156938 hx hP.w403806.1.ne_zero hP.field.2.2.2.1)
  have hfx : Polynomial.aeval x f =
      algebraMap (Polynomial ℂ) L (f.map (algebraMap ℤ ℂ)) :=
    (Polynomial.aeval_map_algebraMap ℂ x f).symm
  have hfint : w098652 x (Polynomial.aeval x f) := by
    rw [hfx]
    exact isIntegral_algebraMap
  by_cases hu0 : u = 0
  · exact ⟨0, 0, isIntegral_zero, isIntegral_zero, by simp [hu0]⟩
  let U : integralClosure (Polynomial ℂ) L := ⟨u, hu⟩
  let W : integralClosure (Polynomial ℂ) L := ⟨w, hw⟩
  let G : integralClosure (Polynomial ℂ) L := ⟨_, hfint⟩
  have w416294 : U ≠ 0 := fun h => hu0 (congrArg Subtype.val h)
  have w736210 : G ≠ 0 := by
    intro h
    have h0 : Polynomial.aeval x f = 0 := congrArg Subtype.val h
    have w029106 : f ≠ 0 := by
      rintro rfl
      have hs := hP.cover.1.1
      rw [Polynomial.map_zero] at hs
      exact Polynomial.not_separable_zero hs
    have hm0 : f.map (algebraMap ℤ ℂ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap ℤ ℂ).injective_int).mpr w029106
    exact hx ⟨_, hm0, (Polynomial.aeval_map_algebraMap ℂ x f).trans h0⟩
  obtain ⟨b, c, hbc⟩ := w496061 w416294 (pow_ne_zero m w736210) (w := W) (fun P w282145 => by
    have w383254 : G ∈ P.asIdeal := P.isPrime.mem_of_pow_mem m w282145
    obtain ⟨hlg, ⟨t, ht⟩, w088828, hlt, -⟩ := w533778 (L := L) P
    have w674706 : w236138 L P ∈ T := by
      refine (hT _).mpr ⟨⟨hlg, fun q => ?_⟩, ⟨t, ht⟩, hlt G w383254⟩
      rcases eq_or_ne q 0 with rfl | hq
      · rw [map_zero, map_zero]
        simp [w875373]
      have w937022 : w098652 x (algebraMap ℂ L q) := by
        rw [← Polynomial.aeval_C x q]
        exact isIntegral_algebraMap
      have w667468 : w098652 x (algebraMap ℂ L q⁻¹) := by
        rw [← Polynomial.aeval_C x q⁻¹]
        exact isIntegral_algebraMap
      let Q : integralClosure (Polynomial ℂ) L := ⟨_, w937022⟩
      let Q' : integralClosure (Polynomial ℂ) L := ⟨_, w667468⟩
      have w038899 : Q * Q' = 1 := by
        apply Subtype.ext
        change algebraMap ℂ L q * algebraMap ℂ L q⁻¹ = 1
        rw [← map_mul, mul_inv_cancel₀ hq, map_one]
      have w307765 : Q ≠ 0 := fun h => by
        rw [h, zero_mul] at w038899
        exact zero_ne_one w038899
      have h1 := w088828 Q w307765
      change w875373 (w236138 L P (algebraMap ℂ L q)) = _ at h1
      rw [h1, Nat.cast_eq_zero]
      refine multiplicity_eq_zero_of_not_dvd ?_
      rw [Ideal.dvd_span_singleton]
      exact fun h => P.isPrime.ne_top
        (Ideal.eq_top_of_isUnit_mem _ h (IsUnit.of_mul_eq_one _ w038899))
    rcases w500537 _ w674706 with h | ⟨hw0, hwu⟩ | hfu
    · exact absurd h hu0
    · have w547309 : W ≠ 0 := fun h => hw0 (congrArg Subtype.val h)
      refine Or.inl ⟨w547309, ?_⟩
      have e1 := w088828 W w547309
      have e2 := w088828 U w416294
      change w875373 (w236138 L P w) = _ at e1
      change w875373 (w236138 L P u) = _ at e2
      rw [e1, e2] at hwu
      exact_mod_cast hwu
    · refine Or.inr ?_
      have e1 := w088828 G w736210
      have e2 := w088828 U w416294
      change w875373 (w236138 L P (Polynomial.aeval x f)) = _ at e1
      change w875373 (w236138 L P u) = _ at e2
      rw [e1, e2] at hfu
      rw [← Ideal.span_singleton_pow, FiniteMultiplicity.multiplicity_pow P.prime
        (FiniteMultiplicity.of_prime_left P.prime (by simpa using w736210))]
      exact_mod_cast hfu)
  refine ⟨b, c, b.2, c.2, ?_⟩
  have h := congrArg Subtype.val hbc
  simpa using h

theorem w042014 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (w573381 : w877358 ℂ v)
    (q : ℂ) (hq : q ≠ 0) : v (algebraMap ℂ L q) = 1 :=
  ((w025021 w573381.1).2.2.2.2.2.1 _ ((map_ne_zero (algebraMap ℂ L)).mpr hq)).mpr (w573381.2 q)

theorem w792548 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (w573381 : w877358 ℂ v)
    (q : ℂ) : v (algebraMap ℂ L q) ≤ 1 := by
  by_cases hq : q = 0
  · simp [hq]
  · exact (w042014 w573381 q hq).le

theorem w135173 {L : Type} [Field L] [Algebra ℂ L] (f : Polynomial ℤ) (x : L) :
    Polynomial.aeval x f = ((f.map (Int.castRingHom ℂ)).map (algebraMap ℂ L)).eval x := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_map]
  congr 2
  exact RingHom.ext_int _ _

theorem w004799 {L : Type} [Field L] [Algebra ℂ L] (f : Polynomial ℤ) (x : L) :
    Polynomial.aeval x (f.map (Int.castRingHom ℂ)) = Polynomial.aeval x f := by
  rw [← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]

theorem w882751 {f : Polynomial ℤ} (hf : (f.map (Int.castRingHom ℚ)).Separable) :
    (f.map (Int.castRingHom ℂ)).Separable := by
  have h := hf.map (f := algebraMap ℚ ℂ)
  rwa [Polynomial.map_map,
    RingHom.ext_int ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ)) (Int.castRingHom ℂ)] at h

theorem w405757 {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {v : Valuation L Γ} (hf : (f.map (Int.castRingHom ℂ)).Separable) (w573381 : w877358 ℂ v)
    (hfx : v (Polynomial.aeval x f) < 1) (e : L) (he : w098652 x e) : v e ≤ 1 := by
  classical
  have hq := w792548 w573381
  have hx : v x ≤ 1 := by
    by_contra hcon
    rw [not_le] at hcon
    have hfq : f.map (Int.castRingHom ℂ) ≠ 0 := hf.ne_zero
    have key := w753764 v ((f.map (Int.castRingHom ℂ)).map (algebraMap ℂ L)) x
      (fun i => by rw [Polynomial.coeff_map]; exact hq _)
      (by
        rw [Polynomial.leadingCoeff_map]
        exact w042014 w573381 _ (Polynomial.leadingCoeff_ne_zero.mpr hfq)) hcon
    rw [← w135173] at key
    have h1 : (1 : Γ) ≤ v x ^ ((f.map (Int.castRingHom ℂ)).map (algebraMap ℂ L)).natDegree :=
      one_le_pow_of_one_le' hcon.le _
    rw [← key] at h1
    exact absurd hfx (not_lt.mpr h1)
  have hP : ∀ P : Polynomial ℂ, v (Polynomial.aeval x P) ≤ 1 := by
    intro P
    rw [Polynomial.aeval_eq_sum_range]
    apply Valuation.map_sum_le
    intro i _
    rw [Algebra.smul_def, map_mul, map_pow]
    exact mul_le_one' (hq _) (pow_le_one' hx _)
  obtain ⟨p, w527694, hpe⟩ := he
  have w337087 : Polynomial.eval₂ (Polynomial.aeval x).toRingHom e p = 0 := hpe
  by_contra hcon
  rw [not_le] at hcon
  have key := w753764 v (p.map (Polynomial.aeval x).toRingHom) e
    (fun i => by rw [Polynomial.coeff_map]; exact hP _)
    (by rw [(w527694.map _).leadingCoeff, map_one]) hcon
  rw [← Polynomial.eval₂_eq_eval_map, w337087, map_zero] at key
  exact (pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hcon))) key.symm

theorem w436977 {L : Type} [Field L] [Algebra ℂ L] {x : L} (hx : Transcendental ℂ x)
    {c : Polynomial ℂ} (hc : c ≠ 0) : Polynomial.aeval x c ≠ 0 :=
  fun h => hc (transcendental_iff.mp hx c h)

theorem w518009 {L : Type} [Field L] [Algebra ℂ L] {x : L} {v : Valuation L Γ}
    (hx : Transcendental ℂ x) (w573381 : w877358 ℂ v) {a b : Polynomial ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    w875373 (v (Polynomial.aeval x (a * b))) =
      w875373 (v (Polynomial.aeval x a)) + w875373 (v (Polynomial.aeval x b)) := by
  rw [map_mul]
  exact (w025021 w573381.1).2.1 _ _ (w436977 hx ha) (w436977 hx hb)

theorem w722055 {L : Type} [Field L] [Algebra ℂ L] {x : L} {v : Valuation L Γ}
    (w573381 : w877358 ℂ v) {c : Polynomial ℂ} (hc : IsUnit c) : w875373 (v (Polynomial.aeval x c)) = 0 := by
  obtain ⟨r, -, rfl⟩ := Polynomial.isUnit_iff.mp hc
  rw [Polynomial.aeval_C]
  exact w573381.2 r

theorem w205316 {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {v : Valuation L Γ} (hf : (f.map (Int.castRingHom ℂ)).Separable) (w573381 : w877358 ℂ v)
    (hfx : v (Polynomial.aeval x f) < 1) (q : Polynomial ℂ) : v (Polynomial.aeval x q) ≤ 1 :=
  w405757 hf w573381 hfx (Polynomial.aeval x q)
    (@isIntegral_algebraMap (Polynomial ℂ) L _ _ (Polynomial.aeval x).toRingHom.toAlgebra q)

theorem w883631 {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {v : Valuation L Γ} (hf : (f.map (Int.castRingHom ℂ)).Separable) (w573381 : w877358 ℂ v)
    (hfx : v (Polynomial.aeval x f) < 1) {a b : Polynomial ℂ} (hab : IsCoprime a b)
    (ha : 0 < w875373 (v (Polynomial.aeval x a))) : w875373 (v (Polynomial.aeval x b)) ≤ 0 := by
  by_contra hb
  push Not at hb
  obtain ⟨u, w, h⟩ := hab
  have hA := w025021 w573381.1
  have w713276 : ∀ q : Polynomial ℂ, 0 < w875373 (v (Polynomial.aeval x q)) →
      Polynomial.aeval x q ≠ 0 := by
    intro q hq h0
    rw [h0, map_zero, w646587] at hq
    exact lt_irrefl 0 hq
  have key : ∀ q r : Polynomial ℂ, 0 < w875373 (v (Polynomial.aeval x q)) →
      v (Polynomial.aeval x (r * q)) < 1 := by
    intro q r hq
    rw [map_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (w205316 hf w573381 hfx r))
      ((hA.2.2.2.2.1 _ (w713276 q hq)).mpr hq)
  have h1 := Valuation.map_add_lt v (key a u ha) (key b w hb)
  have h2 : Polynomial.aeval x (u * a) + Polynomial.aeval x (w * b) = 1 := by
    rw [← map_add, h, map_one]
  rw [h2, map_one] at h1
  exact lt_irrefl _ h1

theorem w066462 {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {v : Valuation L Γ} (hf : (f.map (Int.castRingHom ℂ)).Separable) (hx : Transcendental ℂ x)
    (w573381 : w877358 ℂ v) (hfx : v (Polynomial.aeval x f) < 1) (c : Polynomial ℂ) :
    w875373 (v (Polynomial.aeval x f)) ∣ w875373 (v (Polynomial.aeval x c)) := by
  have hA := w025021 w573381.1
  have w644548 := w004799 f x
  have hF0 : f.map (Int.castRingHom ℂ) ≠ 0 := hf.ne_zero
  have hpos : 0 < w875373 (v (Polynomial.aeval x (f.map (Int.castRingHom ℂ)))) := by
    rw [w644548]
    exact (hA.2.2.2.2.1 _ (by rw [← w644548]; exact w436977 hx hF0)).mp hfx
  have hex : ∀ g : Polynomial ℂ, 0 < w875373 (v (Polynomial.aeval x g)) →
      ∃ p, Prime p ∧ p ∣ g ∧ 0 < w875373 (v (Polynomial.aeval x p)) := by
    intro g
    refine UniqueFactorizationMonoid.induction_on_prime (P := fun g : Polynomial ℂ =>
      0 < w875373 (v (Polynomial.aeval x g)) → ∃ p, Prime p ∧ p ∣ g ∧
        0 < w875373 (v (Polynomial.aeval x p))) g ?_ ?_ ?_
    · intro h
      rw [map_zero, map_zero, w646587] at h
      exact absurd h (lt_irrefl 0)
    · intro u hu h
      rw [w722055 w573381 hu] at h
      exact absurd h (lt_irrefl 0)
    · intro a q ha hq ih h
      rw [w518009 hx w573381 hq.ne_zero ha] at h
      by_cases hq' : 0 < w875373 (v (Polynomial.aeval x q))
      · exact ⟨q, hq, dvd_mul_right q a, hq'⟩
      · obtain ⟨p, hp, hpa, hp'⟩ := ih (by omega)
        exact ⟨p, hp, dvd_mul_of_dvd_right hpa q, hp'⟩
  obtain ⟨p, hp, ⟨g, hg⟩, hpp⟩ := hex _ hpos
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hg
    exact hF0 hg
  have hpg : ¬ p ∣ g := by
    rintro ⟨k, rfl⟩
    exact hp.not_isUnit (hf.squarefree p ⟨k, by rw [hg]; ring⟩)
  have hg1 := w883631 hf w573381 hfx
    ((Irreducible.coprime_iff_not_dvd hp.irreducible).mpr hpg) hpp
  have hg2 := (hA.2.2.2.1 _ (w436977 hx hg0)).mp (w205316 hf w573381 hfx g)
  rw [← w644548, hg, w518009 hx w573381 hp.ne_zero hg0,
    show w875373 (v (Polynomial.aeval x g)) = 0 by omega, add_zero]
  refine UniqueFactorizationMonoid.induction_on_prime (P := fun c : Polynomial ℂ =>
    w875373 (v (Polynomial.aeval x p)) ∣ w875373 (v (Polynomial.aeval x c))) c ?_ ?_ ?_
  · show w875373 (v (Polynomial.aeval x p)) ∣ w875373 (v (Polynomial.aeval x 0))
    rw [map_zero, map_zero, w646587]
    exact dvd_zero _
  · intro u hu
    show w875373 (v (Polynomial.aeval x p)) ∣ w875373 (v (Polynomial.aeval x u))
    rw [w722055 w573381 hu]
    exact dvd_zero _
  · intro a q ha hq ih
    show w875373 (v (Polynomial.aeval x p)) ∣ w875373 (v (Polynomial.aeval x (q * a)))
    rw [w518009 hx w573381 hq.ne_zero ha]
    refine dvd_add ?_ ih
    by_cases hpq : p ∣ q
    · obtain ⟨r, rfl⟩ := hpq
      have hr : IsUnit r := (hq.irreducible.isUnit_or_isUnit rfl).resolve_left hp.not_isUnit
      rw [w518009 hx w573381 hp.ne_zero hr.ne_zero, w722055 w573381 hr, add_zero]
    · have h1 := w883631 hf w573381 hfx
        ((Irreducible.coprime_iff_not_dvd hp.irreducible).mpr hpq) hpp
      have h2 := (hA.2.2.2.1 _ (w436977 hx hq.ne_zero)).mp (w205316 hf w573381 hfx q)
      rw [show w875373 (v (Polynomial.aeval x q)) = 0 by omega]
      exact dvd_zero _

theorem w466253 {L : Type} [Field L] [Algebra ℂ L] {x : L} {v : Valuation L Γ}
    (w573381 : ∀ g, w553964 (v g) = 0) (k : ℕ)
    (hk : ∀ c : Polynomial ℂ, (k : ℤ) ∣ w875373 (v (Polynomial.aeval x c))) (q : ℂ⟮x⟯) (hq : q ≠ 0) :
    (k : ℤ) ∣ w875373 (v (q : L)) := by
  obtain ⟨-, hA2, w427030, -⟩ := w025021 w573381
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff (F := ℂ) (α := x) (q : L)).1 q.2
  have hq' : (q : L) ≠ 0 := by simpa using hq
  have hs : Polynomial.aeval x s ≠ 0 := by
    intro h
    apply hq'
    rw [hrs, h, div_zero]
  have hr : Polynomial.aeval x r ≠ 0 := by
    intro h
    apply hq'
    rw [hrs, h, zero_div]
  rw [hrs, div_eq_mul_inv, hA2 _ _ hr (inv_ne_zero hs), w427030 _ hs]
  exact dvd_add (hk r) (dvd_neg.2 (hk s))

theorem w003529 {L : Type} [Field L] [Algebra ℂ L] {x : L} {v : Valuation L Γ}
    (w573381 : ∀ g, w553964 (v g) = 0) (hfin : FiniteDimensional ℂ⟮x⟯ L) (k : ℕ)
    (hk : ∀ c : Polynomial ℂ, (k : ℤ) ∣ w875373 (v (Polynomial.aeval x c))) (t : L) (ht : w875373 (v t) = 1) :
    k ≤ finrank ℂ⟮x⟯ L := by
  rcases Nat.eq_zero_or_pos k with rfl | _
  · exact Nat.zero_le _
  obtain ⟨-, hA2, -, -, -, -, -, -, w001722⟩ := w025021 w573381
  have w846707 : t ≠ 0 := by
    rintro rfl
    rw [Valuation.map_zero] at ht
    simp [w875373] at ht
  have hli : LinearIndependent ℂ⟮x⟯ (fun j : Fin k => t ^ (j : ℕ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra w713276
    push Not at w713276
    simp only [IntermediateField.smul_def, smul_eq_mul] at hg
    let o : Fin k → ℤ := fun j => w875373 (v ((g j : L) * t ^ (j : ℕ)))
    have w901280 : (Finset.univ.filter (fun j => g j ≠ 0)).Nonempty := by
      obtain ⟨i, hi⟩ := w713276
      exact ⟨i, by simp [hi]⟩
    obtain ⟨i0, w725990, w802658⟩ := (Finset.univ.filter (fun j => g j ≠ 0)).exists_min_image o w901280
    have w934268 : g i0 ≠ 0 := by simpa using w725990
    have w221895 : (g i0 : L) ≠ 0 := by simpa using w934268
    have w472461 : ∀ j, g j ≠ 0 → ∃ m : ℤ, o j = k * m + ((j : ℕ) : ℤ) := by
      intro j hj
      have hj' : (g j : L) ≠ 0 := by simpa using hj
      obtain ⟨m, hm⟩ := w466253 w573381 k hk (g j) hj
      refine ⟨m, ?_⟩
      simp only [o]
      rw [hA2 _ _ hj' (pow_ne_zero _ w846707), hm, w268445 w573381 w846707, ht, mul_one]
    have hgt : ∀ j ∈ Finset.univ.erase i0, g j = 0 ∨ o i0 + 1 ≤ o j := by
      intro j hj
      by_cases w163131 : g j = 0
      · exact Or.inl w163131
      right
      have hle := w802658 j (by simp [w163131])
      have hji : j ≠ i0 := Finset.ne_of_mem_erase hj
      rcases lt_or_eq_of_le hle with h | h
      · omega
      · exfalso
        obtain ⟨m0, hm0⟩ := w472461 i0 w934268
        obtain ⟨m1, hm1⟩ := w472461 j w163131
        rw [hm0, hm1] at h
        have h0 : ((i0 : ℕ) : ℤ) < k := by exact_mod_cast i0.2
        have h1 : ((j : ℕ) : ℤ) < k := by exact_mod_cast j.2
        have w918091 : (0 : ℤ) ≤ ((i0 : ℕ) : ℤ) := Int.natCast_nonneg _
        have w860464 : (0 : ℤ) ≤ ((j : ℕ) : ℤ) := Int.natCast_nonneg _
        have hd : m0 - m1 = 0 := by
          by_contra hd
          rcases lt_or_gt_of_ne hd with hd | hd
          · have : (k : ℤ) * (m0 - m1) ≤ -k := by nlinarith
            nlinarith
          · have : (k : ℤ) ≤ k * (m0 - m1) := by nlinarith
            nlinarith
        have w912459 : m0 = m1 := by linarith
        rw [w912459] at h
        exact hji (Fin.ext (by omega))
    have hsplit := Finset.add_sum_erase Finset.univ (fun j => (g j : L) * t ^ (j : ℕ))
      (Finset.mem_univ i0)
    have w220781 := w001722 (Finset.univ.erase i0) (fun j => (g j : L) * t ^ (j : ℕ)) (o i0 + 1) (by
      intro j hj
      rcases hgt j hj with h | h
      · left
        simp [h]
      · exact Or.inr h)
    rw [← hsplit] at hg
    rcases w220781 with h | h
    · rw [h, add_zero] at hg
      exact mul_ne_zero w221895 (pow_ne_zero _ w846707) hg
    · have heq := eq_neg_of_add_eq_zero_left hg
      have ho : o i0 = w875373 (v (∑ j ∈ Finset.univ.erase i0, (g j : L) * t ^ (j : ℕ))) := by
        simp only [o]
        rw [heq, Valuation.map_neg]
      linarith
  simpa using hli.fintype_card_le_finrank

theorem w605965 {R : Type} [CommRing R] [Algebra ℂ R] (P : MvPolynomial (Fin 2) ℂ) (D : ℕ)
    (u : R) (hP : ∀ m ∈ P.support, m 0 + m 1 ≤ D) :
    (aeval ![Polynomial.C u, Polynomial.X] P).natDegree ≤ D ∧
      (aeval ![Polynomial.C u, Polynomial.X] P).coeff D =
        algebraMap ℂ R (P.coeff (Finsupp.single 1 D)) := by
  have hsum : aeval ![Polynomial.C u, Polynomial.X] P = ∑ m ∈ P.support,
      Polynomial.C (algebraMap ℂ R (P.coeff m) * u ^ (m 0)) * Polynomial.X ^ (m 1) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]
    simp [Polynomial.C_mul, Polynomial.C_pow, mul_assoc, Polynomial.algebraMap_apply]
  refine ⟨?_, ?_⟩
  · rw [hsum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := hP m hm; omega)
  · rw [hsum, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single (Finsupp.single 1 D)]
    · simp
    · intro m hm w713276
      rw [if_neg]
      intro hD
      have h0 : m 0 = 0 := by have := hP m hm; omega
      apply w713276
      ext i
      fin_cases i <;> simp [h0, hD]
    · intro hm
      rw [MvPolynomial.notMem_support_iff] at hm
      simp [hm]

theorem w621778 {K E : Type} [Field K] [Field E] [Algebra ℂ K] [Algebra ℂ E] [Algebra K E]
    [IsScalarTower ℂ K E] (x' : K) (y : E) (P : MvPolynomial (Fin 2) ℂ) :
    Polynomial.aeval y (aeval ![Polynomial.C x', Polynomial.X] P) =
      aeval ![algebraMap K E x', y] P := by
  rw [show Polynomial.aeval y (aeval ![Polynomial.C x', Polynomial.X] P) =
    ((Polynomial.aeval y).restrictScalars ℂ) (aeval ![Polynomial.C x', Polynomial.X] P) from rfl,
    MvPolynomial.comp_aeval_apply]
  refine congrArg (fun g : Fin 2 → E => aeval g P) (funext fun i => ?_)
  fin_cases i <;> simp

theorem w990321 {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ}
    {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L] [Algebra ℂ L] {x y : L}
    (hP : v932501 n c f Φ L x y) : FiniteDimensional ℂ⟮x⟯ L ∧ finrank ℂ⟮x⟯ L ≤ Φ.totalDegree := by
  obtain ⟨-, -, hxy, hΦ, -⟩ := hP.field
  have w295639 : ∀ m ∈ Φ.support, m 0 + m 1 ≤ Φ.totalDegree := fun m hm => by
    have := MvPolynomial.le_totalDegree hm
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
  have w348293 : 0 < Φ.totalDegree := by
    rcases Nat.eq_zero_or_pos Φ.totalDegree with h0 | h0
    · exfalso
      have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
      rw [hC, aeval_C] at hΦ
      have hc : Φ.coeff 0 = 0 := (map_eq_zero_iff _ (algebraMap ℂ L).injective).mp hΦ
      have : Φ = 0 := by rw [hC, hc, map_zero]
      exact hP.w403806.1.ne_zero this
    · exact h0
  have hc0 : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := by
    intro h0
    have hhom : ∀ m ∈ (homogeneousComponent Φ.totalDegree Φ).support,
        m 0 + m 1 ≤ Φ.totalDegree := fun m hm => by
      rw [MvPolynomial.mem_support_iff, coeff_homogeneousComponent] at hm
      split_ifs at hm with w795580
      · rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at w795580; omega
      · exact absurd rfl hm
    obtain ⟨-, w734129⟩ := w605965 (homogeneousComponent Φ.totalDegree Φ) Φ.totalDegree
      (1 : ℂ) hhom
    have htop : aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) =
        aeval ![Polynomial.C (1 : ℂ), Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) := by
      rw [map_one]
    have hnd := (hP.inf _ rfl).1
    have w713276 : aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) ≠ 0 := fun h => by
      rw [h, Polynomial.natDegree_zero] at hnd; omega
    have hlc := Polynomial.leadingCoeff_ne_zero.mpr w713276
    rw [Polynomial.leadingCoeff, hnd, htop, w734129, coeff_homogeneousComponent,
      Finsupp.degree_single, if_pos rfl, h0] at hlc
    exact hlc (by simp)
  obtain ⟨w382668, w535674⟩ := w605965 Φ Φ.totalDegree (AdjoinSimple.gen ℂ x) w295639
  have w307765 : aeval ![Polynomial.C (AdjoinSimple.gen ℂ x), Polynomial.X] Φ ≠ 0 := fun h => by
    rw [h, Polynomial.coeff_zero] at w535674
    exact hc0 ((map_eq_zero_iff _ (algebraMap ℂ ℂ⟮x⟯).injective).mp w535674.symm)
  have w879846 :
      Polynomial.aeval y (aeval ![Polynomial.C (AdjoinSimple.gen ℂ x), Polynomial.X] Φ) = 0 := by
    rw [w621778, AdjoinSimple.algebraMap_gen]
    exact hΦ
  have hint : IsIntegral ℂ⟮x⟯ y := IsAlgebraic.isIntegral ⟨_, w307765, w879846⟩
  have w795580 : (minpoly ℂ⟮x⟯ y).natDegree ≤ Φ.totalDegree :=
    (Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero ℂ⟮x⟯ y w307765 w879846)).trans w382668
  have htop : IntermediateField.adjoin ℂ⟮x⟯ {y} = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ ℂ⟮x, y⟯ := by
      rw [hxy]
      exact IntermediateField.mem_top
    rw [← IntermediateField.adjoin_simple_adjoin_simple] at hz
    exact hz
  have hfd := IntermediateField.adjoin.finiteDimensional hint
  have hfr := IntermediateField.adjoin.finrank hint
  rw [htop] at hfd hfr
  rw [IntermediateField.finrank_top'] at hfr
  exact ⟨IntermediateField.topEquiv.toLinearEquiv.finiteDimensional, hfr ▸ w795580⟩

theorem w747615 {L : Type} [Field L] [Algebra ℂ L] {x : L}
    (hfin : FiniteDimensional ℂ⟮x⟯ L) (g : L) :
    @IsAlgebraic (Polynomial ℂ) L _ _ (Polynomial.aeval x).toRingHom.toAlgebra g := by
  letI w609057 : Algebra (Polynomial ℂ) ℂ⟮x⟯ :=
    (Polynomial.aeval (IntermediateField.AdjoinSimple.gen ℂ x)).toRingHom.toAlgebra
  letI iA : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  have w734129 : ∀ p : Polynomial ℂ,
      algebraMap ℂ⟮x⟯ L (algebraMap (Polynomial ℂ) ℂ⟮x⟯ p) = Polynomial.aeval x p := by
    intro p
    show ((Polynomial.aeval (IntermediateField.AdjoinSimple.gen ℂ x) p : ℂ⟮x⟯) : L) = _
    convert IntermediateField.AdjoinSimple.coe_aeval_gen_apply (F := ℂ) (α := x) p
  have : IsScalarTower (Polynomial ℂ) ℂ⟮x⟯ L :=
    IsScalarTower.of_algebraMap_eq fun p => (w734129 p).symm
  have : Algebra.IsAlgebraic (Polynomial ℂ) ℂ⟮x⟯ := ⟨fun k => by
    obtain ⟨r, s, hk⟩ := (IntermediateField.mem_adjoin_simple_iff (F := ℂ) (α := x) (k : L)).1 k.2
    by_cases hs : Polynomial.aeval x s = 0
    · have w532320 : k = 0 := Subtype.ext (by simp [hk, hs])
      rw [w532320]
      exact isAlgebraic_zero
    · refine ⟨Polynomial.C s * Polynomial.X - Polynomial.C r, ?_, ?_⟩
      · intro h
        apply hs
        have h1 := congrArg (fun q => Polynomial.coeff q 1) h
        simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
          Polynomial.coeff_zero, ite_true] at h1
        simp at h1
        simp [h1]
      · apply (algebraMap ℂ⟮x⟯ L).injective
        simp only [Polynomial.aeval_C,
          Polynomial.aeval_X, map_sub, map_mul, w734129, map_zero]
        have hk' : algebraMap ℂ⟮x⟯ L k = Polynomial.aeval x r / Polynomial.aeval x s := hk
        rw [hk']
        field_simp
        ring⟩
  have := hfin
  have hg : IsAlgebraic ℂ⟮x⟯ g := (IsIntegral.of_finite ℂ⟮x⟯ g).isAlgebraic
  exact hg.restrictScalars (Polynomial ℂ)

theorem w995218 {L : Type} [Field L] [Algebra ℂ L] {x : L} (hx : Transcendental ℂ x)
    (hfin : FiniteDimensional ℂ⟮x⟯ L) (g : L) :
    ∃ a s : L, w098652 x a ∧ w098652 x s ∧ s ≠ 0 ∧ g = a / s := by
  let iA : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  obtain ⟨y, hy, hint⟩ := (w747615 hfin g).exists_integral_multiple
  have hyx : Polynomial.aeval x y ≠ 0 := fun h =>
    hy ((transcendental_iff_injective.1 hx) (by simpa using h))
  refine ⟨y • g, Polynomial.aeval x y, hint, ?_, hyx, ?_⟩
  · show IsIntegral (Polynomial ℂ) (algebraMap (Polynomial ℂ) L y)
    exact isIntegral_algebraMap
  · rw [Algebra.smul_def]
    show g = Polynomial.aeval x y * g / Polynomial.aeval x y
    field_simp


theorem w554845 {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} {T : Finset (Valuation L Γ)} (hP : v932501 n c f Φ L x y) (hT : w591434 f x T) :
    Polynomial.aeval x f ≠ 0 ∧ (∀ v ∈ T, ∀ e, w098652 x e → v e ≤ 1) ∧
      (∀ v ∈ T, w875373 (v (Polynomial.aeval x f)) ≤ Φ.totalDegree) ∧
      ∀ g : L, ∃ a s : L, w098652 x a ∧ w098652 x s ∧ s ≠ 0 ∧ g = a / s := by
  have hx : Transcendental ℂ x := hP.field.2.1
  have hsep := w882751 hP.cover.1.1
  have hfx : Polynomial.aeval x f ≠ 0 := by
    intro h0
    apply hx
    refine ⟨f.map (Int.castRingHom ℂ), hsep.ne_zero, ?_⟩
    rw [w004799]
    exact h0
  obtain ⟨hfin, hrank⟩ := w990321 hP
  refine ⟨hfx, fun v w573381 e he => w405757 hsep ((hT v).1 w573381).1 ((hT v).1 w573381).2.2 e he, ?_,
    w995218 hx hfin⟩
  intro v w573381
  obtain ⟨w618899, ⟨t, ht⟩, hlt⟩ := (hT v).1 w573381
  have hA := w025021 w618899.1
  have hpos : 0 < w875373 (v (Polynomial.aeval x f)) := (hA.2.2.2.2.1 _ hfx).1 hlt
  have hk := w003529 w618899.1 hfin (w875373 (v (Polynomial.aeval x f))).toNat
    (fun c => by
      rw [Int.toNat_of_nonneg hpos.le]
      exact w066462 hsep hx w618899 hlt c) t ht
  omega

theorem w193977 {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {T : Finset (Valuation L Γ)} (hT : w591434 f x T) {u : Valuation L Γ} (hu : u ∈ T) (c : ℂ)
    (hc : c ≠ 0) : u (algebraMap ℂ L c) = 1 := by
  obtain ⟨⟨hlg, w088828⟩, -, -⟩ := (hT u).1 hu
  exact ((w025021 hlg).2.2.2.2.2.1 _ ((map_ne_zero _).2 hc)).2 (w088828 c)

theorem w216853 {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {T : Finset (Valuation L Γ)} (hT : w591434 f x T) {u : Valuation L Γ} (hu : u ∈ T) (q : ℕ) :
    u (q : L) ≤ 1 := by
  rcases eq_or_ne q 0 with h | h
  · simp [h]
  · rw [show (q : L) = algebraMap ℂ L (q : ℂ) by simp]
    exact (w193977 hT hu _ (by exact_mod_cast h)).le

theorem w653369 {L : Type} [Field L] [Algebra ℂ L] {x a s : L} (ha : w098652 x a)
    (hs : w098652 x s) (q : ℕ) : w098652 x (a + (q : L) * s) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  unfold w098652 at ha hs ⊢
  have hq : IsIntegral (Polynomial ℂ) (q : L) := by
    have h := isIntegral_algebraMap (R := Polynomial ℂ) (A := L) (x := (q : Polynomial ℂ))
    have e : algebraMap (Polynomial ℂ) L (q : Polynomial ℂ) = (q : L) := map_natCast _ _
    rwa [e] at h
  exact IsIntegral.add ha (IsIntegral.mul hq hs)


theorem w180672 {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {T : Finset (Valuation L Γ)} (hT : w591434 f x T) (hfx : Polynomial.aeval x f ≠ 0)
    (hM : w698872 f x T) (hI : ∀ v ∈ T, ∀ e, w098652 x e → v e ≤ 1)
    (w762077 : ∀ g : L, ∃ a s : L, w098652 x a ∧ w098652 x s ∧ s ≠ 0 ∧ g = a / s)
    {v v' : Valuation L Γ} (w573381 : v ∈ T) (hv' : v' ∈ T) (w713276 : v ≠ v') :
    ∃ β, w098652 x β ∧ v β = 1 ∧ v' β < 1 := by
  classical
  obtain ⟨⟨hlv, -⟩, htv, hfv⟩ := (hT v).1 w573381
  obtain ⟨⟨w831516, -⟩, w971186, hfv'⟩ := (hT v').1 hv'
  obtain ⟨g, hg, hg'⟩ := w015917 hlv w831516 htv w971186 w713276
  obtain ⟨a, s, ha, hs, hs0, rfl⟩ := w762077 g
  let w757149 : Valuation L Γ → Finset ℕ := fun u =>
    (Finset.range (T.card + 1)).filter (fun q => u (a / s + (q : L)) < 1)
  have w373821 : ∀ u ∈ T, (w757149 u).card ≤ 1 := by
    intro u hu
    rw [Finset.card_le_one]
    intro q hq q' hq'
    simp only [w757149, Finset.mem_filter] at hq hq'
    by_contra w985840
    have h1 : u ((q : L) - q') < 1 := by
      have e : (q : L) - q' = (a / s + q) - (a / s + q') := by ring
      rw [e]; exact Valuation.map_sub_lt u hq.2 hq'.2
    have h2 : u ((q : L) - q') = 1 := by
      have e : (q : L) - q' = algebraMap ℂ L ((q : ℂ) - q') := by
        rw [map_sub, map_natCast, map_natCast]
      rw [e]
      exact w193977 hT hu _ (sub_ne_zero.2 (by exact_mod_cast w985840))
    exact absurd h2 (ne_of_lt h1)
  obtain ⟨q, hqr, hq⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := T.biUnion w757149)
    (t := Finset.range (T.card + 1)) (by
      calc (T.biUnion w757149).card ≤ T.card * 1 := Finset.card_biUnion_le_card_mul _ _ _ w373821
        _ < _ := by simp)
  have w094685 : ∀ u ∈ T, ¬ u (a / s + q) < 1 := by
    intro u hu h
    exact hq (Finset.mem_biUnion.2 ⟨u, hu, Finset.mem_filter.2 ⟨hqr, h⟩⟩)
  set z : L := a / s + q with hz
  have w333658 : z ≠ 0 := by
    intro h; apply w094685 v w573381; rw [h, map_zero]; exact zero_lt_one
  have w525928 : v z = 1 :=
    le_antisymm ((Valuation.map_add v _ _).trans (max_le hg (w216853 hT w573381 q)))
      (not_lt.1 (w094685 v w573381))
  have w681218 : 1 < v' z := by
    rw [hz, Valuation.map_add_eq_of_lt_left v' (lt_of_le_of_lt (w216853 hT hv' q) hg')]
    exact hg'
  set w : L := a + (q : L) * s with hw
  have hwz : w = s * z := by rw [hw, hz]; field_simp
  have hw0 : w ≠ 0 := by rw [hwz]; exact mul_ne_zero hs0 w333658
  have hwI : w098652 x w := w653369 ha hs q
  set m : ℕ := 1 + (w875373 (v s)).toNat + (w875373 (v' s)).toNat with hm
  obtain ⟨b, c, hb, hc, w718680⟩ := hM s w hs hwI m (by
    intro u hu
    right; left
    refine ⟨hw0, ?_⟩
    obtain ⟨⟨hlu, -⟩, -, -⟩ := (hT u).1 hu
    have w234091 := w025021 hlu
    rw [hwz, w234091.2.1 _ _ hs0 w333658]
    have : ¬ 0 < w875373 (u z) := fun h => w094685 u hu ((w234091.2.2.2.2.1 _ w333658).2 h)
    omega)
  have hfm : ∀ u ∈ T, w875373 (u s) < m → u (Polynomial.aeval x f ^ m * c) < u s := by
    intro u hu hlt
    obtain ⟨⟨hlu, -⟩, -, hfu⟩ := (hT u).1 hu
    have w234091 := w025021 hlu
    have hf1 : 0 < w875373 (u (Polynomial.aeval x f)) := (w234091.2.2.2.2.1 _ hfx).1 hfu
    have w462571 := w643745 hlu hfx m
    have w542088 : (m : ℤ) ≤ m * w875373 (u (Polynomial.aeval x f)) :=
      le_mul_of_one_le_right (Nat.cast_nonneg m) hf1
    have hlt' : u (Polynomial.aeval x f ^ m) < u s := by
      refine lt_of_not_ge fun h => ?_
      have := (w234091.2.2.2.2.2.2.1 _ _ hs0 (pow_ne_zero _ hfx)).1 h
      omega
    calc u (Polynomial.aeval x f ^ m * c) = u (Polynomial.aeval x f ^ m) * u c := map_mul _ _ _
      _ ≤ u (Polynomial.aeval x f ^ m) * 1 := mul_le_mul_right (hI u hu c hc) _
      _ = u (Polynomial.aeval x f ^ m) := mul_one _
      _ < u s := hlt'
  refine ⟨b, hb, ?_, ?_⟩
  · have h1 : v (w * b) = v s := by
      have e : w * b = s + -(Polynomial.aeval x f ^ m * c) := by rw [w718680]; ring
      rw [e, Valuation.map_add_eq_of_lt_left v
        (by rw [Valuation.map_neg]; exact hfm v w573381 (by omega))]
    rw [map_mul, hwz, map_mul, w525928, mul_one] at h1
    have hvs : v s ≠ 0 := (Valuation.ne_zero_iff v).2 hs0
    exact mul_left_cancel₀ hvs (h1.trans (mul_one _).symm)
  · rcases eq_or_ne b 0 with w055743 | w055743
    · rw [w055743, map_zero]; exact zero_lt_one
    have w234091 := w025021 w831516
    have h1 : v' (w * b) ≤ v' s := by
      have e : w * b = s - Polynomial.aeval x f ^ m * c := by rw [w718680]; ring
      rw [e]
      exact (Valuation.map_sub v' _ _).trans (max_le le_rfl (hfm v' hv' (by omega)).le)
    have h2 := (w234091.2.2.2.2.2.2.1 _ _ (mul_ne_zero hw0 w055743) hs0).1 h1
    rw [w234091.2.1 _ _ hw0 w055743, hwz, w234091.2.1 _ _ hs0 w333658] at h2
    have h3 : w875373 (v' z) < 0 := by
      have : ¬ 0 ≤ w875373 (v' z) := fun h => absurd ((w234091.2.2.2.1 _ w333658).2 h) (not_le.2 w681218)
      omega
    exact (w234091.2.2.2.2.1 _ w055743).2 (by omega)

theorem w248097 {L : Type} [Field L] [Algebra ℂ L] {x a b : L} (ha : w098652 x a)
    (hb : w098652 x b) : w098652 x (a * b) := by
  unfold w098652 at *
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.mul (R := Polynomial ℂ) ha hb

theorem w518116 {L : Type} [Field L] [Algebra ℂ L] {x a : L} (ha : w098652 x a) (k : ℕ) :
    w098652 x (a ^ k) := by
  unfold w098652 at *
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.pow (R := Polynomial ℂ) ha k

theorem w575764 {L : Type} [Field L] [Algebra ℂ L] {x : L} {ι : Type} {S : Finset ι}
    {g : ι → L} (h : ∀ i ∈ S, w098652 x (g i)) : w098652 x (∏ i ∈ S, g i) := by
  unfold w098652 at *
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.prod (R := Polynomial ℂ) g h

theorem w335762 {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {T : Finset (Valuation L Γ)} {D : ℕ} (hT : w591434 f x T) (hfx : Polynomial.aeval x f ≠ 0)
    (hM : w698872 f x T) (hI : ∀ v ∈ T, ∀ e, w098652 x e → v e ≤ 1)
    (hD : ∀ v ∈ T, w875373 (v (Polynomial.aeval x f)) ≤ D)
    (hβ : ∀ v ∈ T, ∀ v' ∈ T, v ≠ v' → ∃ β, w098652 x β ∧ v β = 1 ∧ v' β < 1)
    {v : Valuation L Γ} (w573381 : v ∈ T) (M : ℕ) :
    ∃ ε, w098652 x ε ∧ (ε = 1 ∨ (M : ℤ) ≤ w875373 (v (ε - 1))) ∧
      ∀ v' ∈ T, v' ≠ v → ε = 0 ∨ (M : ℤ) ≤ w875373 (v' ε) := by
  classical
  obtain ⟨w940719, -, hvf⟩ := (hT v).1 w573381
  have w013595 : ∀ g, w553964 (v g) = 0 := w940719.1
  have hlg : ∀ v' ∈ T, ∀ g, w553964 (v' g) = 0 := fun v' hv' => ((hT v').1 hv').1.1
  have hβ' : ∀ v' : Valuation L Γ, ∃ β : L,
      v' ∈ T → v' ≠ v → w098652 x β ∧ v β = 1 ∧ v' β < 1 := by
    intro v'
    by_cases h : v' ∈ T ∧ v' ≠ v
    · obtain ⟨β, h1⟩ := hβ v w573381 v' h.1 (Ne.symm h.2)
      exact ⟨β, fun _ _ => h1⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose B hB using hβ'
  have hBe : ∀ v' ∈ T.erase v, w098652 x (B v') ∧ v (B v') = 1 ∧ v' (B v') < 1 := fun v' h =>
    hB v' (Finset.mem_of_mem_erase h) (Finset.ne_of_mem_erase h)
  have hB0 : ∀ v' ∈ T.erase v, B v' ≠ 0 := by
    intro v' h h0
    have := (hBe v' h).2.1
    rw [h0, map_zero] at this
    exact zero_ne_one this
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = M * D + M := ⟨_, rfl⟩
  obtain ⟨P, w799076⟩ : ∃ P : L, P = ∏ v' ∈ T.erase v, B v' := ⟨_, rfl⟩
  have w481115 : w098652 x P := w799076 ▸ w575764 (fun v' h => (hBe v' h).1)
  have w750973 : v P = 1 := by
    rw [w799076, map_prod]
    exact Finset.prod_eq_one (fun v' h => (hBe v' h).2.1)
  have hP0 : P ≠ 0 := by
    intro h
    rw [h, map_zero] at w750973
    exact zero_ne_one w750973
  have w430147 : ∀ v' ∈ T, v' ≠ v → 1 ≤ w875373 (v' P) := by
    intro v' w523785 w713276
    have hmem : v' ∈ T.erase v := Finset.mem_erase.2 ⟨w713276, w523785⟩
    have w221876 : ∏ v'' ∈ (T.erase v).erase v', B v'' ≠ 0 :=
      Finset.prod_ne_zero_iff.2 (fun v'' h => hB0 v'' (Finset.mem_of_mem_erase h))
    have w551013 : v' (∏ v'' ∈ (T.erase v).erase v', B v'') ≤ 1 := by
      rw [map_prod]
      exact Finset.prod_le_one
        (fun v'' h => hI v' w523785 _ (hBe v'' (Finset.mem_of_mem_erase h)).1)
    have w234091 := w025021 (hlg v' w523785)
    rw [w799076, ← Finset.mul_prod_erase _ _ hmem, w234091.2.1 _ _ (hB0 v' hmem) w221876]
    have h1 := (w234091.2.2.2.2.1 _ (hB0 v' hmem)).1 (hBe v' hmem).2.2
    have h2 := (w234091.2.2.2.1 _ w221876).1 w551013
    omega
  obtain ⟨w, hw⟩ : ∃ w : L, w = P ^ K := ⟨_, rfl⟩
  have w561134 : w098652 x w := hw ▸ w518116 w481115 K
  have hw0 : w ≠ 0 := hw ▸ pow_ne_zero _ hP0
  have hvw : v w = 1 := by rw [hw, map_pow, w750973, one_pow]
  have w186326 := w025021 w013595
  have w191218 : w875373 (v w) = 0 := (w186326.2.2.2.2.2.1 _ hw0).1 hvw
  have hwo : ∀ v' ∈ T, v' ≠ v → (K : ℤ) ≤ w875373 (v' w) := by
    intro v' w523785 w713276
    rw [hw, w785718 (hlg v' w523785) hP0]
    exact le_mul_of_one_le_right (Nat.cast_nonneg K) (w430147 v' w523785 w713276)
  have hKM : (M : ℤ) ≤ K := by
    rw [hK]
    push_cast
    nlinarith [Int.natCast_nonneg M, Int.natCast_nonneg D]
  obtain ⟨b, c, hb, hc, heq⟩ := hM w (w ^ 2) w561134 (w518116 w561134 2) M (by
    intro v' w523785
    rcases eq_or_ne v' v with rfl | w713276
    · right; left
      refine ⟨pow_ne_zero _ hw0, ?_⟩
      rw [map_pow, hvw, one_pow]
    · right; right
      have h1 := hwo v' w523785 w713276
      have hd := hD v' w523785
      have h2 : (M : ℤ) * w875373 (v' (Polynomial.aeval x f)) ≤ M * D :=
        mul_le_mul_of_nonneg_left hd (Int.natCast_nonneg M)
      have h3 : (M : ℤ) * D ≤ K := by rw [hK]; push_cast; omega
      omega)
  refine ⟨w * b, w248097 w561134 hb, ?_, ?_⟩
  · have key : (w * b - 1) * w = -(Polynomial.aeval x f ^ M * c) := by
      linear_combination (-1 : L) * heq
    by_cases hc0 : Polynomial.aeval x f ^ M * c = 0
    · left
      rw [hc0, neg_zero] at key
      have := (mul_eq_zero.1 key).resolve_right hw0
      exact sub_eq_zero.1 this
    · right
      have hε0 : w * b - 1 ≠ 0 := by
        intro h
        rw [h, zero_mul] at key
        exact hc0 (neg_eq_zero.1 key.symm)
      have w029106 : Polynomial.aeval x f ^ M ≠ 0 := left_ne_zero_of_mul hc0
      have w697155 : c ≠ 0 := right_ne_zero_of_mul hc0
      have hk := congrArg (fun g => w875373 (v g)) key
      simp only [Valuation.map_neg] at hk
      rw [w186326.2.1 _ _ hε0 hw0, w186326.2.1 _ _ w029106 w697155, w191218,
        w785718 w013595 hfx M] at hk
      have w617967 : 0 < w875373 (v (Polynomial.aeval x f)) := (w186326.2.2.2.2.1 _ hfx).1 hvf
      have w462086 : 0 ≤ w875373 (v c) := (w186326.2.2.2.1 _ w697155).1 (hI v w573381 c hc)
      have : (M : ℤ) ≤ M * w875373 (v (Polynomial.aeval x f)) :=
        le_mul_of_one_le_right (Int.natCast_nonneg M) w617967
      omega
  · intro v' w523785 w713276
    by_cases w055743 : b = 0
    · left
      rw [w055743, mul_zero]
    · right
      have w234091 := w025021 (hlg v' w523785)
      rw [w234091.2.1 _ _ hw0 w055743]
      have h1 := hwo v' w523785 w713276
      have h2 := (w234091.2.2.2.1 _ w055743).1 (hI v' w523785 b hb)
      omega

theorem w500891 {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {T : Finset (Valuation L Γ)} {D : ℕ} (hT : w591434 f x T) (hfx : Polynomial.aeval x f ≠ 0)
    (hM : w698872 f x T) (hI : ∀ v ∈ T, ∀ e, w098652 x e → v e ≤ 1)
    (hD : ∀ v ∈ T, w875373 (v (Polynomial.aeval x f)) ≤ D)
    (w762077 : ∀ g : L, ∃ a s : L, w098652 x a ∧ w098652 x s ∧ s ≠ 0 ∧ g = a / s)
    (hε : ∀ v ∈ T, ∀ M : ℕ, ∃ ε, w098652 x ε ∧ (ε = 1 ∨ (M : ℤ) ≤ w875373 (v (ε - 1))) ∧
      ∀ v' ∈ T, v' ≠ v → ε = 0 ∨ (M : ℤ) ≤ w875373 (v' ε))
    {v : Valuation L Γ} (w573381 : v ∈ T) (τ : L) (hτ : v τ ≤ 1) (M : ℕ) :
    ∃ b, w098652 x b ∧ (b = τ ∨ (M : ℤ) ≤ w875373 (v (b - τ))) ∧
      ∀ v' ∈ T, v' ≠ v → b = 0 ∨ (M : ℤ) ≤ w875373 (v' b) := by
  classical
  obtain ⟨a, s, ha, hs, hs0, w925897⟩ := w762077 τ
  by_cases ha0 : a = 0
  · refine ⟨0, (by
      letI : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
      exact isIntegral_zero),
    Or.inl ?_, fun _ _ _ => Or.inl rfl⟩
    rw [w925897, ha0, zero_div]
  have w618899 : ∀ w ∈ T, ∀ g, w553964 (w g) = 0 := fun w hw => ((hT w).1 hw).1.1
  have hint : ∀ w ∈ T, ∀ e, w098652 x e → e ≠ 0 → 0 ≤ w875373 (w e) := fun w hw e he he0 =>
    ((w025021 (w618899 w hw)).2.2.2.1 e he0).1 (hI w hw e he)
  have hf1 : ∀ w ∈ T, 1 ≤ w875373 (w (Polynomial.aeval x f)) := by
    intro w hw
    have := ((w025021 (w618899 w hw)).2.2.2.2.1 _ hfx).1 ((hT w).1 hw).2.2
    omega
  obtain ⟨S0, hS0⟩ : ∃ S0 : ℕ, S0 = ∑ w ∈ T, (w875373 (w s)).toNat := ⟨_, rfl⟩
  have hsS : ∀ w ∈ T, w875373 (w s) ≤ S0 := by
    intro w hw
    have h1 : (w875373 (w s)).toNat ≤ S0 := hS0 ▸
      Finset.single_le_sum (f := fun w => (w875373 (w s)).toNat) (fun _ _ => Nat.zero_le _) hw
    have h2 := Int.self_le_toNat (w875373 (w s))
    omega
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = M + S0 + 1 := ⟨_, rfl⟩
  obtain ⟨ε, w360091, w316566, hε0⟩ := hε v w573381 (m * D + M + S0 + 1)
  obtain ⟨-, w219563, -, w355786, w172270, -, -, w450759, -⟩ := w025021 (w618899 v w573381)
  have w551961 : τ ≠ 0 := by rw [w925897]; exact div_ne_zero ha0 hs0
  have w062708 : 0 ≤ w875373 (v τ) := (w355786 τ w551961).1 hτ
  have w994966 : w875373 (v s) ≤ w875373 (v a) := by
    have := w374021 (w618899 v w573381) ha0 hs0
    rw [← w925897] at this
    omega
  have w294612 : v ε = 1 := by
    rcases w316566 with h | h
    · rw [h, map_one]
    · by_cases h0 : ε - 1 = 0
      · rw [sub_eq_zero.mp h0, map_one]
      · have hlt : v (ε - 1) < 1 := (w172270 _ h0).2
          (lt_of_lt_of_le (Nat.cast_pos.mpr (Nat.succ_pos _)) h)
        have := Valuation.map_one_add_of_lt v hlt
        rwa [add_sub_cancel] at this
  have w500537 : ∀ w ∈ T, a * ε = 0 ∨ (s ≠ 0 ∧ w875373 (w s) ≤ w875373 (w (a * ε))) ∨
      (m : ℤ) * w875373 (w (Polynomial.aeval x f)) ≤ w875373 (w (a * ε)) := by
    intro w hw
    by_cases hwv : w = v
    · rw [hwv]
      refine Or.inr (Or.inl ⟨hs0, ?_⟩)
      rw [Valuation.map_mul, w294612, mul_one]
      exact w994966
    · rcases hε0 w hw hwv with h0 | w112245
      · left
        rw [h0, mul_zero]
      · by_cases w367768 : ε = 0
        · left
          rw [w367768, mul_zero]
        right; right
        rw [(w025021 (w618899 w hw)).2.1 a ε ha0 w367768]
        have h1 := hint w hw a ha ha0
        have h2 := mul_le_mul_of_nonneg_left (hD w hw) (Nat.cast_nonneg (α := ℤ) m)
        push_cast at w112245
        linarith
  obtain ⟨b, c, hb, hc, hbc⟩ := hM (a * ε) s
    (by
      letI : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
      exact IsIntegral.mul ha w360091) hs m w500537
  have hbe : b = (a * ε - Polynomial.aeval x f ^ m * c) / s := by
    rw [eq_div_iff hs0, hbc]
    ring
  have htail : ∀ w ∈ T, -(Polynomial.aeval x f ^ m * c / s) = 0 ∨
      (M : ℤ) ≤ w875373 (w (-(Polynomial.aeval x f ^ m * c / s))) := by
    intro w hw
    by_cases hc0 : c = 0
    · left
      rw [hc0, mul_zero, zero_div, neg_zero]
    right
    have hF0 : Polynomial.aeval x f ^ m ≠ 0 := pow_ne_zero _ hfx
    rw [Valuation.map_neg, w374021 (w618899 w hw) (mul_ne_zero hF0 hc0) hs0,
      (w025021 (w618899 w hw)).2.1 _ _ hF0 hc0, w171625 (w618899 w hw) hfx]
    have h1 := hint w hw c hc hc0
    have h2 := mul_le_mul_of_nonneg_left (hf1 w hw) (Nat.cast_nonneg (α := ℤ) m)
    have h3 := hsS w hw
    have h4 : (m : ℤ) = M + S0 + 1 := by rw [hm]; push_cast; ring
    linarith
  refine ⟨b, hb, ?_, ?_⟩
  ·
    have hsplit : b - τ = τ * (ε - 1) + -(Polynomial.aeval x f ^ m * c / s) := by
      rw [hbe, w925897]
      ring
    have w623877 : τ * (ε - 1) = 0 ∨ (M : ℤ) ≤ w875373 (v (τ * (ε - 1))) := by
      by_cases h0 : ε - 1 = 0
      · left
        rw [h0, mul_zero]
      right
      rcases w316566 with h | h
      · exact absurd (sub_eq_zero.mpr h) h0
      rw [w219563 _ _ w551961 h0]
      have h4 : 0 ≤ (m : ℤ) * (D : ℤ) := by positivity
      have h5 : (0 : ℤ) ≤ S0 := Nat.cast_nonneg _
      push_cast at h
      linarith
    rcases w450759 M _ _ w623877 (htail v w573381) with h | h
    · left
      rw [← hsplit] at h
      exact sub_eq_zero.mp h
    · right
      rwa [hsplit]
  ·
    intro w hw hwv
    obtain ⟨-, w636433, -, -, -, -, -, w009172, -⟩ := w025021 (w618899 w hw)
    have hsplit : b = a * ε / s + -(Polynomial.aeval x f ^ m * c / s) := by
      rw [hbe]
      ring
    have w623877 : a * ε / s = 0 ∨ (M : ℤ) ≤ w875373 (w (a * ε / s)) := by
      rcases hε0 w hw hwv with h | h
      · left
        rw [h, mul_zero, zero_div]
      by_cases w367768 : ε = 0
      · left
        rw [w367768, mul_zero, zero_div]
      right
      rw [w374021 (w618899 w hw) (mul_ne_zero ha0 w367768) hs0, w636433 _ _ ha0 w367768]
      have h1 := hint w hw a ha ha0
      have h2 := mul_le_mul_of_nonneg_left (hD w hw) (Nat.cast_nonneg (α := ℤ) m)
      have h3 := hsS w hw
      have h4 : 0 ≤ (m : ℤ) * (D : ℤ) := by positivity
      push_cast at h
      linarith
    rw [hsplit]
    exact w009172 M _ _ w623877 (htail w hw)

theorem w358882 {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {T : Finset (Valuation L Γ)} (hT : w591434 f x T)
    (hb : ∀ v ∈ T, ∀ τ : L, v τ ≤ 1 → ∀ M : ℕ, ∃ b, w098652 x b ∧ (b = τ ∨ (M : ℤ) ≤ w875373 (v (b - τ))) ∧
      ∀ v' ∈ T, v' ≠ v → b = 0 ∨ (M : ℤ) ≤ w875373 (v' b)) :
    ∀ (τ : Valuation L Γ → L) (m : ℕ), (∀ v ∈ T, v (τ v) ≤ 1) →
      ∃ e, w098652 x e ∧ ∀ v ∈ T, e = τ v ∨ (m : ℤ) ≤ w875373 (v (e - τ v)) := by
  intro τ m hτ
  have hb' : ∀ v ∈ T, ∃ b, w098652 x b ∧ (b = τ v ∨ (m : ℤ) ≤ w875373 (v (b - τ v))) ∧
      ∀ v' ∈ T, v' ≠ v → b = 0 ∨ (m : ℤ) ≤ w875373 (v' b) := fun v w573381 => hb v w573381 (τ v) (hτ v w573381) m
  choose! w296653 w577920 w532975 hbo using hb'
  refine ⟨∑ v ∈ T, w296653 v, ?_, ?_⟩
  · letI : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
    exact IsIntegral.sum (R := Polynomial ℂ) _ fun v w573381 => w577920 v w573381
  · intro v w573381
    have hlg : ∀ g, w553964 (v g) = 0 := ((hT v).mp w573381).1.1
    have hA := w025021 hlg
    have hsplit : ∑ v' ∈ T, w296653 v' - τ v = (w296653 v - τ v) + ∑ v' ∈ T.erase v, w296653 v' := by
      rw [← Finset.add_sum_erase T w296653 w573381]; ring
    have w220781 : ∑ v' ∈ T.erase v, w296653 v' = 0 ∨ (m : ℤ) ≤ w875373 (v (∑ v' ∈ T.erase v, w296653 v')) :=
      hA.2.2.2.2.2.2.2.2 _ _ _ fun v' hv' =>
        hbo v' (Finset.mem_of_mem_erase hv') v w573381 (Finset.ne_of_mem_erase hv').symm
    have w623877 : w296653 v - τ v = 0 ∨ (m : ℤ) ≤ w875373 (v (w296653 v - τ v)) := by
      rcases w532975 v w573381 with h | h
      · exact Or.inl (sub_eq_zero.mpr h)
      · exact Or.inr h
    rcases hA.2.2.2.2.2.2.2.1 (m : ℤ) _ _ w623877 w220781 with h | h
    · exact Or.inl (sub_eq_zero.mp (hsplit ▸ h))
    · exact Or.inr (hsplit ▸ h)

theorem w439356 {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L} {T : Finset (Valuation L Γ)}
    {D : ℕ} (hT : w591434 f x T) (hfx : Polynomial.aeval x f ≠ 0) (hM : w698872 f x T)
    (hI : ∀ v ∈ T, ∀ e, w098652 x e → v e ≤ 1) (hD : ∀ v ∈ T, w875373 (v (Polynomial.aeval x f)) ≤ D)
    (w762077 : ∀ g : L, ∃ a s : L, w098652 x a ∧ w098652 x s ∧ s ≠ 0 ∧ g = a / s) :
    ∀ (τ : Valuation L Γ → L) (m : ℕ), (∀ v ∈ T, v (τ v) ≤ 1) →
      ∃ e, w098652 x e ∧ ∀ v ∈ T, e = τ v ∨ (m : ℤ) ≤ w875373 (v (e - τ v)) := by
  have hβ : ∀ v ∈ T, ∀ v' ∈ T, v ≠ v' → ∃ β, w098652 x β ∧ v β = 1 ∧ v' β < 1 :=
    fun v w573381 v' hv' w713276 => w180672 hT hfx hM hI w762077 w573381 hv' w713276
  have hε := fun v (w573381 : v ∈ T) (M : ℕ) => w335762 hT hfx hM hI hD hβ w573381 M
  exact w358882 hT fun v w573381 τ hτ M => w500891 hT hfx hM hI hD w762077 hε w573381 τ hτ M

theorem w603859 {γ : Γ} (hl : w553964 γ = 0) (ho : 1 ≤ w875373 γ) : γ < 1 := by
  by_cases h0 : γ = 0
  · rw [h0]; exact zero_lt_one
  · rw [w697165 h0 hl, ← w029776, w451467]; omega

theorem w519123 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (w573381 : w877358 ℂ v)
    {c : ℂ} (hc : c ≠ 0) : v (algebraMap ℂ L c) = 1 := by
  have h0 : v (algebraMap ℂ L c) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (map_ne_zero (algebraMap ℂ L)).mpr hc
  rw [w697165 h0 (w573381.1 _), w573381.2 c, neg_zero, w029776]

theorem w159204 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (w573381 : w877358 ℂ v)
    (c : ℂ) : v (algebraMap ℂ L c) ≤ 1 := by
  by_cases hc : c = 0
  · rw [hc, map_zero, map_zero]; exact zero_le_one
  · exact le_of_eq (w519123 w573381 hc)

theorem w441551 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (w573381 : w877358 ℂ v)
    {x : L} (hx : v x ≤ 1) (h : Polynomial ℂ) : v (Polynomial.aeval x h) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  apply v.map_sum_le
  intro i _
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (w159204 w573381 _) (pow_le_one' hx i)

theorem w818249 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (z : L)
    (s : Multiset ℂ) (h : v ((s.map fun β => z - algebraMap ℂ L β).prod) < 1) :
    ∃ β ∈ s, v (z - algebraMap ℂ L β) < 1 := by
  induction s using Multiset.induction_on with
  | empty => simp at h
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul] at h
    by_cases ha : v (z - algebraMap ℂ L a) < 1
    · exact ⟨a, Multiset.mem_cons_self _ _, ha⟩
    · push Not at ha
      have hs : v ((s.map fun β => z - algebraMap ℂ L β).prod) < 1 := by
        by_contra hs
        push Not at hs
        exact absurd h (not_lt.mpr ((le_of_eq (one_mul 1).symm).trans (mul_le_mul' ha hs)))
      obtain ⟨β, hβ, w573381⟩ := ih hs
      exact ⟨β, Multiset.mem_cons_of_mem hβ, w573381⟩

theorem w727193 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (w573381 : w877358 ℂ v)
    {f : Polynomial ℤ} (hf : f ≠ 0) {x : L} (hfx : v (Polynomial.aeval x f) < 1) :
    ∃ α : ℂ, v (x - algebraMap ℂ L α) < 1 := by
  set F := f.map (Int.castRingHom ℂ) with hF
  have hF0 : F ≠ 0 := (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr hf
  have w728137 := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := F))
  have hx : Polynomial.aeval x f = algebraMap ℂ L F.leadingCoeff *
      (F.roots.map fun β => x - algebraMap ℂ L β).prod := by
    rw [← Polynomial.aeval_map_algebraMap ℂ x f, algebraMap_int_eq, ← hF]
    conv_lhs => rw [← w728137]
    simp [map_multiset_prod, Multiset.map_map]
  rw [hx, map_mul, w519123 w573381 (Polynomial.leadingCoeff_ne_zero.mpr hF0), one_mul] at hfx
  obtain ⟨α, _, hα⟩ := w818249 v x _ hfx
  exact ⟨α, hα⟩

theorem w195884 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (w573381 : w877358 ℂ v)
    {x e : L} {α : ℂ} (hx : v x ≤ 1) (he1 : v e ≤ 1) (hxa : v (x - algebraMap ℂ L α) < 1)
    (he : w098652 x e) : ∃ β : ℂ, v (e - algebraMap ℂ L β) < 1 := by
  obtain ⟨p, w527694, hp⟩ := he
  change Polynomial.eval₂ (Polynomial.aeval x).toRingHom e p = 0 at hp
  set q := p.map (Polynomial.evalRingHom α) with hq
  have hqm : q.Monic := w527694.map _
  have w220495 : ∀ c : Polynomial ℂ, (Polynomial.aeval x).toRingHom c -
      ((algebraMap ℂ L).comp (Polynomial.evalRingHom α)) c = (x - algebraMap ℂ L α) *
        Polynomial.aeval x ((c - Polynomial.C (c.eval α)) /ₘ (Polynomial.X - Polynomial.C α)) := by
    intro c
    have hr : (Polynomial.X - Polynomial.C α) *
        ((c - Polynomial.C (c.eval α)) /ₘ (Polynomial.X - Polynomial.C α)) =
          c - Polynomial.C (c.eval α) :=
      Polynomial.mul_divByMonic_eq_iff_isRoot.mpr (by simp)
    have h2 := congrArg (Polynomial.aeval x) hr
    simp only [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at h2
    rw [h2]
    simp
  have hdiff : Polynomial.eval₂ (Polynomial.aeval x).toRingHom e p -
      Polynomial.aeval e q = ∑ i ∈ Finset.range (p.natDegree + 1), (x - algebraMap ℂ L α) *
        (Polynomial.aeval x ((p.coeff i - Polynomial.C ((p.coeff i).eval α)) /ₘ
          (Polynomial.X - Polynomial.C α)) * e ^ i) := by
    rw [hq, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval₂_eq_sum_range,
      Polynomial.eval₂_eq_sum_range, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← sub_mul, w220495, mul_assoc]
  have w740289 : v (Polynomial.aeval e q) < 1 := by
    have hle : v (Polynomial.eval₂ (Polynomial.aeval x).toRingHom e p - Polynomial.aeval e q) ≤
        v (x - algebraMap ℂ L α) := by
      rw [hdiff]
      apply v.map_sum_le
      intro i _
      rw [map_mul]
      apply mul_le_of_le_one_right'
      rw [map_mul, map_pow]
      exact mul_le_one' (w441551 w573381 hx _) (pow_le_one' he1 i)
    rw [hp, zero_sub, Valuation.map_neg] at hle
    exact lt_of_le_of_lt hle hxa
  have w728137 := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hqm
    (IsAlgClosed.card_roots_eq_natDegree (p := q))
  have w000881 : Polynomial.aeval e q = (q.roots.map fun β => e - algebraMap ℂ L β).prod := by
    conv_lhs => rw [← w728137]
    simp [map_multiset_prod, Multiset.map_map]
  rw [w000881] at w740289
  obtain ⟨β, _, hβ⟩ := w818249 v e _ w740289
  exact ⟨β, hβ⟩

theorem w339445 {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} {T : Finset (Valuation L Γ)} (hP : v932501 n c f Φ L x y) (hT : w591434 f x T) (hI : w469005 Φ f x T) :
    ∀ v ∈ T, ∀ g : Fin 2 → L, (∀ j, v (g j) ≤ 1) → ∃ q : Fin 2 → ℂ, q ≠ 0 ∧ v (∑ j, q j • g j) < 1 := by
  intro v w573381 g hg
  have w674706 := (hT v).mp w573381
  have w618899 := w674706.1
  have hxI : w098652 x x := by
    unfold w098652
    refine ⟨Polynomial.X - Polynomial.C Polynomial.X, Polynomial.monic_X_sub_C _, ?_⟩
    change Polynomial.eval₂ (Polynomial.aeval x).toRingHom x _ = 0
    simp
  have hx : v x ≤ 1 := hI.1 v w573381 x hxI
  have hf : f ≠ 0 := by
    intro h0
    have := hP.cover.1.1.ne_zero
    rw [h0, Polynomial.map_zero] at this
    exact this rfl
  obtain ⟨α, hα⟩ := w727193 w618899 hf w674706.2.2
  have res : ∀ h : L, v h ≤ 1 → ∃ β : ℂ, v (h - algebraMap ℂ L β) < 1 := by
    intro h hh
    obtain ⟨e, he, hE⟩ := hI.2.2 (fun v' => if v' = v then h else 0) 1 (by
      intro v' _
      split_ifs with hv'
      · subst hv'; exact hh
      · rw [map_zero]; exact zero_le_one)
    have h1 : v (e - h) < 1 := by
      rcases hE v w573381 with h' | h' <;> rw [if_pos rfl] at h'
      · rw [h', sub_self, map_zero]; exact zero_lt_one
      · exact w603859 (w618899.1 _) (by exact_mod_cast h')
    obtain ⟨β, hβ⟩ := w195884 w618899 hx (hI.1 v w573381 e he) hα he
    refine ⟨β, ?_⟩
    have hs : h - algebraMap ℂ L β = (e - algebraMap ℂ L β) - (e - h) := by ring
    rw [hs]
    exact lt_of_le_of_lt (v.map_sub _ _) (max_lt hβ h1)
  obtain ⟨c0, hc0⟩ := res (g 0) (hg 0)
  obtain ⟨c1, hc1⟩ := res (g 1) (hg 1)
  by_cases hz : c0 = 0 ∧ c1 = 0
  · refine ⟨![1, 0], ?_, ?_⟩
    · intro h0
      have := congrFun h0 0
      simp at this
    · rw [hz.1, map_zero, sub_zero] at hc0
      simpa [Fin.sum_univ_two] using hc0
  · refine ⟨![c1, -c0], ?_, ?_⟩
    · intro h0
      apply hz
      have e0 := congrFun h0 0
      have e1 := congrFun h0 1
      simp at e0 e1
      exact ⟨e1, e0⟩
    · have hs : ∑ j, ![c1, -c0] j • g j = algebraMap ℂ L c1 * (g 0 - algebraMap ℂ L c0) -
          algebraMap ℂ L c0 * (g 1 - algebraMap ℂ L c1) := by
        simp only [Fin.sum_univ_two, Algebra.smul_def, Matrix.cons_val_zero, Matrix.cons_val_one,
          map_neg]
        ring
      rw [hs]
      refine lt_of_le_of_lt (v.map_sub _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (w159204 w618899 c1)) hc0
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (w159204 w618899 c0)) hc1

theorem w392694 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (w573381 : w877358 ℂ v) {g : L} (hg : g ≠ 0) : v g = w131318 (-w875373 (v g)) :=
  w697165 ((Valuation.ne_zero_iff v).mpr hg) (w573381.1 g)

theorem w940797 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (w573381 : w877358 ℂ v) {q : ℂ} (hq : q ≠ 0) : v (algebraMap ℂ L q) = 1 := by
  rw [w392694 w573381 ((map_ne_zero _).mpr hq), w573381.2 q, neg_zero, w029776]

theorem w536272 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (w573381 : w877358 ℂ v) (q : ℂ) : v (algebraMap ℂ L q) ≤ 1 := by
  by_cases hq : q = 0
  · simp [hq]
  · exact (w940797 w573381 hq).le

theorem w409327 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (w573381 : w877358 ℂ v) {t : L} (ht : w875373 (v t) = 1) (k : ℕ) :
    v t ^ k = w131318 (-k) := by
  induction k with
  | zero => simp [w029776]
  | succ k ih =>
    rw [pow_succ, ih, w392694 w573381 (w781159 ht), ht, w739442]
    congr 1
    push_cast
    ring

theorem w011258 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (w573381 : w877358 ℂ v) {t : L} (ht : w875373 (v t) = 1) {z : L} (hz : v z < 1) :
    v z ≤ v t := by
  by_cases z0 : z = 0
  · simp [z0]
  have h := w409327 w573381 ht 1
  rw [pow_one] at h
  rw [w392694 w573381 z0, ← w029776, w451467] at hz
  rw [h, w392694 w573381 z0, w317554]
  push_cast
  omega

theorem w500089 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (w573381 : w877358 ℂ v) {t : L} (ht : w875373 (v t) = 1) {z : L} (z0 : z ≠ 0) {k : ℕ}
    (h : v z ≤ v t ^ k) : (k : ℤ) ≤ w875373 (v z) := by
  rw [w409327 w573381 ht, w392694 w573381 z0, w317554] at h
  omega

def w630594 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (w573381 : w877358 ℂ v) (t : L)
    (k : ℕ) : Submodule ℂ L where
  carrier := {z | v z ≤ v t ^ k}
  add_mem' := fun {a b} ha hb => (v.map_add a b).trans (max_le ha hb)
  zero_mem' := by simp
  smul_mem' := fun q z hz => by
    show v (q • z) ≤ _
    rw [Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' (w536272 w573381 q)).trans hz

theorem w505988 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} {D : Type}
    [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D] (w573381 : w877358 ℂ v) {t : L}
    (ht : w875373 (v t) = 1) (hm : ∀ g : Fin 2 → L, (∀ j, v (g j) ≤ 1) →
      ∃ q : Fin 2 → ℂ, q ≠ 0 ∧ v (∑ j, q j • g j) < 1) (e : D →ₗ[ℂ] L) (m : ℕ) :
    finrank ℂ ((w630594 v w573381 t m).comap e) ≤
      finrank ℂ ((w630594 v w573381 t (m + 1)).comap e) + 1 := by
  set U := (w630594 v w573381 t m).comap e
  set U' := (w630594 v w573381 t (m + 1)).comap e
  have hut := w781159 ht
  let W : Submodule ℂ U := U'.comap U.subtype
  have h1 := Submodule.finrank_quotient_add_finrank W
  have h2 : finrank ℂ W ≤ finrank ℂ U' := by
    rw [← Submodule.finrank_map_subtype_eq U W]
    exact Submodule.finrank_mono (Submodule.map_le_iff_le_comap.mpr le_rfl)
  by_contra hlt
  push Not at hlt
  have hq : 2 ≤ finrank ℂ (U ⧸ W) := by omega
  let b := Module.finBasis ℂ (U ⧸ W)
  let w : Fin 2 → U ⧸ W := fun j => b (Fin.castLE hq j)
  have hw : LinearIndependent ℂ w := b.linearIndependent.comp _ (Fin.castLE_injective hq)
  choose u hu using fun j => Submodule.Quotient.mk_surjective W (w j)
  let g : Fin 2 → L := fun j => e (u j) / t ^ m
  have hg : ∀ j, v (g j) ≤ 1 := by
    intro j
    have hmem : v (e (u j)) ≤ v t ^ m := (u j).2
    rw [map_div₀, map_pow]
    exact div_le_one_of_le₀ hmem zero_le
  obtain ⟨q, w190203, hqv⟩ := hm g hg
  have hsum : ((∑ j, q j • u j : U) : D) ∈ U' := by
    show v (e _) ≤ v t ^ (m + 1)
    have he : e ((∑ j, q j • u j : U) : D) = t ^ m * ∑ j, q j • g j := by
      simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, Finset.mul_sum, g]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_smul_comm, mul_div_cancel₀ _ (pow_ne_zero _ hut)]
    rw [he, map_mul, map_pow, pow_succ]
    gcongr
    exact w011258 w573381 ht hqv
  have hz : ∑ j, q j • w j = 0 := by
    have hW : (∑ j, q j • u j : U) ∈ W := hsum
    calc ∑ j, q j • w j = W.mkQ (∑ j, q j • u j : U) := by
          simp only [map_sum, map_smul, Submodule.mkQ_apply, hu]
      _ = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hW
  exact w190203 (funext (Fintype.linearIndependent_iff.mp hw q hz))

theorem w518795 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} {D : Type}
    [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D] (w573381 : w877358 ℂ v) {t : L}
    (ht : w875373 (v t) = 1) (hm : ∀ g : Fin 2 → L, (∀ j, v (g j) ≤ 1) →
      ∃ q : Fin 2 → ℂ, q ≠ 0 ∧ v (∑ j, q j • g j) < 1) (e : D →ₗ[ℂ] L)
    (hint : ∀ d, v (e d) ≤ 1) (k : ℕ) :
    finrank ℂ D ≤ finrank ℂ ((w630594 v w573381 t k).comap e) + k := by
  induction k with
  | zero =>
    have h0 : (w630594 v w573381 t 0).comap e = ⊤ := by
      ext d
      simp only [Submodule.mem_comap, Submodule.mem_top, iff_true]
      show v (e d) ≤ v t ^ 0
      rw [pow_zero]
      exact hint d
    rw [h0, finrank_top]
    simp
  | succ k ih =>
    have h := w505988 w573381 ht hm e k
    omega

theorem w664258 {D : Type} [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D] {ι : Type}
    (T : Finset ι) (P : ι → Submodule ℂ D) (c : ι → ℕ)
    (h : ∀ i ∈ T, finrank ℂ D ≤ finrank ℂ (P i) + c i) :
    finrank ℂ D ≤ finrank ℂ ↥(T.inf P) + ∑ i ∈ T, c i := by
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty, finrank_top]
    simp
  | @insert a T ha ih =>
    rw [Finset.inf_insert, Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self _ _)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have h3 := Submodule.finrank_sup_add_finrank_inf_eq (P a) (T.inf P)
    have h4 := Submodule.finrank_le (P a ⊔ T.inf P)
    omega

theorem w869026 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (w573381 : w877358 ℂ v)
    {f : Polynomial ℤ} (hf : 0 < f.natDegree) {x : L} (h : v (Polynomial.aeval x f) < 1) :
    v x ≤ 1 := by
  by_contra hx
  push Not at hx
  have w029106 : f ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hf
  have hd := w699640 hx (Finset.range (f.natDegree + 1)) (fun i => (f.coeff i : L)) id
    f.natDegree (by simp) ?_ ?_
  · rw [Polynomial.aeval_eq_sum_range] at h
    simp only [zsmul_eq_mul, id] at h hd
    rw [hd] at h
    exact absurd h (not_lt.mpr (one_le_pow₀ hx.le))
  · show v ((f.coeff f.natDegree : ℤ) : L) = 1
    rw [← map_intCast (algebraMap ℂ L)]
    refine w940797 w573381 ?_
    exact_mod_cast Polynomial.leadingCoeff_ne_zero.mpr w029106
  · intro i hi _
    simp only [Finset.mem_range] at hi
    refine ⟨by simp only [id]; omega, ?_⟩
    show v ((f.coeff i : ℤ) : L) ≤ 1
    rw [← map_intCast (algebraMap ℂ L)]
    exact w536272 w573381 _

theorem w669093 {L : Type} [Field L] [Algebra ℂ L] (Φ : MvPolynomial (Fin 2) ℂ)
    (x y : L) :
    aeval ![x, y] Φ = ∑ m ∈ Φ.support, (algebraMap ℂ L (Φ.coeff m) * x ^ m 0) * y ^ m 1 := by
  rw [aeval_def, eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_two, mul_assoc]

theorem w578807 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (w573381 : w877358 ℂ v)
    {Φ : MvPolynomial (Fin 2) ℂ} {x y : L} (hx : v x ≤ 1) (h0 : aeval ![x, y] Φ = 0)
    (hm : Finsupp.single 1 Φ.totalDegree ∈ Φ.support) : v y ≤ 1 := by
  by_contra hy
  push Not at hy
  have hd := w699640 hy Φ.support (fun m => algebraMap ℂ L (Φ.coeff m) * x ^ m 0)
    (fun m => m 1) (Finsupp.single 1 Φ.totalDegree) hm ?_ ?_
  · have hpos : 0 < v y ^ Φ.totalDegree := pow_pos (zero_lt_one.trans hy) _
    rw [← w669093, h0, map_zero, Finsupp.single_eq_same] at hd
    exact hpos.ne hd
  · have w783849 : (Finsupp.single (1 : Fin 2) Φ.totalDegree) 0 = 0 := by simp
    simp only [w783849, pow_zero, mul_one]
    exact w940797 w573381 (MvPolynomial.mem_support_iff.mp hm)
  · intro m hm' w713276
    have htd := le_totalDegree hm'
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at htd
    refine ⟨?_, ?_⟩
    · show m 1 < (Finsupp.single 1 Φ.totalDegree) 1
      rw [Finsupp.single_eq_same]
      by_contra hc
      apply w713276
      ext i
      fin_cases i <;> simp <;> omega
    · rw [map_mul, map_pow]
      exact mul_le_one' (w536272 w573381 _) (pow_le_one' hx _)

theorem w621968 {Φ : MvPolynomial (Fin 2) ℂ}
    (h : (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
      Polynomial ℂ).natDegree = Φ.totalDegree)
    (hde : 0 < Φ.totalDegree) : Finsupp.single 1 Φ.totalDegree ∈ Φ.support := by
  by_contra hn
  have w264725 : ∀ m ∈ (homogeneousComponent Φ.totalDegree Φ).support, m 1 < Φ.totalDegree := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, coeff_homogeneousComponent] at hm
    split_ifs at hm with w795580
    · have w759193 : m ∈ Φ.support := MvPolynomial.mem_support_iff.mpr hm
      have htd := le_totalDegree w759193
      rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at htd
      by_contra hc
      apply hn
      convert w759193
      ext i
      fin_cases i <;> simp <;> omega
    · exact absurd rfl hm
  have hle : (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
      Polynomial ℂ).natDegree ≤ Φ.totalDegree - 1 := by
    rw [aeval_def, eval₂_eq']
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro m hm
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul]
    have := w264725 m hm
    calc _ ≤ (algebraMap ℂ (Polynomial ℂ)
            ((homogeneousComponent Φ.totalDegree Φ).coeff m)).natDegree
          + (Polynomial.X ^ m 1 : Polynomial ℂ).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 0 + m 1 := add_le_add (by simp) (Polynomial.natDegree_X_pow_le _)
      _ ≤ Φ.totalDegree - 1 := by omega
  omega

theorem w888138 (Φ Q : MvPolynomial (Fin 2) ℂ) (hΦ : Φ ≠ 0) (hQ : Q ≠ 0) :
    degreeOf 1 Φ ≤ degreeOf 1 (Φ * Q) := by
  have key : ∀ P : MvPolynomial (Fin 2) ℂ,
      degreeOf 1 P = (finSuccEquiv ℂ 1 (rename (Equiv.swap (0 : Fin 2) 1) P)).natDegree := by
    intro P
    rw [natDegree_finSuccEquiv]
    have h := degreeOf_rename_of_injective (p := P) (Equiv.swap (0 : Fin 2) 1).injective 1
    rw [Equiv.swap_apply_right] at h
    exact h.symm
  have w713276 : ∀ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 →
      finSuccEquiv ℂ 1 (rename (Equiv.swap (0 : Fin 2) 1) P) ≠ 0 := by
    intro P hP
    rw [map_ne_zero_iff _ (finSuccEquiv ℂ 1).injective]
    exact (map_ne_zero_iff _ (rename_injective _ (Equiv.swap (0 : Fin 2) 1).injective)).mpr hP
  rw [key Φ, key (Φ * Q), map_mul, map_mul, Polynomial.natDegree_mul (w713276 Φ hΦ) (w713276 Q hQ)]
  omega

theorem w999320 {L : Type} [Field L] [Algebra ℂ L] {Φ : MvPolynomial (Fin 2) ℂ} {x y : L}
    (w512847 : w948463 Φ x y) {de : ℕ} (hde : 0 < de) (w795580 : Finsupp.single 1 de ∈ Φ.support)
    (I : Finset (ℕ × ℕ)) (hI : ∀ p ∈ I, p.2 < de) (g : I → ℂ)
    (hg : ∑ p, g p • (x ^ p.1.1 * y ^ p.1.2) = 0) : g = 0 := by
  set P : MvPolynomial (Fin 2) ℂ :=
    ∑ p : I, monomial (Finsupp.single 0 p.1.1 + Finsupp.single 1 p.1.2) (g p) with w799076
  have w639332 : ∀ p : I, P.coeff (Finsupp.single 0 p.1.1 + Finsupp.single 1 p.1.2) = g p := by
    intro p
    rw [w799076, coeff_sum, Finset.sum_eq_single p]
    · rw [coeff_monomial, if_pos rfl]
    · intro b _ hb
      rw [coeff_monomial, if_neg]
      intro h
      apply hb
      have h0 := congrArg (fun m => m 0) h
      have h1 := congrArg (fun m => m 1) h
      simp at h0 h1
      exact Subtype.ext (Prod.ext h0 h1)
    · intro h
      exact absurd (Finset.mem_univ p) h
  have heval : aeval ![x, y] P = 0 := by
    rw [← hg, w799076, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [aeval_monomial, Algebra.smul_def,
      Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]),
      Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp)]
    simp
  by_contra w713276
  have hP : P ≠ 0 := by
    intro h
    apply w713276
    funext p
    rw [← w639332 p, h]
    simp
  obtain ⟨Q, hQ⟩ := w512847 P heval
  have w307765 : Q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hQ
    exact hP hQ
  have w120671 : Φ ≠ 0 := by
    intro h
    rw [h, zero_mul] at hQ
    exact hP hQ
  have h1 := w888138 _ _ w120671 w307765
  rw [← hQ] at h1
  have h2 : de ≤ degreeOf 1 Φ := by simpa using le_degreeOf_of_mem_support 1 w795580
  have h3 : degreeOf 1 P < de := by
    rw [degreeOf_lt_iff hde]
    intro m hm
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp (support_sum hm)
    have hm' := support_monomial_subset hp
    rw [Finset.mem_singleton] at hm'
    subst hm'
    simpa using hI p.1 p.2
  omega

theorem w545839 {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} {T : Finset (Valuation L Γ)} {cl : Valuation L Γ → Fin 4 × Fin 7}
    (hP : v932501 n c f Φ L x y) (hT : w591434 f x T) (hm : w539031 c x y T cl)
    (hs : ∑ v ∈ T, 84 / v490912 (cl v).2 + 168 * Φ.totalDegree < 84 * Φ.totalDegree * f.natDegree) :
    w026782 n f x y T cl := by
  obtain ⟨R, hR⟩ : ∃ R, R = n ^ 2 + n + 1 := ⟨_, rfl⟩
  have w486942 : 0 < Φ.totalDegree := by
    by_contra h
    have h0 : Φ.totalDegree = 0 := by omega
    rw [h0] at hs
    simp at hs
  have hden : Φ.totalDegree ≤ n := hP.w403806.2
  have hN : v258725 n = 84 * R := by rw [hR]; rfl
  obtain ⟨w382736, w115014, w896231⟩ := w997995 hR hden w486942 hs
  have hsupp := w621968 (hP.inf _ rfl).1 w486942
  have w512847 := (w006472 hP).1
  have h0 : aeval ![x, y] Φ = 0 := hP.field.2.2.2.1
  set de := Φ.totalDegree with w021694
  set M := 84 * R * f.natDegree - 2 * (84 * R) - 1 with w357003
  let I : Finset (ℕ × ℕ) := Finset.range (M + 2 - de) ×ˢ Finset.range de
  let e : (I → ℂ) →ₗ[ℂ] L := Fintype.linearCombination ℂ (fun p : I => x ^ p.1.1 * y ^ p.1.2)
  have hinj : ∀ g, e g = 0 → g = 0 := fun g hg =>
    w999320 w512847 w486942 hsupp I
      (fun p hp => Finset.mem_range.mp (Finset.mem_product.mp hp).2) g hg
  have w618899 : ∀ v ∈ T, w877358 ℂ v ∧ (∃ t, w875373 (v t) = 1) ∧ v (Polynomial.aeval x f) < 1 :=
    fun v w573381 => (hT v).mp w573381
  let tt : Valuation L Γ → L := fun v => if h : ∃ t, w875373 (v t) = 1 then h.choose else 0
  have w654578 : ∀ v ∈ T, w875373 (v (tt v)) = 1 := fun v w573381 => by
    simp only [tt, dif_pos (w618899 v w573381).2.1]
    exact (w618899 v w573381).2.1.choose_spec
  have hint : ∀ v ∈ T, ∀ g, v (e g) ≤ 1 := by
    intro v w573381 g
    have hvx := w869026 (w618899 v w573381).1 (by omega : 0 < f.natDegree) (w618899 v w573381).2.2
    have hvy := w578807 (w618899 v w573381).1 hvx h0 hsupp
    rw [Fintype.linearCombination_apply]
    apply v.map_sum_le
    intro p _
    rw [Algebra.smul_def, map_mul, map_mul, map_pow, map_pow]
    exact mul_le_one' (w536272 (w618899 v w573381).1 _)
      (mul_le_one' (pow_le_one' hvx _) (pow_le_one' hvy _))
  let K : Valuation L Γ → ℕ := fun v => v258725 n / v490912 (cl v).2
  let P : T → Submodule ℂ (I → ℂ) := fun v =>
    (w630594 v.1 (w618899 v.1 v.2).1 (tt v.1) (K v.1)).comap e
  have w875786 := w664258 T.attach P (fun v => K v.1) (fun v _ =>
    w518795 (w618899 v.1 v.2).1 (w654578 v.1 v.2) (hm v.1 v.2).2 e (hint v.1 v.2) (K v.1))
  have w030415 : ∑ v ∈ T.attach, K v.1 = R * ∑ v ∈ T, 84 / v490912 (cl v).2 := by
    rw [Finset.sum_attach T (fun v => K v), Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [K, w255104, ← hR]
    ring
  have hfr : finrank ℂ (I → ℂ) = (M + 2 - de) * de := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Finset.card_product,
      Finset.card_range, Finset.card_range]
  have w713276 : T.attach.inf P ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at w875786
    omega
  obtain ⟨g, hgmem, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w713276
  set A : MvPolynomial (Fin 2) ℂ := ∑ p : I, C (g p) * X 0 ^ p.1.1 * X 1 ^ p.1.2 with w948971
  have w000881 : aeval ![x, y] A = e g := by
    simp [w948971, e, Fintype.linearCombination_apply, Algebra.smul_def, map_sum, mul_assoc]
  refine ⟨A, ?_, ?_, ?_⟩
  · have hA : A.totalDegree ≤ M := by
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun p _ => ?_)
      have hp := Finset.mem_product.mp p.2
      rw [Finset.mem_range, Finset.mem_range] at hp
      calc _ ≤ (C (g p) * X 0 ^ p.1.1 : MvPolynomial (Fin 2) ℂ).totalDegree
            + (X 1 ^ p.1.2 : MvPolynomial (Fin 2) ℂ).totalDegree := totalDegree_mul _ _
        _ ≤ (C (g p) : MvPolynomial (Fin 2) ℂ).totalDegree
            + (X 0 ^ p.1.1 : MvPolynomial (Fin 2) ℂ).totalDegree
            + (X 1 ^ p.1.2 : MvPolynomial (Fin 2) ℂ).totalDegree := by
          gcongr
          exact totalDegree_mul _ _
        _ = p.1.1 + p.1.2 := by simp [totalDegree_C, totalDegree_X_pow]
        _ ≤ M := by omega
    rw [hN]
    omega
  · rw [w000881]
    exact fun h => hg0 (hinj g h)
  · intro v w573381
    have hmem : g ∈ P ⟨v, w573381⟩ := SetLike.le_def.mp
      (Finset.inf_le (f := P) (Finset.mem_attach T ⟨v, w573381⟩)) hgmem
    have hle : v (e g) ≤ v (tt v) ^ K v := hmem
    rw [w000881]
    exact w500089 (w618899 v w573381).1 (w654578 v w573381) (fun h => hg0 (hinj g h)) hle

theorem w687867 (f : Polynomial ℤ) :
    (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f).totalDegree ≤ f.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  refine (totalDegree_smul_le _ _).trans ?_
  rw [totalDegree_X_pow]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)

theorem w333271 {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L]
    {x y u w b e : L} {m w496364 w700898 w808137 : ℕ} (hf : f.map (Int.castRingHom ℂ) ≠ 0)
    (hN : w865072 n f x y) (he : w098652 x e)
    (hu : w003084 n f x y w496364 u) (hw : w003084 n f x y w700898 w) (hb : w003084 n f x y w808137 b)
    (heq : u = w * b + Polynomial.aeval x f ^ m * e) :
    w003084 n f x y (2 * n ^ 2 * f.natDegree + w496364 + w700898 + w808137) e := by
  obtain ⟨w205455, w577635, hu⟩ := hu
  obtain ⟨w353565, w106157, hw⟩ := hw
  obtain ⟨w497977, hPb, hb⟩ := hb
  have w974735 : aeval ![x, y] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f) =
      Polynomial.aeval x f := by
    have h := Polynomial.aeval_algHom_apply ((aeval ![x, y]).restrictScalars ℤ)
      (X 0 : MvPolynomial (Fin 2) ℂ) f
    simpa using h.symm
  refine hN e he ((f.map (Int.castRingHom ℂ)) ^ (m + 2 * n ^ 2))
    ((Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f) ^ (2 * n ^ 2) * w205455 - w353565 * w497977) _
    (pow_ne_zero _ hf) ?_ ?_
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have h1 := (totalDegree_pow (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f)
        (2 * n ^ 2)).trans (Nat.mul_le_mul_left (2 * n ^ 2) (w687867 f))
      linarith
    · refine (totalDegree_mul _ _).trans ((Nat.add_le_add w106157 hPb).trans ?_)
      generalize 2 * n ^ 2 * f.natDegree = K
      omega
  · rw [map_sub, map_mul, map_mul, map_pow, w974735, hu, hw, hb, map_pow, ← algebraMap_int_eq,
      Polynomial.aeval_map_algebraMap, heq]
    ring

theorem w606394 {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x y : L}
    {T : Finset (Valuation L Γ)} (hf : f.map (Int.castRingHom ℂ) ≠ 0)
    (w795580 : f.natDegree ≤ 6 * n ^ 2) (hM : w698872 f x T) (hR : v900284 n f x y)
    (hN : w865072 n f x y) (hW : w835462 n f x y) : w448097 n f x y T := by
  intro u w hu hw m w496364 w700898 w070485 w226332 hm hB hloc
  obtain ⟨b₀, c₀, hb₀, hc₀, huw⟩ := hM u w hu hw m hloc
  obtain ⟨b, w', hb, hw', hbw, w285842⟩ := hR b₀ hb₀ m
  have hc : w098652 x (c₀ + w * w') := by
    let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
    exact hc₀.add (hw.mul hw')
  have heq : u = w * b + Polynomial.aeval x f ^ m * (c₀ + w * w') := by
    rw [huw, hbw]; ring
  have w291209 := w333271 hf hN hc w070485 w226332 w285842 heq
  have hc' := w617291 w795580 hm hB
  refine ⟨b, c₀ + w * w', hW _ _ hb w285842 ?_, hW _ _ hc w291209 hc', heq⟩
  refine le_trans (Nat.mul_le_mul_left n ?_) hc'
  omega

theorem w306204 {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x y e : L}
    {B B' : ℕ} (h : w003084 n f x y B e) (hB : B ≤ B') : w003084 n f x y B' e := by
  obtain ⟨P, hP, hE⟩ := h
  exact ⟨P, hP.trans hB, hE⟩


theorem w814637 {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} {T : Finset (Valuation L Γ)} (hP : v932501 n c f Φ L x y) (hT : w591434 f x T) (hM : w698872 f x T)
    (hI : w469005 Φ f x T) (hR : v900284 n f x y) (hN : w865072 n f x y) (hW : w835462 n f x y)
    (cl : Valuation L Γ → Fin 4 × Fin 7) :
    w448097 n f x y T ∧ ∃ (ϖ : L) (ε : Fin 4 → Fin 7 → L), w644963 n f x y T cl ϖ ε := by
  have hsep := hP.cover.1.1
  have w795580 : f.natDegree ≤ 6 * n ^ 2 := hP.cover.1.2.1
  have hf : f.map (Int.castRingHom ℂ) ≠ 0 := by
    have hq : f.map (Int.castRingHom ℚ) ≠ 0 := hsep.ne_zero
    have w029106 : f ≠ 0 := fun h => hq (by rw [h, Polynomial.map_zero])
    exact (Polynomial.map_ne_zero_iff (RingHom.injective_int (Int.castRingHom ℂ))).2 w029106
  refine ⟨w606394 hf w795580 hM hR hN hW, ?_⟩
  have w618899 : ∀ v ∈ T, (∀ g, w553964 (v g) = 0) ∧ w875373 (v 1) = 0 := fun v w573381 => by
    obtain ⟨hp, -, -⟩ := (hT v).1 w573381
    exact ⟨hp.1, by simpa using hp.2 1⟩
  have hfv : ∀ v ∈ T, v (Polynomial.aeval x f) < 1 := fun v w573381 => ((hT v).1 w573381).2.2
  let τ : Valuation L Γ → L := fun v => if h : ∃ t, w875373 (v t) = 1 then h.choose else 0
  have hτ : ∀ v ∈ T, w875373 (v (τ v)) = 1 := fun v w573381 => by
    have h := ((hT v).1 w573381).2.1
    simp only [τ]
    split_ifs with h'
    · exact h'.choose_spec
    · exact absurd h h'
  have w551961 : ∀ v ∈ T, τ v ≠ 0 := fun v w573381 h => by
    have := hτ v w573381
    rw [h, map_zero] at this
    simp [w875373] at this
  have hτ1 : ∀ v ∈ T, v (τ v) ≤ 1 := fun v w573381 =>
    ((w662000 (w618899 v w573381).1 (w551961 v w573381) one_ne_zero).2
      (by rw [(w618899 v w573381).2, hτ v w573381]; norm_num)).trans_eq (map_one v)
  obtain ⟨e, he, w284325⟩ := hI.2.2 τ 2 hτ1
  obtain ⟨ϖ, w, hϖ, hw, hee, hnum⟩ := hR e he 2
  have w451938 : ∀ v ∈ T, w875373 (v ϖ) = 1 := by
    intro v w573381
    rcases w409194 (w618899 v w573381).1 (w618899 v w573381).2 (hfv v w573381) (hI.1 v w573381 w hw) hee (w284325 v w573381)
      with h | h
    · rw [h]
      exact hτ v w573381
    · have w713276 : ϖ - τ v ≠ 0 := by
        intro h0
        rw [h0, map_zero] at h
        simp [w875373] at h
      have hlt : v (ϖ - τ v) < v (τ v) := by
        rw [← not_le, w662000 (w618899 v w573381).1 (w551961 v w573381) w713276, hτ v w573381]
        push_cast at h
        omega
      have := Valuation.map_add_eq_of_lt_right v hlt
      rw [sub_add_cancel] at this
      rw [this]
      exact hτ v w573381
  let σ : Fin 4 → Fin 7 → Valuation L Γ → L := fun i a v => if cl v = (i, a) then 1 else 0
  have hσ1 : ∀ i a, ∀ v ∈ T, v (σ i a v) ≤ 1 := by
    intro i a v _
    simp only [σ]
    split_ifs <;> simp
  have hE : ∀ i a, ∃ e', w098652 x e' ∧ w003084 n f x y ((v258725 n + 2 * n ^ 2) * f.natDegree + n) e' ∧
      ∀ v ∈ T, e' = σ i a v ∨ (v258725 n : ℤ) ≤ w875373 (v (e' - σ i a v)) := by
    intro i a
    obtain ⟨e, he, w284325⟩ := hI.2.2 (σ i a) (v258725 n) (hσ1 i a)
    obtain ⟨e', w, w681963, hw, hee, hnum⟩ := hR e he (v258725 n)
    exact ⟨e', w681963, hnum, fun v w573381 =>
      w409194 (w618899 v w573381).1 (w618899 v w573381).2 (hfv v w573381) (hI.1 v w573381 w hw) hee (w284325 v w573381)⟩
  choose ε w316566 hε2 w208376 using hE
  have w810732 : w003084 n f x y (30 * n ^ 4) ϖ := w306204 hnum (w134838 w795580)
  have w127254 : ∀ i a, w003084 n f x y (1600 * n ^ 4) (ε i a) :=
    fun i a => w306204 (hε2 i a) (w323985 w795580)
  refine ⟨ϖ, ε, hϖ, w810732, hW ϖ _ hϖ w810732 (w354729 (by norm_num)),
    fun i a => ⟨w316566 i a, w127254 i a, hW _ _ (w316566 i a) (w127254 i a) (w354729 (by norm_num))⟩,
    fun v w573381 => ⟨w451938 v w573381, fun i a => ⟨fun h => ?_, fun h => ?_⟩⟩⟩
  · have := w208376 i a v w573381
    simpa only [σ, h, ↓reduceIte] using this
  · have := w208376 i a v w573381
    simpa only [σ, h, ↓reduceIte, sub_zero] using this

theorem w941119 {L : Type} [Field L] [Algebra ℂ L] {x g h : L} (hg : w098652 x g)
    (hh : w098652 x h) : w098652 x (g + h) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.add hg hh

theorem w838380 {L : Type} [Field L] [Algebra ℂ L] {x g h : L} (hg : w098652 x g)
    (hh : w098652 x h) : w098652 x (g * h) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.mul hg hh

theorem w914705 {L : Type} [Field L] [Algebra ℂ L] {x g h : L} (hg : w098652 x g)
    (hh : w098652 x h) : w098652 x (g - h) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.sub hg hh

theorem w132043 {L : Type} [Field L] [Algebra ℂ L] {x g : L} (hg : w098652 x g) (k : ℕ) :
    w098652 x (g ^ k) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.pow hg k

theorem w835257 {L : Type} [Field L] [Algebra ℂ L] (x : L) (p : Polynomial ℂ) :
    w098652 x (Polynomial.aeval x p) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact isIntegral_algebraMap (x := p)

theorem w042034 {L : Type} [Field L] [Algebra ℂ L] (x : L) (k : ℤ) : w098652 x (k : L) := by
  have := w835257 x (k : Polynomial ℂ)
  rwa [map_intCast] at this

theorem w937175 {L : Type} [Field L] [Algebra ℂ L] {x : L} {ι : Type} (s : Finset ι)
    (g : ι → L) (hg : ∀ i ∈ s, w098652 x (g i)) : w098652 x (∑ i ∈ s, g i) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.sum _ hg

theorem w135645 {L : Type} [Field L] [Algebra ℂ L] (x : L) : w098652 x 0 := by
  have := w835257 x 0
  rwa [map_zero] at this

theorem w134082 {Φ : MvPolynomial (Fin 2) ℂ} (hi : Irreducible Φ) :
    1 ≤ Φ.totalDegree := by
  by_contra h
  have h0 : Φ.totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C.1 h0] at hi
  by_cases hq : Φ.coeff 0 = 0
  · rw [hq, C_0] at hi; exact not_irreducible_zero hi
  · exact hi.not_isUnit ((Ne.isUnit hq).map C)

theorem w499623 (p : Polynomial ℂ) :
    (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) p).totalDegree ≤ p.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  refine (totalDegree_smul_le _ _).trans ?_
  rw [totalDegree_X_pow]
  exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)

theorem w024668 {L : Type} [Field L] [Algebra ℂ L] (x y : L) (f : Polynomial ℤ) (k : ℕ) :
    aeval ![x, y]
        (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (f.map (Int.castRingHom ℂ)) ^ k) =
      Polynomial.aeval x f ^ k := by
  rw [map_pow, ← Polynomial.aeval_algHom_apply, aeval_X, ← algebraMap_int_eq,
    Polynomial.aeval_map_algebraMap]
  simp

theorem w327923 {L : Type} [Field L] [Algebra ℂ L] (x : L) (f : Polynomial ℤ) (k : ℕ) :
    Polynomial.aeval x (f.map (Int.castRingHom ℂ) ^ k) = Polynomial.aeval x f ^ k := by
  rw [map_pow, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]

theorem w549299 {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L]
    {x y e : L} {B B' : ℕ} (hB : B ≤ B') (h : w003084 n f x y B e) : w003084 n f x y B' e := by
  obtain ⟨P, hP, hPe⟩ := h
  exact ⟨P, hP.trans hB, hPe⟩

theorem w439033 {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L]
    {x y g h : L} {B : ℕ} (hg : w003084 n f x y B g) (hh : w003084 n f x y B h) :
    w003084 n f x y B (g + h) := by
  obtain ⟨P, hP, hPe⟩ := hg
  obtain ⟨Q, hQ, hQe⟩ := hh
  exact ⟨P + Q, (totalDegree_add _ _).trans (max_le hP hQ), by rw [map_add, hPe, hQe]; ring⟩

theorem w149312 {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L]
    {x y g h : L} {B : ℕ} (hg : w003084 n f x y B g) (hh : w003084 n f x y B h) :
    w003084 n f x y B (g - h) := by
  obtain ⟨P, hP, hPe⟩ := hg
  obtain ⟨Q, hQ, hQe⟩ := hh
  exact ⟨P - Q, (totalDegree_sub _ _).trans (max_le hP hQ), by rw [map_sub, hPe, hQe]; ring⟩

theorem w156323 {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (B : ℕ) : w003084 n f x y B 0 :=
  ⟨0, by rw [totalDegree_zero]; exact Nat.zero_le _, by rw [map_zero, mul_zero]⟩

theorem w060126 {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x y : L}
    {B : ℕ} {ι : Type} (s : Finset ι) (g : ι → L) (hg : ∀ i ∈ s, w003084 n f x y B (g i)) :
    w003084 n f x y B (∑ i ∈ s, g i) :=
  Finset.sum_induction g (w003084 n f x y B) (fun _ _ => w439033)
    (w156323 x y B) hg

theorem w380132 {n : ℕ} (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (Q : MvPolynomial (Fin 2) ℂ) :
    w003084 n f x y (Q.totalDegree + 2 * n ^ 2 * f.natDegree) (aeval ![x, y] Q) := by
  refine ⟨Q * Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (f.map (Int.castRingHom ℂ)) ^
      (2 * n ^ 2),
    (totalDegree_mul _ _).trans (Nat.add_le_add_left ?_ _), ?_⟩
  · refine (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ ?_)
    exact (w499623 _).trans (Polynomial.natDegree_map_le)
  · rw [map_mul, w024668, mul_comm]

theorem w434766 {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L]
    {x y g h : L} {B B' : ℕ} (hf : f.map (Int.castRingHom ℂ) ≠ 0) (hN : w865072 n f x y)
    (hgh : w098652 x (g * h)) (hg : w003084 n f x y B g) (hh : w003084 n f x y B' h) :
    w003084 n f x y (B + B') (g * h) := by
  obtain ⟨P, hP, hPe⟩ := hg
  obtain ⟨Q, hQ, hQe⟩ := hh
  refine hN _ hgh (f.map (Int.castRingHom ℂ) ^ (2 * n ^ 2)) (P * Q) _
    (pow_ne_zero _ hf) ((totalDegree_mul _ _).trans (Nat.add_le_add hP hQ)) ?_
  rw [map_mul, hPe, hQe, w327923]
  ring

theorem w865723 {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L]
    {x y g : L} {B : ℕ} (hf : f.map (Int.castRingHom ℂ) ≠ 0) (hN : w865072 n f x y) (w249795 : w098652 x g)
    (hg : w003084 n f x y B g) (k : ℕ) : w003084 n f x y ((k + 1) * B) (g ^ (k + 1)) := by
  induction k with
  | zero => simpa using hg
  | succ k ih =>
    have := w434766 hf hN
      (by rw [← pow_succ]; exact w132043 w249795 _) ih hg
    rw [← pow_succ] at this
    convert this using 2
    ring

theorem w404493 {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (hn : 1 ≤ n) : w026548 n f x y 0 := by
  refine ⟨w156323 x y _, fun _ => 0, fun _ => by simp, ?_⟩
  simp [zero_pow (by omega : n ≠ 0)]

theorem w479216 {Φ : MvPolynomial (Fin 2) ℂ} {m : Fin 2 →₀ ℕ} (hm : m ∈ Φ.support) :
    m 0 + m 1 ≤ Φ.totalDegree := by
  have := le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at this

theorem w511697 {Φ : MvPolynomial (Fin 2) ℂ} (hi : Irreducible Φ)
    (ht : (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
      Polynomial ℂ).natDegree = Φ.totalDegree) :
    Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := by
  intro h0
  have hde := w134082 hi
  have w639332 : (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
      Polynomial ℂ).coeff Φ.totalDegree = 0 := by
    simp only [homogeneousComponent_apply, map_sum, aeval_monomial, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hm' := w479216 (Finset.mem_filter.1 hm).1
    by_cases h1 : m 1 = Φ.totalDegree
    · have : m = Finsupp.single 1 Φ.totalDegree := by
        ext i; fin_cases i <;> simp <;> omega
      rw [this, h0]
      simp
    · simp [Polynomial.coeff_X_pow, Ne.symm h1]
  have : (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) : Polynomial ℂ) = 0 := by
    rw [← Polynomial.leadingCoeff_eq_zero, Polynomial.leadingCoeff, ht, w639332]
  rw [this, Polynomial.natDegree_zero] at ht
  omega

theorem w949283 {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L] [Algebra ℂ L] {x y : L}
    (hc : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0) (h0 : aeval ![x, y] Φ = 0) : w098652 x y := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  refine ⟨∑ m ∈ Φ.support, Polynomial.C (Polynomial.C
    ((Φ.coeff (Finsupp.single 1 Φ.totalDegree))⁻¹ * Φ.coeff m) * Polynomial.X ^ (m 0)) *
    Polynomial.X ^ (m 1), ?_, ?_⟩
  · apply Polynomial.monic_of_natDegree_le_of_coeff_eq_one Φ.totalDegree
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := w479216 hm; omega)
    · rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (Finsupp.single 1 Φ.totalDegree)]
      · have e1 : (Finsupp.single 1 Φ.totalDegree : Fin 2 →₀ ℕ) 1 = Φ.totalDegree := by simp
        have e0 : (Finsupp.single 1 Φ.totalDegree : Fin 2 →₀ ℕ) 0 = 0 := by simp
        rw [e1, e0, Polynomial.coeff_C_mul_X_pow]
        simp only [↓reduceIte, pow_zero, mul_one]
        rw [inv_mul_cancel₀ hc, map_one]
      · intro m hm w713276
        rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.2 (fun h => ?_)]
        exfalso
        have := w479216 hm
        exact w713276 (by ext i; fin_cases i <;> simp <;> omega)
      · intro hn
        exact absurd (MvPolynomial.mem_support_iff.2 hc) hn
  · have hs : aeval ![x, y] Φ =
        ∑ m ∈ Φ.support, algebraMap ℂ L (Φ.coeff m) * (x ^ (m 0) * y ^ (m 1)) := by
      rw [aeval_def, eval₂_eq']
      simp [Fin.prod_univ_two]
    rw [hs] at h0
    rw [Polynomial.eval₂_finsetSum]
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
      RingHom.algebraMap_toAlgebra]
    calc _ = algebraMap ℂ L (Φ.coeff (Finsupp.single 1 Φ.totalDegree))⁻¹ *
          ∑ m ∈ Φ.support, algebraMap ℂ L (Φ.coeff m) * (x ^ (m 0) * y ^ (m 1)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, Polynomial.aeval_C,
            map_pow, Polynomial.aeval_X]
          ring
      _ = 0 := by rw [h0, mul_zero]

theorem w472686 {L : Type} [Field L] [Algebra ℂ L] (c : Fin 4 → Fin 3 → ℤ) (x y : L)
    (i : Fin 4) :
    v957874 c 1 x y i = aeval ![x, y] (C (c i 0 : ℂ) + C (c i 1 : ℂ) * X 0 + C (c i 2 : ℂ) * X 1 :
      MvPolynomial (Fin 2) ℂ) := by
  simp [v957874]

theorem w020831 (c : Fin 4 → Fin 3 → ℤ) (i : Fin 4) :
    (C (c i 0 : ℂ) + C (c i 1 : ℂ) * X 0 + C (c i 2 : ℂ) * X 1 :
      MvPolynomial (Fin 2) ℂ).totalDegree ≤ 1 := by
  have h1 : ∀ (q : ℂ) (j : Fin 2), (C q * X j : MvPolynomial (Fin 2) ℂ).totalDegree ≤ 1 :=
    fun q j =>
    (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
  refine (totalDegree_add _ _).trans
    (max_le ((totalDegree_add _ _).trans (max_le ?_ (h1 _ _))) (h1 _ _))
  rw [totalDegree_C]; exact Nat.zero_le _

theorem w201445 {L : Type} [Field L] [Algebra ℂ L] (c : Fin 4 → Fin 3 → ℤ) {x y : L}
    (hy : w098652 x y) (i : Fin 4) : w098652 x (v957874 c 1 x y i) := by
  have hx : w098652 x x := by
    have := w835257 x Polynomial.X
    rwa [Polynomial.aeval_X] at this
  have h1 : w098652 x 1 := by
    have := w835257 x 1
    rwa [map_one] at this
  unfold v957874
  exact w941119 (w941119 (w838380 (w042034 x _) h1)
    (w838380 (w042034 x _) hx))
    (w838380 (w042034 x _) hy)

theorem w029388 {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} {T : Finset (Valuation L Γ)} {cl : Valuation L Γ → Fin 4 × Fin 7} {ϖ : L}
    {ε : Fin 4 → Fin 7 → L} (hP : v932501 n c f Φ L x y) (hT : w591434 f x T) (hm : w539031 c x y T cl)
    (hI : w469005 Φ f x T) (w316529 : w448097 n f x y T) (hN : w865072 n f x y) (hp : w644963 n f x y T cl ϖ ε) :
    w365865 n c f x y ϖ ε := by
  have hn : 1 ≤ n := (w134082 hP.w403806.1).trans hP.w403806.2
  have hφ : 2 * n ^ 2 * f.natDegree ≤ 12 * n ^ 4 := by
    have := Nat.mul_le_mul_left (2 * n ^ 2) hP.cover.1.2.1
    nlinarith
  have hf : f.map (Int.castRingHom ℂ) ≠ 0 := by
    have w029106 : f ≠ 0 := fun h => hP.cover.1.1.ne_zero (by rw [h, Polynomial.map_zero])
    exact (Polynomial.map_ne_zero_iff (Int.castRingHom ℂ).injective_int).2 w029106
  have w520164 : 1 ≤ n ^ 4 := Nat.one_le_pow _ _ hn
  have w987790 : n ^ 4 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by norm_num)
  have w830804 : n ^ 5 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by norm_num)
  have hnN : 7 * n ≤ v258725 n := by unfold v258725; nlinarith
  obtain ⟨w983672, w810732, -, w366117, w933533⟩ := hp
  have hy : w098652 x y := w949283 (w511697 hP.w403806.1 (hP.inf _ rfl).1) hP.field.2.2.2.1
  have w487548 : ∀ i, w098652 x (v957874 c 1 x y i) := w201445 c hy
  have w498611 : ∀ i, w003084 n f x y (1 + 12 * n ^ 4) (v957874 c 1 x y i) := fun i => by
    rw [w472686]
    exact w549299 (Nat.add_le_add (w020831 c i) hφ)
      (w380132 f x y _)
  have w529539 : w098652 x 1 := by
    have := w835257 x 1
    rwa [map_one] at this
  have w425033 : w003084 n f x y (1600 * n ^ 4) 1 := by
    have := w380132 (n := n) f x y 1
    rw [map_one, totalDegree_one, zero_add] at this
    exact w549299 (by omega) this
  have w618899 : ∀ v ∈ T, ∀ g, w553964 (v g) = 0 := fun v w573381 => ((hT v).1 w573381).1.1
  have hfo : ∀ v ∈ T, w875373 (v (Polynomial.aeval x f)) ≤ n := fun v w573381 =>
    (hI.2.1 v w573381).trans (by exact_mod_cast hP.w403806.2)
  have w783453 : ∀ v ∈ T, w252062 v 1 ϖ := fun v w573381 => Or.inr (w933533 v w573381).1.ge
  have hz : ∀ v ∈ T, ∀ e, w098652 x e → w252062 v 0 e := fun v w573381 e he =>
    w508569 (w618899 v w573381) (hI.1 v w573381 e he)
  obtain ⟨_b, γ, _hb, hγ, w609581⟩ := w316529 (ϖ ^ n) 0 (w132043 w983672 n)
    (w135645 x) 1 (n * (30 * n ^ 4)) 0
    (by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      exact w865723 hf hN w983672 w810732 k)
    (w156323 x y 0) (by unfold v258725; nlinarith) (by nlinarith)
    (fun v w573381 => w056846 (w325198 (w783453 v w573381) n)
      (by have := hfo v w573381; push_cast; linarith))
  have hsum : ∀ v ∈ T, w252062 v (v258725 n) ((∑ i, ∑ a, ε i a) - 1) := by
    intro v w573381
    have h1 : ∑ i : Fin 4, ∑ a : Fin 7, (if (i, a) = cl v then (1 : L) else 0) = 1 := by
      rw [← Fintype.sum_prod_type' (fun i a => if (i, a) = cl v then (1 : L) else 0)]
      simp
    have h2 : (∑ i, ∑ a, ε i a) - 1 =
        ∑ i, ∑ a, (ε i a - if (i, a) = cl v then (1 : L) else 0) := by
      simp only [Finset.sum_sub_distrib, h1]
    rw [h2]
    refine w268030 (w618899 v w573381) _ _ fun i _ => w268030 (w618899 v w573381) _ _ fun a _ => ?_
    by_cases h : (i, a) = cl v
    · simp only [h, ↓reduceIte]
      rcases ((w933533 v w573381).2 i a).1 h.symm with h1 | h1
      · exact Or.inl (by rw [h1, sub_self])
      · exact Or.inr h1
    · simp only [h, ↓reduceIte, sub_zero]
      exact ((w933533 v w573381).2 i a).2 (Ne.symm h)
  obtain ⟨_b', η, w212117, hη, w341945⟩ := w316529 ((∑ i, ∑ a, ε i a) - 1) 0
    (w914705
      (w937175 _ _ fun i _ => w937175 _ _ fun a _ => (w366117 i a).1) w529539)
    (w135645 x) 1 (1600 * n ^ 4) 0
    (w149312 (w060126 _ _ fun i _ => w060126 _ _ fun a _ =>
      (w366117 i a).2.1) w425033)
    (w156323 x y 0) (by unfold v258725; nlinarith) (by nlinarith)
    (fun v w573381 => w056846 (hsum v w573381) (by have := hfo v w573381; push_cast; linarith))
  have hE : ∀ i a, ∃ e : Fin 4 → L, (∀ j, w026548 n f x y (e j)) ∧ (a ≠ 0 →
      ε i a * v957874 c 1 x y i = ϖ * e 0 + Polynomial.aeval x f * e 1 ∧
      ε i a * ϖ ^ (a : ℕ) = v957874 c 1 x y i * e 2 + Polynomial.aeval x f ^ 7 * e 3) := by
    intro i a
    by_cases ha : a = 0
    · exact ⟨0, fun _ => w404493 x y hn, fun h => absurd ha h⟩
    have w350689 : (1 : ℤ) ≤ ((a : ℕ) : ℤ) := by
      have : (a : ℕ) ≠ 0 := fun h => ha (Fin.ext h)
      omega
    have w601993 : (a : ℕ) ≤ 6 := Nat.lt_succ_iff.1 a.isLt
    obtain ⟨k, hk⟩ : ∃ k, (a : ℕ) = k + 1 := ⟨(a : ℕ) - 1, by omega⟩
    have w761054 : w003084 n f x y (180 * n ^ 4) (ϖ ^ (a : ℕ)) := by
      rw [hk]
      exact w549299 (by nlinarith) (w865723 hf hN w983672 w810732 k)
    have w005232 : ∀ v ∈ T, cl v = (i, a) → w875373 (v (v957874 c 1 x y i)) = ((a : ℕ) : ℤ) := by
      intro v w573381 h
      have hl := (hm v w573381).1
      rw [h] at hl
      exact hl.resolve_left ha
    obtain ⟨w747348, c1, hb1, hc1, h1⟩ := w316529 (ε i a * v957874 c 1 x y i) ϖ
      (w838380 (w366117 i a).1 (w487548 i)) w983672 1 (1600 * n ^ 4 + (1 + 12 * n ^ 4)) (30 * n ^ 4)
      (w434766 hf hN (w838380 (w366117 i a).1 (w487548 i)) (w366117 i a).2.1 (w498611 i))
      w810732 (by unfold v258725; nlinarith) (by nlinarith) (fun v w573381 => by
        refine w967533 ?_ (w709935 (v := v) (by rw [(w933533 v w573381).1]; norm_num))
        rw [(w933533 v w573381).1]
        by_cases h : cl v = (i, a)
        · refine w895586 (by linarith) (w496379 (hz v w573381 _ (w366117 i a).1)
            (Or.inr (w005232 v w573381 h).ge : w252062 v ((a : ℕ) : ℤ) (v957874 c 1 x y i)))
        · refine w895586 ?_
            (w496379 (((w933533 v w573381).2 i a).2 h) (hz v w573381 _ (w487548 i)))
          have : 7 * (n : ℤ) ≤ v258725 n := by exact_mod_cast hnN
          linarith)
    obtain ⟨w583709, c2, hb2, w009678, h2⟩ := w316529 (ε i a * ϖ ^ (a : ℕ)) (v957874 c 1 x y i)
      (w838380 (w366117 i a).1 (w132043 w983672 _)) (w487548 i) 7
      (1600 * n ^ 4 + 180 * n ^ 4) (1 + 12 * n ^ 4)
      (w434766 hf hN (w838380 (w366117 i a).1 (w132043 w983672 _))
        (w366117 i a).2.1 w761054) (w498611 i)
      (by unfold v258725; nlinarith) (by nlinarith) (fun v w573381 => by
        by_cases h : cl v = (i, a)
        · refine w967533 ?_ (w709935 (v := v) (by rw [w005232 v w573381 h]; omega))
          rw [w005232 v w573381 h]
          refine w895586 (by linarith) (w496379 (hz v w573381 _ (w366117 i a).1)
            (w325198 (w783453 v w573381) (a : ℕ)))
        · refine w056846 (w895586 ?_ (w496379 (((w933533 v w573381).2 i a).2 h)
            (w325198 (w783453 v w573381) (a : ℕ)))) (le_refl _)
          have := hfo v w573381
          have : 7 * (n : ℤ) ≤ v258725 n := by exact_mod_cast hnN
          push_cast
          linarith)
    refine ⟨![w747348, c1, w583709, c2], fun j => ?_, fun _ => ⟨?_, ?_⟩⟩
    · fin_cases j
      · exact hb1
      · exact hc1
      · exact hb2
      · exact w009678
    · rw [h1, pow_one]; rfl
    · rw [h2]; rfl
  choose E hE using hE
  refine ⟨γ, η, E, hγ, hη, fun i a j => (hE i a).1 j, ?_, ?_, fun i a ha => (hE i a).2 ha⟩
  · linear_combination w609581
  · linear_combination w341945

theorem w688225 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (w573381 : w877358 ℂ v) {g : L} (hg : v g ≤ 1) : 0 ≤ w875373 (v g) := by
  by_cases h0 : v g = 0
  · simp [w875373, h0]
  obtain ⟨t, ht⟩ := WithZero.ne_zero_iff_exists.1 h0
  have hl := w573381.1 g
  rw [← ht] at hg hl ⊢
  have h1 : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [h1, WithZero.coe_le_coe, ← Multiplicative.toAdd_le, toAdd_one, Prod.Lex.le_iff,
    ofLex_zero] at hg
  simp only [w553964, w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rcases hg with hg | ⟨-, hg⟩
  · rw [hl] at hg
    exact absurd hg (lt_irrefl _)
  · simp only [Prod.snd_zero] at hg
    omega

theorem w589604 {R : Type} [CommRing R] [Algebra ℂ R] (P : MvPolynomial (Fin 2) ℂ)
    (u : R) (D : ℕ) (hP : ∀ m ∈ P.support, m 0 + m 1 ≤ D) :
    (aeval ![Polynomial.C u, Polynomial.X] P).natDegree ≤ D ∧
    (aeval ![Polynomial.C u, Polynomial.X] P).coeff D =
      algebraMap ℂ R (P.coeff (Finsupp.single 1 D)) := by
  have hsum : aeval ![Polynomial.C u, Polynomial.X] P =
      ∑ m ∈ P.support,
        Polynomial.C (algebraMap ℂ R (P.coeff m) * u ^ m 0) * Polynomial.X ^ m 1 := by
    rw [aeval_def, eval₂_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Polynomial.algebraMap_apply, Polynomial.C_mul, Polynomial.C_pow]
    simp
    ring
  rw [hsum]
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := hP m hm; omega), ?_⟩
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hm : Finsupp.single 1 D ∈ P.support
  · rw [Finset.sum_eq_single (Finsupp.single 1 D)]
    · simp
    · intro m hm' w713276
      split_ifs with hD
      · exfalso
        apply w713276
        have h0 : m 0 = 0 := by have := hP m hm'; omega
        ext i
        fin_cases i <;> simp [h0, hD]
      · rfl
    · intro h; exact absurd hm h
  · rw [MvPolynomial.notMem_support_iff.1 hm, map_zero]
    apply Finset.sum_eq_zero
    intro m hm'
    split_ifs with hD
    · exfalso
      apply hm
      have h0 : m 0 = 0 := by have := hP m hm'; omega
      have : m = Finsupp.single 1 D := by
        ext i
        fin_cases i <;> simp [h0, hD]
      rwa [← this]
    · rfl

theorem w324716 {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ}
    {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L] [Algebra ℂ L] {x y : L}
    (hP : v932501 n c f Φ L x y) : w098652 x y := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  unfold w098652
  set D := Φ.totalDegree with hD
  have hc0 : Φ.coeff (Finsupp.single 1 D) ≠ 0 := by
    intro h0
    have w795580 : Finsupp.degree (Finsupp.single (1 : Fin 2) D) = D := by simp
    have htop := w589604 (R := ℂ) (homogeneousComponent D Φ) 1 D (fun m hm => by
      rw [MvPolynomial.mem_support_iff, coeff_homogeneousComponent] at hm
      split_ifs at hm with h
      · rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at h
        omega
      · exact absurd rfl hm)
    rw [Polynomial.C_1] at htop
    obtain ⟨hnd, hsep, -⟩ := hP.inf _ rfl
    rw [coeff_homogeneousComponent, ite_eq_left_iff.2 (fun h => absurd w795580 h),
      Algebra.algebraMap_self_apply, h0] at htop
    rw [← hD] at hnd hsep
    have h2 : (aeval ![1, Polynomial.X] (homogeneousComponent D Φ) :
        Polynomial ℂ).leadingCoeff = 0 := by
      rw [Polynomial.leadingCoeff, hnd]
      exact htop.2
    rw [Polynomial.leadingCoeff_eq_zero] at h2
    exact Polynomial.not_separable_zero (h2 ▸ hsep)
  let ι : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] Polynomial (Polynomial ℂ) :=
    aeval ![Polynomial.C Polynomial.X, Polynomial.X]
  have hι : Polynomial.aeval y (ι Φ) = aeval ![x, y] Φ := by
    have hh : (Polynomial.aeval y : Polynomial (Polynomial ℂ) →ₐ[Polynomial ℂ] L).toRingHom.comp
        ι.toRingHom = (aeval ![x, y] : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] L).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp [ι, RingHom.algebraMap_toAlgebra]
      · intro i
        fin_cases i <;> simp [ι, RingHom.algebraMap_toAlgebra]
    exact congrArg (fun φ => φ Φ) hh
  obtain ⟨hle, w734129⟩ := w589604 (R := Polynomial ℂ) Φ Polynomial.X D
    (fun m hm => w757514 hm)
  have w713276 : (ι Φ).coeff D ≠ 0 := by
    simp only [ι]
    rw [w734129, Polynomial.algebraMap_apply, Algebra.algebraMap_self_apply]
    simpa using hc0
  have w083233 : (ι Φ).natDegree = D := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle w713276
  have hlc : (ι Φ).leadingCoeff = Polynomial.C (Φ.coeff (Finsupp.single 1 D)) := by
    rw [Polynomial.leadingCoeff, w083233]
    simp only [ι]
    rw [w734129, Polynomial.algebraMap_apply, Algebra.algebraMap_self_apply]
  have hint := isIntegral_leadingCoeff_smul (ι Φ) y (by rw [hι]; exact hP.field.2.2.2.1)
  rw [hlc] at hint
  have := hint.smul (Polynomial.C (Φ.coeff (Finsupp.single 1 D))⁻¹)
  rwa [smul_smul, ← Polynomial.C_mul, inv_mul_cancel₀ hc0, Polynomial.C_1, one_smul] at this

theorem w069430 {L : Type} [Field L] [Algebra ℂ L] {x y : L} (hy : w098652 x y)
    (A : MvPolynomial (Fin 2) ℂ) : w098652 x (aeval ![x, y] A) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  unfold w098652 at hy ⊢
  have hx : IsIntegral (Polynomial ℂ) x := by
    have : algebraMap (Polynomial ℂ) L Polynomial.X = x := by simp [RingHom.algebraMap_toAlgebra]
    rw [← this]
    exact isIntegral_algebraMap
  induction A using MvPolynomial.induction_on with
  | C q =>
    have : algebraMap (Polynomial ℂ) L (Polynomial.C q) =
        aeval ![x, y] (C q : MvPolynomial (Fin 2) ℂ) := by
      simp [RingHom.algebraMap_toAlgebra]
    rw [← this]
    exact isIntegral_algebraMap
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    rw [map_mul]
    refine hp.mul ?_
    fin_cases i <;> simpa

theorem w464715 {L : Type} [Field L] [Algebra ℂ L] {x e e' : L} (h : w098652 x e)
    (h' : w098652 x e') : w098652 x (e * e') := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  unfold w098652 at h h' ⊢
  exact h.mul h'

theorem w270286 {L : Type} [Field L] [Algebra ℂ L] {x e : L} (h : w098652 x e) (k : ℕ) :
    w098652 x (e ^ k) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  unfold w098652 at h ⊢
  exact h.pow k

theorem w240806 {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} {T : Finset (Valuation L Γ)} {cl : Valuation L Γ → Fin 4 × Fin 7} {ϖ : L}
    {ε : Fin 4 → Fin 7 → L} (hP : v932501 n c f Φ L x y) (hT : w591434 f x T) (hI : w469005 Φ f x T)
    (w316529 : w448097 n f x y T) (hN : w865072 n f x y) (hA : w026782 n f x y T cl) (w194282 : w360380 n x y)
    (hp : w644963 n f x y T cl ϖ ε) : w361960 n f x y ϖ ε := by
  obtain ⟨A, w526915, w671926, hAv⟩ := hA
  obtain ⟨U, r, hr, w767853, w365926, w547085⟩ := w194282 A w671926
  obtain ⟨w983672, ⟨w760733, w174494, w114221⟩, -, hε, w573381⟩ := hp
  obtain ⟨hn, hDA, w170015, w801617, w198179, w815254⟩ := w354635 w526915 hP.cover.1.2.1
  have hAI : w098652 x (aeval ![x, y] A) := w069430 (w324716 hP) A
  have w029106 : f ≠ 0 := by
    rintro rfl
    simp at w526915
  have hfm : f.map (Int.castRingHom ℂ) ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).2 w029106
  have w194937 : Polynomial.aeval x (f.map (Int.castRingHom ℂ)) = Polynomial.aeval x f := by
    rw [← algebraMap_int_eq]
    exact Polynomial.aeval_map_algebraMap ℂ x f
  have key : ∀ i a, ∃ e0 e1 : L, w026548 n f x y e0 ∧ w026548 n f x y e1 ∧
      ε i a * aeval ![x, y] A = ϖ ^ (v258725 n / v490912 a) * e0 + Polynomial.aeval x f ^ v258725 n * e1 := by
    intro i a
    obtain ⟨w360091, ⟨w834049, hPε, w115246⟩, -⟩ := hε i a
    have hm1 : 1 ≤ v490912 a := by fin_cases a <;> simp [v490912]
    have w321957 : v490912 a ≤ 7 := by fin_cases a <;> simp [v490912]
    have w859804 : 84 ≤ v258725 n := by unfold v258725; omega
    generalize hk : v258725 n / v490912 a = k
    have w578897 : 1 ≤ k := by
      rw [← hk]
      exact (Nat.le_div_iff_mul_le hm1).2 (by omega)
    have w844260 : k ≤ v258725 n := hk ▸ Nat.div_le_self _ _
    have w627839 : w003084 n f x y (k * (30 * n ^ 4)) (ϖ ^ k) := by
      refine hN (ϖ ^ k) (w270286 w983672 k)
        ((f.map (Int.castRingHom ℂ)) ^ (2 * n ^ 2 * (k - 1))) (w760733 ^ k) _
        (pow_ne_zero _ hfm) ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ w174494)) ?_
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [map_pow, w114221, map_pow, w194937, Nat.add_sub_cancel]
      ring
    have w506213 : w003084 n f x y (1600 * n ^ 4 + A.totalDegree) (ε i a * aeval ![x, y] A) :=
      ⟨w834049 * A, (totalDegree_mul _ _).trans (Nat.add_le_add_right hPε _),
        by rw [map_mul, w115246]; ring⟩
    have hsum : 1600 * n ^ 4 + A.totalDegree + k * (30 * n ^ 4) ≤ 10 ^ 5 * n ^ 6 := by
      have w006114 : n ^ 4 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by norm_num)
      have w533919 : k * (30 * n ^ 4) ≤ 7560 * n ^ 6 := by
        calc k * (30 * n ^ 4) ≤ (252 * n ^ 2) * (30 * n ^ 4) :=
              Nat.mul_le_mul_right _ (w844260.trans w815254)
          _ = 7560 * n ^ 6 := by ring
      omega
    have w107972 : ∀ v ∈ T, ε i a * aeval ![x, y] A = 0 ∨
        (ϖ ^ k ≠ 0 ∧ w875373 (v (ϖ ^ k)) ≤ w875373 (v (ε i a * aeval ![x, y] A))) ∨
        ((v258725 n : ℕ) : ℤ) * w875373 (v (Polynomial.aeval x f)) ≤ w875373 (v (ε i a * aeval ![x, y] A)) := by
      intro v w674706
      by_cases hu : ε i a * aeval ![x, y] A = 0
      · exact Or.inl hu
      right; left
      have w713382 : ε i a ≠ 0 := left_ne_zero_of_mul hu
      obtain ⟨w783453, w005232⟩ := w573381 v w674706
      have w512497 : v ϖ ≠ 0 := by
        intro h
        rw [h] at w783453
        simp [w875373] at w783453
      have w201285 : ϖ ≠ 0 := (Valuation.ne_zero_iff v).1 w512497
      refine ⟨pow_ne_zero _ w201285, ?_⟩
      have w225198 : w877358 ℂ v := ((hT v).1 w674706).1
      rw [map_pow, w332082 w512497, w783453, map_mul,
        w415840 ((Valuation.ne_zero_iff v).2 w713382) ((Valuation.ne_zero_iff v).2 w671926)]
      have hε0 : 0 ≤ w875373 (v (ε i a)) := w688225 w225198 (hI.1 v w674706 _ w360091)
      have w093010 := hAv v w674706
      by_cases hc : cl v = (i, a)
      · rw [hc] at w093010
        simp only at w093010
        rw [hk] at w093010
        push_cast
        linarith
      · rcases (w005232 i a).2 hc with h | h
        · exact absurd h w713382
        · have hk' : (k : ℤ) ≤ v258725 n := by exact_mod_cast w844260
          have : (0 : ℤ) ≤ ((v258725 n / v490912 (cl v).2 : ℕ) : ℤ) := by positivity
          push_cast
          linarith
    obtain ⟨e0, e1, he0, he1, he⟩ := w316529 _ _ (w464715 w360091 hAI)
      (w270286 w983672 k) (v258725 n) _ _ w506213 w627839 le_rfl hsum w107972
    exact ⟨e0, e1, he0, he1, he⟩
  choose w465394 w926895 w076856 w400209 hE using key
  refine ⟨A, U, r, fun i a j => ![w465394 i a, w926895 i a] j, ?_, w170015, w365926.trans w801617, w526915, hr,
    w547085.trans w198179, w767853, ?_⟩
  · intro i a j
    fin_cases j
    · exact w076856 i a
    · exact w400209 i a
  · intro i a
    simpa using hE i a

end w123870

theorem w107560 : w806347 := by
  intro n c f Φ L _ _ x y hP w614938
  obtain ⟨T, cl, hT, w005232, hs⟩ := w614938
  have hA := w123870.w006472 hP
  have hD := w123870.w984913 hP
  obtain ⟨hR, hN⟩ := w123870.w819336 hP hA.1 hD
  obtain ⟨hW, w194282⟩ := w123870.w833426 hP
  have hM := w123870.w684399 hP hT
  obtain ⟨hfx, hI0, w221876, w762077⟩ := w123870.w554845 hP hT
  have hI : w123870.w469005 Φ f x T := ⟨hI0, w221876, w123870.w439356 hT hfx hM hI0 w221876 w762077⟩
  have hres := w123870.w339445 hP hT hI
  have hm : w123870.w539031 c x y T cl := fun v w573381 => ⟨w005232 v w573381, hres v w573381⟩
  have hC := w123870.w545839 hP hT hm hs
  obtain ⟨w316529, ϖ, ε, hp⟩ := w123870.w814637 hP hT hM hI hR hN hW cl
  exact hA.2 ⟨ϖ, ε, hp.2.2.1, fun i a => (hp.2.2.2.1 i a).2.2,
    w123870.w029388 hP hT hm hI w316529 hN hp, w123870.w240806 hP hT hI w316529 hN hC w194282 hp⟩

end w439130.w559789.Field
