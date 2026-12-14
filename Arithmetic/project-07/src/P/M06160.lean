module
public import P.M38282
public import P.M79550

@[expose] public section

noncomputable section
namespace w387988.w897473
open Polynomial KaehlerDifferential IntermediateField

namespace w865507

section Valuation
variable {E M : Type} [Field E] [Field M] [Algebra E M]

theorem w829990 {τ : M} (hτ : Transcendental E τ) (p : E[X]) : aeval τ⁻¹ p ≠ τ := by
  intro h
  have h0 : τ ≠ 0 := fun h0 => hτ (h0 ▸ isAlgebraic_zero)
  let _ : Invertible τ⁻¹ := invertibleOfNonzero (inv_ne_zero h0)
  have hq : eval₂ (algebraMap E M) τ⁻¹ (X * p - 1) = 0 := by
    rw [← aeval_def, map_sub, map_mul, aeval_X, h, map_one, inv_mul_cancel₀ h0, sub_self]
  have w713276 : X * p - 1 ≠ (0 : E[X]) := fun h1 => by
    simpa using congrArg (coeff · 0) h1
  rw [← eval₂_reverse_eq_zero_iff, invOf_eq_inv, inv_inv, ← aeval_def] at hq
  exact hτ ⟨_, mt reverse_eq_zero.mp w713276, hq⟩

theorem w529597 {τ : M} (hτ : Transcendental E τ) :
    ∃ O : ValuationSubring M, (∀ a : E, algebraMap E M a ∈ O) ∧ O.valuation τ⁻¹ < 1 := by
  let A : Subring M := (aeval τ⁻¹ : E[X] →ₐ[E] M).range.toSubring
  let s : A := ⟨τ⁻¹, ⟨X, aeval_X _⟩⟩
  have hs : Ideal.span {s} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    rintro ⟨⟨u, w, hu, -⟩, rfl⟩
    obtain ⟨p, hp⟩ := w.2
    have h0 : τ ≠ 0 := fun h0 => hτ (h0 ▸ isAlgebraic_zero)
    have : (w : M) = τ := by
      have := congrArg Subtype.val hu
      simp only [Subring.coe_mul, Subring.coe_one] at this
      rw [← mul_left_cancel₀ (inv_ne_zero h0) (this.trans (inv_mul_cancel₀ h0).symm)]
    exact w829990 hτ p (hp.trans this)
  obtain ⟨P, hP, hsP⟩ := Ideal.exists_le_maximal _ hs
  obtain ⟨B, hB⟩ := LocalSubring.exists_le_valuationSubring (LocalSubring.ofPrime A P)
  obtain ⟨hle, hloc⟩ := LocalSubring.le_def.mp hB
  refine ⟨B, fun a => hle (LocalSubring.le_ofPrime A P ⟨C a, aeval_C _ _⟩), ?_⟩
  have hm : algebraMap A (LocalSubring.ofPrime A P).toSubring s ∈
      IsLocalRing.maximalIdeal (LocalSubring.ofPrime A P).toSubring :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff _ P _).mpr (hsP (Ideal.mem_span_singleton_self s))
  have hu : ¬ IsUnit (Subring.inclusion hle (algebraMap A _ s)) := fun h => hm (isUnit_of_map_unit _ _ h)
  have := (B.valuation_lt_one_iff ⟨τ⁻¹, hle (LocalSubring.le_ofPrime A P s.2)⟩).mp hu
  exact this


variable {O : ValuationSubring M} {τ : M}

theorem w418721 (hE : ∀ a : E, algebraMap E M a ∈ O) {a : E} (ha : a ≠ 0) :
    O.valuation (algebraMap E M a) = 1 := by
  have h1 := (O.valuation_le_one_iff _).2 (hE a)
  have h2 := (O.valuation_le_one_iff _).2 (hE a⁻¹)
  rw [map_inv₀, map_inv₀] at h2
  have h0 : O.valuation (algebraMap E M a) ≠ 0 := by simpa using ha
  exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 h0)).1 h2)

theorem w291566 (hE : ∀ a : E, algebraMap E M a ∈ O) (hσ : O.valuation τ⁻¹ < 1) (hτ : τ ≠ 0)
    {q : E[X]} {N : ℕ} (hq : q.natDegree ≤ N) : τ⁻¹ ^ N * aeval τ q ∈ O := by
  have w201214 : τ⁻¹ ∈ O := (O.valuation_le_one_iff _).1 hσ.le
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hq), Finset.mul_sum]
  refine O.sum_mem fun i hi => ?_
  have hi : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have : τ⁻¹ ^ N * (q.coeff i • τ ^ i) = algebraMap E M (q.coeff i) * τ⁻¹ ^ (N - i) := by
    rw [Algebra.smul_def, ← Nat.sub_add_cancel hi, pow_add, Nat.add_sub_cancel, inv_pow τ i]
    field_simp
  rw [this]
  exact mul_mem (hE _) (pow_mem w201214 _)

def w446292 [CharZero M] (D : Derivation ℚ M M) (hD : ∀ a : E, D (algebraMap E M a) = 0) : Derivation E M M where
  toFun := D
  map_add' := D.map_add
  map_smul' a m := by simp [Algebra.smul_def, D.leibniz, hD]
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' := D.leibniz

theorem w399306 [CharZero M] (hE : ∀ a : E, algebraMap E M a ∈ O) (hσ : O.valuation τ⁻¹ < 1) (hτ : τ ≠ 0)
    (D : Derivation ℚ M M) (hD : ∀ a : E, D (algebraMap E M a) = 0) (w512329 : D τ = τ)
    {p : E[X]} (hp : p ≠ 0) : D (aeval τ p) / aeval τ p ∈ O := by
  have w238492 : D (aeval τ p) = aeval τ (X * derivative p) := by
    have := (w446292 D hD).map_aeval p τ
    simp only [w446292, Derivation.mk_coe, LinearMap.coe_mk, AddHom.coe_mk] at this
    rw [this, w512329, smul_eq_mul, map_mul, aeval_X, mul_comm]
  set n := p.natDegree
  have hz : τ⁻¹ ^ n * aeval τ (X * derivative p) ∈ O := by
    refine w291566 hE hσ hτ ?_
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [natDegree_eq_zero.1 h |>.choose_spec.symm, derivative_C, mul_zero, natDegree_zero]
      exact Nat.zero_le _
    · refine (natDegree_mul_le).trans ?_
      have := natDegree_derivative_le p
      rw [natDegree_X]
      omega
  have hw : O.valuation (τ⁻¹ ^ n * aeval τ p) = 1 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · obtain ⟨a, ha⟩ := natDegree_eq_zero.1 h
      rw [h, pow_zero, one_mul, ← ha, aeval_C]
      exact w418721 hE (by rintro rfl; exact hp (by rw [← ha, map_zero]))
    · obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hle : p.eraseLead.natDegree ≤ m := (eraseLead_natDegree_le p).trans (by omega)
      have hsplit : τ⁻¹ ^ n * aeval τ p = algebraMap E M p.leadingCoeff +
          τ⁻¹ * (τ⁻¹ ^ m * aeval τ p.eraseLead) := by
        conv_lhs => rw [← p.eraseLead_add_monomial_natDegree_leadingCoeff]
        rw [map_add, aeval_monomial, show p.natDegree = m + 1 from hm]
        rw [hm]
        have h3 : τ⁻¹ ^ (m + 1) * τ ^ (m + 1) = 1 := by rw [← mul_pow, inv_mul_cancel₀ hτ, one_pow]
        linear_combination algebraMap E M p.leadingCoeff * h3
      rw [hsplit, Valuation.map_add_eq_of_lt_left]
      · exact w418721 hE (leadingCoeff_ne_zero.2 hp)
      · rw [w418721 hE (leadingCoeff_ne_zero.2 hp), map_mul]
        have := (O.valuation_le_one_iff _).2 (w291566 hE hσ hτ hle)
        calc _ ≤ O.valuation τ⁻¹ * 1 := by gcongr
          _ < 1 := by simpa using hσ
  have w713276 : aeval τ p ≠ 0 := by
    intro h0; rw [h0, mul_zero, map_zero] at hw; exact zero_ne_one hw
  have : D (aeval τ p) / aeval τ p = (τ⁻¹ ^ n * aeval τ (X * derivative p)) / (τ⁻¹ ^ n * aeval τ p) := by
    rw [w238492, mul_div_mul_left _ _ (pow_ne_zero _ (inv_ne_zero hτ))]
  rw [this]
  refine (O.valuation_le_one_iff _).1 ?_
  rw [map_div₀, hw, div_one]
  exact (O.valuation_le_one_iff _).2 hz

theorem w319369 [CharZero M] (hE : ∀ a : E, algebraMap E M a ∈ O) (hσ : O.valuation τ⁻¹ < 1) (hτ : τ ≠ 0)
    (D : Derivation ℚ M M) (hD : ∀ a : E, D (algebraMap E M a) = 0) (w512329 : D τ = τ)
    {g : M} (hg : g ∈ IntermediateField.adjoin E {τ}) : D g / g ∈ O := by
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff E _).1 hg
  by_cases hr : aeval τ r = 0
  · simp [hr]
  by_cases hs : aeval τ s = 0
  · simp [hs]
  have hr' : r ≠ 0 := by rintro rfl; exact hr (map_zero _)
  have hs' : s ≠ 0 := by rintro rfl; exact hs (map_zero _)
  have key : D (aeval τ r / aeval τ s) / (aeval τ r / aeval τ s) =
      D (aeval τ r) / aeval τ r - D (aeval τ s) / aeval τ s := by
    rw [div_eq_mul_inv (aeval τ r), D.leibniz, D.leibniz_inv]
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [key]
  exact O.sub_mem (w399306 hE hσ hτ D hD w512329 hr') (w399306 hE hσ hτ D hD w512329 hs')

end Valuation

section Series
variable (E : Type) [Field E] [CharZero E]

def w145059 : Derivation ℚ (PowerSeries E) (PowerSeries E) :=
  (PowerSeries.X : PowerSeries E) • (PowerSeries.derivative (R := E)).restrictScalars ℚ

theorem w361473 (r : PowerSeries E) : w145059 E r = PowerSeries.X * PowerSeries.derivative (R := E) r := rfl

theorem w184976 {R K : Type} [CommRing R] [Algebra ℚ R] [Field K] [CharZero K] [Algebra R K]
    [IsFractionRing R K] (d : Derivation ℚ R R) :
    ∃ D : Derivation ℚ K K, ∀ r, D (algebraMap R K r) = algebraMap R K (d r) := by
  have : IsScalarTower ℚ R K := IsScalarTower.of_algebraMap_eq fun q =>
    congrArg (· q) (Subsingleton.elim (algebraMap ℚ K) ((algebraMap R K).comp (algebraMap ℚ R)))
  have : Algebra.FormallyEtale R K := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors R)
  let f : Ω[R⁄ℚ] →ₗ[R] K := (Algebra.linearMap R K).comp d.liftKaehlerDifferential
  let g : Ω[K⁄ℚ] →ₗ[K] K :=
    (f.liftBaseChange K).comp (tensorKaehlerEquivOfFormallyEtale ℚ R K).symm.toLinearMap
  refine ⟨g.compDer (KaehlerDifferential.D ℚ K), fun x => ?_⟩
  change g (KaehlerDifferential.D ℚ K (algebraMap R K x)) = _
  simp only [g, f, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, LinearMap.liftBaseChange_tmul, one_smul,
    Algebra.linearMap_apply, Derivation.liftKaehlerDifferential_comp_D]

def w697367 {M : Type} [Field M] [CharZero M] (f : M →+ M) (h1 : f 1 = 0)
    (h : ∀ a b, f (a * b) = a * f b + b * f a) : Derivation ℚ M M where
  toFun := f
  map_add' := f.map_add
  map_smul' c x := map_rat_smul f c x
  map_one_eq_zero' := h1
  leibniz' a b := by simpa [smul_eq_mul] using h a b

theorem w909807 : ∃ (M : Type) (_ : Field M) (_ : CharZero M) (_ : IsAlgClosed M) (_ : Algebra E M)
    (ι : PowerSeries E →ₐ[E] M) (D : Derivation ℚ M M), Function.Injective ι ∧ ∀ r, D (ι r) = ι (w145059 E r) := by
  let F := FractionRing (PowerSeries E)
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap E F).injective
  obtain ⟨D₁, h₁⟩ := w184976 (K := F) (w145059 E)
  obtain ⟨D, h⟩ := w439130.V.v651840.w165058 F D₁
  let ι : PowerSeries E →ₐ[E] AlgebraicClosure F := IsScalarTower.toAlgHom E (PowerSeries E) (AlgebraicClosure F)
  have hι : ∀ r, ι r = algebraMap F (AlgebraicClosure F) (algebraMap (PowerSeries E) F r) := fun r =>
    IsScalarTower.algebraMap_apply (PowerSeries E) F (AlgebraicClosure F) r
  refine ⟨AlgebraicClosure F, inferInstance, inferInstance, inferInstance, inferInstance, ι,
    w697367 D.toLinearMap.toAddMonoidHom D.map_one_eq_zero (fun a b => by simp [smul_eq_mul]),
    fun a b hab => ?_, fun r => ?_⟩
  · rw [hι, hι] at hab
    exact IsFractionRing.injective (PowerSeries E) F ((algebraMap F (AlgebraicClosure F)).injective hab)
  · change D (ι r) = _
    rw [hι, hι, h, h₁]

omit [CharZero E] in
theorem v075497 {M : Type} [Field M] [Algebra E M] (ι : PowerSeries E →ₐ[E] M) (p : E[X]) :
    ι (p : PowerSeries E) = aeval (ι PowerSeries.X) p := by
  rw [Polynomial.aeval_algHom_apply, aeval_def, ← Polynomial.eval₂_C_X_eq_coe]
  rfl

omit [CharZero E] in
theorem v288244 {M : Type} [Field M] [Algebra E M] (ι : PowerSeries E →ₐ[E] M) (hι : Function.Injective ι) :
    Transcendental E (ι PowerSeries.X) := by
  rintro ⟨p, hp, h⟩
  apply hp
  rw [← Polynomial.coe_eq_zero_iff]
  apply hι
  rw [map_zero, ← h, v075497]

end Series

section Flow
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : v354052 k K} {ι : Type} [DecidableEq ι]
  (P : v499093 𝓑.D (𝓑.v185394 ⊕ ι))

theorem w705550 (a j : 𝓑.v185394) (u : K) :
    v239065 P a (P.x (.inl j) u) = (Matrix.of fun j b => v821038 P (.inl j) b)⁻¹ a j * P.x (.inl j) (𝓑.D u) := by
  rw [v239065, ← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
  simp [P.w981607, smul_eq_mul]

variable {E : Type} [Field E] [Algebra P.L E] (y : 𝓑.v185394 → E) (S : P.L →+* PowerSeries E)
  (hS : ∀ f, PowerSeries.derivative (R := E) (S f) = ∑ a, PowerSeries.C (y a) * S (v239065 P a f))
include hS

omit [Algebra P.L E] in
theorem w488990 (j : 𝓑.v185394) (u : K) :
    PowerSeries.derivative (R := E) (S (P.x (.inl j) u)) =
      S (P.x (.inl j) (𝓑.D u)) * PowerSeries.derivative (R := E) (S (P.x (.inl j) 𝓑.t)) := by
  rw [hS, hS, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [w705550, w705550, 𝓑.w308399, map_one, mul_one, map_mul]
  ring

omit [Algebra P.L E] in
theorem w823380 (w557112 : (Matrix.of fun j b => v821038 P (.inl j) b).det ≠ 0) (b : 𝓑.v185394) :
    ∑ j, S (P.x (.inl j) (𝓑.s b)) * PowerSeries.derivative (R := E) (S (P.x (.inl j) 𝓑.t)) =
      PowerSeries.C (y b) := by
  set V : Matrix 𝓑.v185394 𝓑.v185394 P.L := Matrix.of fun j b => v821038 P (.inl j) b
  have hinv : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V (Ne.isUnit w557112)
  have h1 : ∀ j, PowerSeries.derivative (R := E) (S (P.x (.inl j) 𝓑.t)) = ∑ a, PowerSeries.C (y a) * S (V⁻¹ a j) := by
    intro j
    rw [hS]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [w705550, 𝓑.w308399, map_one, mul_one]
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h2 : ∀ a, ∑ j, S (P.x (.inl j) (𝓑.s b)) * (PowerSeries.C (y a) * S (V⁻¹ a j)) =
      PowerSeries.C (y a) * S ((V⁻¹ * V) a b) := by
    intro a
    rw [Matrix.mul_apply, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]
    simp only [V, v821038, Matrix.of_apply]
    ring
  simp_rw [h2, hinv, Matrix.one_apply, apply_ite S, map_one, map_zero, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

omit hS in
theorem w404377 [CharZero E] (hS0 : ∀ f, PowerSeries.constantCoeff (S f) = algebraMap P.L E f)
    (hS : ∀ f, PowerSeries.derivative (R := E) (S f) = ∑ a, PowerSeries.C (y a) * S (v239065 P a f))
    (f : P.L) (hf : ∀ a, v239065 P a f = 0) : S f = PowerSeries.C (algebraMap P.L E f) := by
  have hd : PowerSeries.derivative (R := E) (S f) = 0 := by simp [hS, hf]
  ext n
  rcases n with _ | n
  · simpa using hS0 f
  · have := congrArg (PowerSeries.coeff n) hd
    rw [PowerSeries.coeff_derivative, map_zero] at this
    rw [PowerSeries.coeff_C]
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    exact (mul_eq_zero.1 this).resolve_right (by exact_mod_cast Nat.succ_ne_zero n)

end Flow

section Small
variable {E M : Type} [Field E] [CharZero E] [Field M] [CharZero M] [IsAlgClosed M] [Algebra E M]
  (ιM : PowerSeries E →ₐ[E] M)

theorem w309724 (alg : w439130.V.v651840.w089210) (hinj : Function.Injective ιM)
    (w271337 : Derivation ℚ M M) (w696391 : ∀ r, w271337 (ιM r) = ιM (w145059 E r)) {O : ValuationSubring M}
    (hE : ∀ a : E, algebraMap E M a ∈ O) (hσ : O.valuation (ιM PowerSeries.X)⁻¹ < 1) {g : PowerSeries E}
    (hg : ιM g ∈ O) (halg : IsAlgebraic E⟮ιM PowerSeries.X⟯ (ιM g)) :
    O.valuation (ιM (PowerSeries.derivative (R := E) g)) < 1 := by
  set τ := ιM PowerSeries.X
  have w551961 : τ ≠ 0 := fun h => PowerSeries.X_ne_zero (hinj (h.trans (map_zero ιM).symm))
  have hD : ∀ r, w271337 (ιM r) = τ * ιM (PowerSeries.derivative (R := E) r) := fun r => by
    rw [w696391, w361473, map_mul]
  have hD0 : ∀ a : E, w271337 (algebraMap E M a) = 0 := fun a => by
    rw [← ιM.commutes, hD, Derivation.map_algebraMap, map_zero, mul_zero]
  have w512329 : w271337 τ = τ := by rw [hD, PowerSeries.derivative_X, map_one, mul_one]
  obtain ⟨w457383, w943557, himp⟩ := alg M O (fun q => by rw [← map_ratCast (algebraMap E M)]; exact hE q)
    (E⟮τ⟯.restrictScalars ℚ) (ιM g) halg
  have w463900 : w439130.V.v651840.w352120 O False w271337 (ιM g) := himp False w271337 fun z hz =>
    ⟨(O.valuation_le_one_iff _).2 (w319369 hE hσ w551961 w271337 hD0 w512329 ((mem_restrictScalars ℚ).1 (w943557 z hz))),
      False.elim⟩
  by_cases hg0 : ιM g = 0
  · have : g = 0 := hinj (hg0.trans (map_zero _).symm)
    simp [this]
  have hd : ιM (PowerSeries.derivative (R := E) g) = τ⁻¹ * (w271337 (ιM g) / ιM g * ιM g) := by
    rw [div_mul_cancel₀ _ hg0, hD, ← mul_assoc, inv_mul_cancel₀ w551961, one_mul]
  rw [hd, map_mul, map_mul]
  have h1 := w463900.1
  have h2 := (O.valuation_le_one_iff _).2 hg
  calc _ ≤ O.valuation τ⁻¹ * (1 * 1) := by gcongr
    _ < 1 := by simpa using hσ

end Small

section Algebraic
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : v354052 k K} {ι : Type} [DecidableEq ι]
  {P : v499093 𝓑.D (𝓑.v185394 ⊕ ι)} {E M : Type} [Field E] [Field M] [CharZero M] [Algebra E M]
  (S : P.L →+* PowerSeries E) (ιM : PowerSeries E →ₐ[E] M)

theorem w527550 (hτ : Transcendental E (ιM PowerSeries.X))
    (w775088 : ∀ e ≤ Fintype.card 𝓑.v185394, ∃ p q : E[X], q ≠ 0 ∧
      (q : PowerSeries E) * S (v597120 P e / v597120 P 0) = p)
    (hconst : ∀ c : k, ∃ a : E, S (algebraMap k P.L c) = PowerSeries.C a) (j : 𝓑.v185394) (u : K) :
    IsAlgebraic E⟮ιM PowerSeries.X⟯ (ιM (S (P.x (.inl j) u))) := by
  set τ := ιM PowerSeries.X
  let w842049 : P.L →+* M := (ιM : PowerSeries E →+* M).comp S
  have w132949 : ∀ f, w842049 f = ιM (S f) := fun _ => rfl
  set n := Fintype.card 𝓑.v185394
  have hφ : ∀ e ≤ n, w842049 (v597120 P e / v597120 P 0) ∈ E⟮τ⟯ := by
    intro e he
    obtain ⟨p, q, hq, h⟩ := w775088 e he
    have hq' : aeval τ q ≠ 0 := fun h0 => hτ ⟨q, hq, h0⟩
    have h' := congrArg ιM h
    rw [map_mul, v075497, v075497] at h'
    refine (mem_adjoin_simple_iff E _).2 ⟨p, q, ?_⟩
    rw [w132949, ← h', mul_div_cancel_left₀ _ hq']
  have hx0 : ∀ i : 𝓑.v185394, P.x (.inl i) 𝓑.t ≠ 0 := fun i h0 =>
    𝓑.transcendental ((((P.x (.inl i)).toRingHom.injective (h0.trans (map_zero _).symm)) ▸ isAlgebraic_zero))
  have h0 : v597120 P 0 ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => by simpa using hx0 i
  let u' : 𝓑.v185394 → M := fun i => w842049 (P.x (.inl i) 𝓑.t)
  let G : M[X] := C (w842049 (v597120 P 0))⁻¹ * ∏ i, (X - C (u' i))
  have hG : ∀ e : ℕ, G.eval (e : M) = w842049 (v597120 P e / v597120 P 0) := by
    intro e
    simp only [G, eval_mul, eval_C, eval_prod, eval_sub, eval_X, map_div₀, v597120, map_prod, map_sub, map_natCast,
      u']
    rw [div_eq_inv_mul]
  let Sf := E⟮τ⟯
  have w573381 : Set.InjOn (fun e : ℕ => (e : Sf)) ↑(Finset.range (n + 1)) := fun a _ b _ h => by
    have := congrArg Subtype.val h
    simpa using this
  let r : ℕ → Sf := fun e => if h : e ≤ n then ⟨w842049 (v597120 P e / v597120 P 0), hφ e h⟩ else 0
  let H := Lagrange.interpolate (Finset.range (n + 1)) (fun e : ℕ => (e : Sf)) r
  have hHG : H.map (algebraMap Sf M) = G := by
    refine Polynomial.eq_of_degree_sub_lt_of_eval_index_eq (v := fun e : ℕ => (e : M)) (Finset.range (n + 1))
      (fun a _ b _ h => Nat.cast_injective h) ?_ ?_
    · rw [Finset.card_range]
      refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
      · have := Lagrange.degree_interpolate_lt r w573381
        rw [Finset.card_range] at this
        exact degree_map_le.trans_lt this
      · refine (degree_le_of_natDegree_le ?_).trans_lt (WithBot.coe_lt_coe.2 (Nat.lt_succ_self n))
        refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
        rw [Finset.sum_congr rfl fun i _ => natDegree_X_sub_C (u' i), Finset.sum_const, smul_eq_mul, mul_one]
        exact le_rfl
    · intro e he
      have w681963 : e ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 he)
      rw [eval_map, eval₂_at_natCast, Lagrange.eval_interpolate_at_node r w573381 he, hG]
      simp [r, w681963]
  have hH : H ≠ 0 := by
    intro h
    have := hG 0
    rw [← hHG, h, Polynomial.map_zero, eval_zero, div_self h0, map_one] at this
    exact zero_ne_one this
  have hu : ∀ i, IsAlgebraic Sf (u' i) := fun i => ⟨H, hH, by
    rw [aeval_def, eval₂_eq_eval_map, hHG, eval_mul, eval_prod,
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp), mul_zero]⟩
  let A := algebraicClosure Sf M
  let ψ : K →+* M := w842049.comp (P.x (.inl j)).toRingHom
  have w362415 : ∀ c : k, ψ (algebraMap k K c) ∈ A.toSubfield := by
    intro c
    obtain ⟨a, ha⟩ := hconst c
    have : ψ (algebraMap k K c) = algebraMap E M a := by
      simp only [ψ, w842049, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes, ha]
      exact ιM.commutes a
    rw [this]
    exact A.algebraMap_mem ⟨algebraMap E M a, Sf.algebraMap_mem a⟩
  let w163444 : IntermediateField k K := (A.toSubfield.comap ψ).toIntermediateField w362415
  have w858620 : k⟮𝓑.t⟯ ≤ w163444 := adjoin_simple_le_iff.2 (mem_algebraicClosure_iff.2 (hu j))
  have : Module.Finite k⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  obtain ⟨p, hp, hpu⟩ := Algebra.IsAlgebraic.isAlgebraic (R := k⟮𝓑.t⟯) u
  let ρ : k⟮𝓑.t⟯ →+* A := (ψ.comp (algebraMap k⟮𝓑.t⟯ K)).codRestrict A (fun r => w858620 r.2)
  have w421116 : IsAlgebraic A (ψ u) := by
    refine ⟨p.map ρ, (Polynomial.map_ne_zero_iff ρ.injective).2 hp, ?_⟩
    rw [aeval_def, eval₂_map]
    have : (algebraMap A M).comp ρ = ψ.comp (algebraMap k⟮𝓑.t⟯ K) := by ext; rfl
    rw [this, ← hom_eval₂, ← aeval_def, hpu, map_zero]
  exact IsAlgebraic.restrictScalars Sf w421116

end Algebraic


end w865507

open w865507 in
theorem w142299 : w865507 := by
  intro w190780 alg w382262 w103055 w871922 k K _ _ _ _ 𝓑 w387345 ι _ P D₀ y hy
  obtain ⟨M, _, _, _, _, ιM, w271337, hinj, w696391⟩ := w909807 (AlgebraicClosure P.L)
  obtain ⟨⟨T, w857782, w944431⟩, -⟩ := w871922 k K 𝓑 ι P
  let ev : MvPolynomial 𝓑.v185394 P.L →+* AlgebraicClosure P.L := (MvPolynomial.aeval y).toRingHom
  let S : P.L →+* PowerSeries (AlgebraicClosure P.L) := (PowerSeries.map ev).comp T
  have hSc : ∀ f m, PowerSeries.coeff m (S f) = MvPolynomial.aeval y (w593185 P f m) := fun f m => by
    simp [S, ev, PowerSeries.coeff_map, w857782]
  have hS0 : ∀ f, PowerSeries.constantCoeff (S f) = algebraMap P.L (AlgebraicClosure P.L) f := fun f => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hSc]
    simp [w593185]
  have w428092 : ∀ g, PowerSeries.derivative (R := AlgebraicClosure P.L) (PowerSeries.map ev g) =
      PowerSeries.map ev (PowerSeries.derivative (R := MvPolynomial 𝓑.v185394 P.L) g) := fun g => by
    ext m
    simp [PowerSeries.coeff_derivative, PowerSeries.coeff_map]
  have hS : ∀ f, PowerSeries.derivative (R := AlgebraicClosure P.L) (S f) =
      ∑ a, PowerSeries.C (y a) * S (v239065 P a f) := fun f => by
    have h2 : PowerSeries.derivative (R := MvPolynomial 𝓑.v185394 P.L) (T f) = _ := w944431 f
    show PowerSeries.derivative (R := AlgebraicClosure P.L) (PowerSeries.map ev (T f)) = _
    rw [w428092, h2, map_sum]
    simp [S, ev, PowerSeries.map_C]
  have hconst : ∀ c : k, ∃ a, S (algebraMap k P.L c) = PowerSeries.C a := fun c =>
    ⟨_, w404377 P y S hS0 hS _ fun a => (v239065 P a).map_algebraMap c⟩
  have w775088 : ∀ e ≤ Fintype.card 𝓑.v185394, ∃ p q : (AlgebraicClosure P.L)[X], q ≠ 0 ∧
      (q : PowerSeries (AlgebraicClosure P.L)) * S (v597120 P e / v597120 P 0) = p := by
    intro e he
    refine w190780 _ _ D₀ fun D hD => ?_
    have h : ev (w470916 P e D) = 0 := hy e he D hD
    rw [w470916, w167561, RingHom.map_det] at h
    convert h using 2
    ext i j
    simp [RingHom.mapMatrix_apply, hSc, ev]
  have w557112 : (Matrix.of fun j b => v821038 P (.inl j) b).det ≠ 0 :=
    w103055 k K 𝓑.D (𝓑.v185394 ⊕ ι) 𝓑.v185394 P ⟨Sum.inl, Sum.inl_injective⟩ 𝓑.s (w382262 k K 𝓑).1
  have hτ := v288244 (AlgebraicClosure P.L) ιM hinj
  obtain ⟨O, w213867, hσ⟩ := w529597 hτ
  funext b
  show y b = 0
  by_contra hb
  have key : ∀ j, O.valuation (ιM (S (P.x (.inl j) (𝓑.s b)) *
      PowerSeries.derivative (R := AlgebraicClosure P.L) (S (P.x (.inl j) 𝓑.t)))) < 1 := by
    intro j
    let ψ : K →+* M := (ιM : PowerSeries (AlgebraicClosure P.L) →+* M).comp (S.comp (P.x (.inl j)).toRingHom)
    have hk : ∀ c : k, algebraMap k K c ∈ O.comap ψ := fun c => by
      obtain ⟨a, ha⟩ := hconst c
      rw [ValuationSubring.mem_comap]
      have : ψ (algebraMap k K c) = algebraMap _ M a := by
        simp only [ψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes, ha]
        exact ιM.commutes a
      rw [this]
      exact w213867 a
    have hreg : 𝓑.s b • KaehlerDifferential.D k K 𝓑.t ∈ w097822 k K := w387345 b
    simp only [w097822, Submodule.mem_iInf] at hreg
    have w477261 := hreg (O.comap ψ) hk
    set w := ιM (PowerSeries.derivative (R := AlgebraicClosure P.L) (S (P.x (.inl j) 𝓑.t)))
    let lam : Ω[K⁄k] →ₗ[K] K := 𝓑.D.liftKaehlerDifferential
    have w605702 : lam (𝓑.s b • KaehlerDifferential.D k K 𝓑.t) = 𝓑.s b := by
      simp [lam, 𝓑.w308399]
    suffices h : ∀ ω ∈ Submodule.span k
        {r | ∃ c ∈ O.comap ψ, ∃ u ∈ O.comap ψ, r = c • KaehlerDifferential.D k K u},
        O.valuation (ψ (lam ω) * w) < 1 by
      have := h _ w477261
      rw [w605702] at this
      simpa [ψ, w, map_mul] using this
    intro ω hω
    induction hω using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨c, hc, u, hu, rfl⟩ := hz
      have e1 : lam (c • KaehlerDifferential.D k K u) = c * 𝓑.D u := by simp [lam]
      have e2 : ψ (𝓑.D u) * w = ιM (PowerSeries.derivative (R := AlgebraicClosure P.L) (S (P.x (.inl j) u))) := by
        rw [w488990 P y S hS j u, map_mul]
        rfl
      rw [e1, map_mul ψ, mul_assoc, e2, map_mul]
      have h1 := (O.valuation_le_one_iff _).2 (ValuationSubring.mem_comap.1 hc)
      have h2 := w309724 ιM alg hinj w271337 w696391 w213867 hσ (ValuationSubring.mem_comap.1 hu)
        (w527550 S ιM hτ w775088 hconst j u)
      calc _ ≤ 1 * O.valuation (ιM (PowerSeries.derivative (R := AlgebraicClosure P.L) (S (P.x (.inl j) u)))) := by
            gcongr
        _ < 1 := by simpa using h2
    | zero => simp
    | add z₁ z₂ _ _ h₁ h₂ =>
      rw [map_add, map_add, add_mul]
      exact Valuation.map_add_lt _ h₁ h₂
    | smul c z _ hz =>
      rw [LinearMap.map_smul_of_tower, Algebra.smul_def, map_mul ψ, mul_assoc, map_mul]
      have h1 : O.valuation (ψ (algebraMap k K c)) ≤ 1 :=
        (O.valuation_le_one_iff _).2 (ValuationSubring.mem_comap.1 (hk c))
      calc _ ≤ 1 * O.valuation (ψ (lam z) * w) := by gcongr
        _ < 1 := by simpa using hz
  have hlt : O.valuation (ιM (PowerSeries.C (y b))) < 1 := by
    rw [← w823380 P y S hS w557112 b, map_sum]
    exact Valuation.map_sum_lt _ one_ne_zero fun j _ => key j
  have hC : ιM (PowerSeries.C (y b)) = algebraMap _ M (y b) := ιM.commutes (y b)
  rw [hC, w418721 w213867 hb] at hlt
  exact lt_irrefl _ hlt

end w387988.w897473
