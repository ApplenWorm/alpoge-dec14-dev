import P.M19671
import P.M19154

set_option autoImplicit false
noncomputable section
namespace w258468.w935823.W
open IntermediateField Set Polynomial Module
open w803620 (ht w746031 w017923 w647261 w161048 w549013)
open w955610 (Over)
variable {k K ι : Type} [Field k] [Field K] [Algebra k K] [Fintype ι] {z : ι → K} {a b : K} {c c' : ℕ}

variable (k) in
def H (z : ι → K) (c : ℕ) (a : K) : Prop := ∀ O : ValuationSubring K, Over k O → O.valuation a ≤ ht z O ^ c

theorem H.mono (h : H k z c a) (e : c ≤ c') : H k z c' a := fun O o => (h O o).trans (pow_le_pow_right₀ (w017923 z O) e)
theorem H.mul (h : H k z c a) (h' : H k z c' b) : H k z (c + c') (a * b) := fun O o => by
  rw [map_mul, pow_add]
  exact mul_le_mul' (h O o) (h' O o)
theorem w038255 {O : ValuationSubring K} (h : ∀ i, z i ∈ O) : ht z O = 1 :=
  le_antisymm (w161048 le_rfl fun i => (O.valuation_le_one_iff _).2 (h i)) (w017923 z O)
theorem v122109 {O : ValuationSubring K} (e : O.valuation (a * b) = 1) (h : O.valuation a ≤ 1) (h' : O.valuation b ≤ 1) : O.valuation b = 1 := by
  rw [map_mul] at e
  exact le_antisymm h' (e.ge.trans (mul_le_of_le_one_left' h))

omit [Fintype ι] in
theorem w389279 {O : ValuationSubring K} (o : Over k O) (h : ∀ i, z i ∈ O) (p : MvPolynomial ι k) : O.valuation (MvPolynomial.aeval z p) ≤ 1 := by
  rw [O.valuation_le_one_iff]
  induction p using MvPolynomial.induction_on with
  | C r => rw [MvPolynomial.aeval_C]; exact o r
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem hp (h i)

omit [Fintype ι] in
theorem v236714 {O : ValuationSubring K} (o : Over k O) (h : ∀ i, z i ∈ O) {p q : MvPolynomial ι k} (d : p ∣ q)
    (e : O.valuation (MvPolynomial.aeval z q) = 1) : O.valuation (MvPolynomial.aeval z p) = 1 := by
  obtain ⟨r, rfl⟩ := d
  rw [mul_comm, map_mul (MvPolynomial.aeval z)] at e
  exact v122109 e (w389279 o h r) (w389279 o h p)

theorem w315074 {F : Type} [Field F] [Algebra F K] (O : ValuationSubring K)
    (h : ∀ O' : ValuationSubring K, (∀ x : F, algebraMap F K x ∈ O → algebraMap F K x ∈ O') → a ∈ O') (i : ℕ) :
    algebraMap F K ((minpoly F a).coeff i) ∈ O := by
  have : IsIntegral (O.comap (algebraMap F K)) a := by
    by_contra n
    have : IsIntegrallyClosedIn (integralClosure (O.comap (algebraMap F K)) K).toSubring K :=
      inferInstanceAs (IsIntegrallyClosedIn (integralClosure (O.comap (algebraMap F K)) K) K)
    obtain ⟨V, l, m⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
      (R := (integralClosure (O.comap (algebraMap F K)) K).toSubring) (x := a) n
    exact m (h V fun x hx => l ((integralClosure (O.comap (algebraMap F K)) K).algebraMap_mem ⟨x, hx⟩))
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' F this, coeff_map]
  exact ((minpoly (O.comap (algebraMap F K)) a).coeff i).2

theorem w269440 (O : ValuationSubring K) (w277002 : b ≠ 0) : a / b ∈ O ↔ O.valuation a ≤ O.valuation b := by
  rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 w277002))]

variable [FiniteDimensional (adjoin k (range z)) K]

theorem v010477 (h : H k z c a) (O : ValuationSubring K) (o : Over k O) (i : ℕ) :
    O.valuation (algebraMap _ K ((minpoly (adjoin k (range z)) a).coeff i)) ≤ (ht z O ^ c) ^ ((minpoly (adjoin k (range z)) a).natDegree - i) := by
  obtain ⟨β, m, w564077, e⟩ := w549013 z O
  have w140660 : β ∈ adjoin k (range z) := by
    rcases m with rfl | m
    exacts [one_mem _, subset_adjoin _ _ m]
  obtain ⟨r, hr⟩ : ∃ r : adjoin k (range z), algebraMap _ K r = β ^ c := ⟨⟨β ^ c, pow_mem w140660 c⟩, rfl⟩
  have w575353 : r ≠ 0 := fun q => pow_ne_zero c w564077 (by rw [← hr, q, map_zero])
  obtain ⟨a', rfl⟩ : ∃ a', a = r • a' := ⟨r⁻¹ • a, (smul_inv_smul₀ w575353 a).symm⟩
  rw [IsIntegrallyClosed.minpoly_smul w575353 (IsIntegral.of_finite _ a'), coeff_scaleRoots, natDegree_scaleRoots, map_mul, map_mul, map_pow,
    map_pow, hr, map_pow, e]
  refine mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (w315074 O (fun O' l => ?_) i))
  have t : ∀ x ∈ adjoin k (range z), O.valuation x ≤ ht z O → O'.valuation x ≤ O'.valuation β := fun x m q =>
    (w269440 O' w564077).1 (l ⟨x / β, div_mem m w140660⟩ ((w269440 O w564077).2 (q.trans e.ge)))
  have q : ht z O' ≤ O'.valuation β := w161048 ((map_one O'.valuation).ge.trans (t 1 (one_mem _) ((map_one _).le.trans (w017923 z O))))
    fun j => t _ (subset_adjoin _ _ ⟨j, rfl⟩) (w647261 z O j)
  have q' := (h O' fun x => l (algebraMap k _ x) (o x)).trans (pow_le_pow_left' q c)
  rw [← map_pow, ← w269440 O' (pow_ne_zero c w564077), Algebra.smul_def, hr, mul_div_cancel_left₀ _ (pow_ne_zero c w564077)] at q'
  exact q'

theorem ev (h : H k z c a) (q : (adjoin k (range z))[X]) (hq : ∀ i, ∃ n : ℕ, q.coeff i = (minpoly (adjoin k (range z)) a).coeff (i + 1) * n) :
    H k z (c * finrank (adjoin k (range z)) K) (aeval a q) := by
  intro O o
  rw [aeval_eq_sum_range]
  refine O.valuation.map_sum_le fun i _ => ?_
  obtain ⟨n, e⟩ := hq i
  by_cases l : i + 1 ≤ (minpoly (adjoin k (range z)) a).natDegree
  · rw [Algebra.smul_def, e, map_mul, map_mul, map_mul, map_pow, map_natCast, pow_mul]
    refine (mul_le_mul' (mul_le_mul' (v010477 h O o (i + 1)) ((O.valuation_le_one_iff _).2 (natCast_mem O n))) (pow_le_pow_left' (h O o) i)).trans ?_
    rw [mul_one, ← pow_add]
    have := minpoly.natDegree_le (A := adjoin k (range z)) a
    exact pow_le_pow_right₀ (one_le_pow₀ (w017923 z O)) (by omega)
  · rw [e, coeff_eq_zero_of_natDegree_lt (not_le.1 l), zero_mul, zero_smul, map_zero]
    exact zero_le

theorem v111333 (h : H k z c a) (a0 : a ≠ 0) : ∃ (r : adjoin k (range z)) (ψ : K), r ≠ 0 ∧ algebraMap _ K r = ψ * a ∧
    H k z (c * finrank (adjoin k (range z)) K) ψ ∧ H k z (c * finrank (adjoin k (range z)) K) (algebraMap _ K r) := by
  refine ⟨-(minpoly (adjoin k (range z)) a).coeff 0, aeval a (minpoly (adjoin k (range z)) a).divX,
    neg_ne_zero.2 (minpoly.coeff_zero_ne_zero (IsIntegral.of_finite _ a) a0), ?_,
    ev h _ fun i => ⟨1, by rw [coeff_divX, Nat.cast_one, mul_one]⟩, fun O o => ?_⟩
  · have := congrArg (aeval a) (divX_mul_X_add (minpoly (adjoin k (range z)) a))
    rw [minpoly.aeval, map_add, map_mul, aeval_X, aeval_C] at this
    rw [map_neg]
    exact neg_eq_of_add_eq_zero_left this
  · rw [map_neg, Valuation.map_neg, pow_mul]
    exact (v010477 h O o 0).trans (pow_le_pow_right₀ (one_le_pow₀ (w017923 z O)) (minpoly.natDegree_le (A := adjoin k (range z)) a))

variable [CharZero k] [Nonempty ι] (w589699 : w258468.w736967) (hz : AlgebraicIndependent k z) {s : ℕ} (hs : finrank (adjoin k (range z)) K ≤ s)
include w589699 hz hs

theorem w225675 (h : H k z c a) (a0 : a ≠ 0) : ∃ p ≠ (0 : MvPolynomial ι k), p.totalDegree ≤ c * s ∧
    ∀ O, Over k O → (∀ i, z i ∈ O) → O.valuation (MvPolynomial.aeval z p) = 1 → O.valuation a = 1 := by
  obtain ⟨r, ψ, w575353, e, h1, h2⟩ := v111333 h a0
  have r1 : algebraMap _ K r ≠ 0 := (_root_.map_ne_zero _).2 w575353
  obtain ⟨p, e', d⟩ := w589699 k K ι z hz (algebraMap _ K r) r.2 r1 (c * finrank (adjoin k (range z)) K) 0 fun O w280421 => by
    rw [pow_zero, mul_one]
    exact h2 O w280421.1
  refine ⟨p, fun q => r1 (by rw [e', q, map_zero]), le_trans d (Nat.mul_le_mul_left c hs), fun O o m q => ?_⟩
  rw [← e', e] at q
  exact v122109 q ((h1 O o).trans_eq (by rw [w038255 m, one_pow])) ((h O o).trans_eq (by rw [w038255 m, one_pow]))

theorem w420516 (eta : w803620.w584885) {θ φ : K} (top : adjoin (adjoin k (range z)) {θ} = ⊤) (w425015 : φ ≠ 0) (h1 : H k z s φ) (h2 : H k z s (φ * θ)) :
    ∃ p ≠ (0 : MvPolynomial ι k), p.totalDegree ≤ (s * s + s) * s * s ∧ ∀ O, Over k O → (∀ i, z i ∈ O) →
      O.valuation (MvPolynomial.aeval z p) = 1 → ∀ δ : Derivation ℤ K K, w746031 δ O (adjoin k (range z) : Set K) → w746031 δ O univ := by
  have := w803620.w684624 k (adjoin k (range z))
  obtain ⟨r, ψ, w575353, e, h3, -⟩ := v111333 h1 w425015
  obtain ⟨t, ht', top'⟩ : ∃ t, H k z (s * s + s) t ∧ adjoin (adjoin k (range z)) {t} = ⊤ := by
    refine ⟨_, (h3.mono (Nat.mul_le_mul_left s hs)).mul h2, top_unique (top.ge.trans (adjoin_simple_le_iff.2 ?_))⟩
    have := smul_mem _ (x := r⁻¹) (mem_adjoin_simple_self (adjoin k (range z)) (ψ * (φ * θ)))
    rwa [show r⁻¹ • (ψ * (φ * θ)) = θ by rw [← mul_assoc, ← e, ← Algebra.smul_def, inv_smul_smul₀ w575353]] at this
  have i := IsIntegral.of_finite (adjoin k (range z)) t
  obtain ⟨p, p0, d, hp⟩ := w225675 w589699 hz hs ((ev ht' (derivative (minpoly _ t)) fun i => ⟨i + 1, by rw [coeff_derivative, Nat.cast_succ]⟩).mono
    (Nat.mul_le_mul_left _ hs)) ((minpoly.irreducible i).separable.aeval_derivative_ne_zero (minpoly.aeval _ t))
  refine ⟨p, p0, d, fun O o m q δ w374330 x _ => ?_⟩
  refine eta (adjoin k (range z)) K O t (minpoly _ t) δ ⟨minpoly.monic i, minpoly.aeval _ t, fun n => (O.valuation_le_one_iff _).1
    ((v010477 ht' O o n).trans_eq (by rw [w038255 m, one_pow, one_pow])), hp O o m q⟩ ?_ x (top'.ge trivial)
  rintro _ ⟨y, rfl⟩
  exact w374330 _ y.2

theorem v044035 (eta : w803620.w584885) {θ : K} (top : adjoin (adjoin k (range z)) {θ} = ⊤) (T : Finset K) (hT : T.card ≤ s) (w744651 : 0 ∉ T)
    (h : ∀ τ, τ = θ ∨ τ ∈ T → ∃ φ ≠ 0, H k z s φ ∧ H k z s (φ * τ)) : ∃ p ≠ (0 : MvPolynomial ι k), p.totalDegree ≤ (s + 2) ^ 4 ∧
      ∀ O, Over k O → (∀ i, z i ∈ O) → O.valuation (MvPolynomial.aeval z p) = 1 →
        (∀ δ : Derivation ℤ K K, w746031 δ O (adjoin k (range z) : Set K) → w746031 δ O univ) ∧ ∀ τ ∈ T, O.valuation τ = 1 := by
  obtain ⟨φ, w425015, h1, h2⟩ := h θ (.inl rfl)
  obtain ⟨p, p0, d, hp⟩ := w420516 w589699 hz hs eta top w425015 h1 h2
  have : ∀ τ ∈ T, ∃ p ≠ (0 : MvPolynomial ι k), p.totalDegree ≤ s * s + s * s ∧
      ∀ O, Over k O → (∀ i, z i ∈ O) → O.valuation (MvPolynomial.aeval z p) = 1 → O.valuation τ = 1 := fun τ m => by
    obtain ⟨φ, w425015, h1, h2⟩ := h τ (.inr m)
    obtain ⟨p, p0, d, hp⟩ := w225675 w589699 hz hs h1 w425015
    obtain ⟨q, q0, d', hq⟩ := w225675 w589699 hz hs h2 (mul_ne_zero w425015 fun e => w744651 (e ▸ m))
    refine ⟨p * q, mul_ne_zero p0 q0, (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add d d'), fun O o m e => ?_⟩
    have := hq O o m (v236714 o m (dvd_mul_left _ _) e)
    rwa [map_mul, hp O o m (v236714 o m (dvd_mul_right _ _) e), one_mul] at this
  choose! q q0 d' hq using this
  refine ⟨p * ∏ τ ∈ T, q τ, mul_ne_zero p0 (Finset.prod_ne_zero_iff.2 q0), ?_, fun O o m e => ⟨hp O o m (v236714 o m (dvd_mul_right _ _) e),
    fun τ t => hq τ t O o m (v236714 o m ((Finset.dvd_prod_of_mem q t).mul_left p) e)⟩⟩
  refine (MvPolynomial.totalDegree_mul _ _).trans ((Nat.add_le_add d ((MvPolynomial.totalDegree_finsetProd _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ d').trans (Nat.mul_le_mul_right _ hT)))).trans ?_)
  exact Nat.le.intro (k := 5 * s ^ 3 + 24 * s ^ 2 + 32 * s + 16) (by ring)
end w258468.w935823.W
