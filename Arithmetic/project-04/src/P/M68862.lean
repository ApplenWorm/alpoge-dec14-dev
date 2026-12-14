import P.M08498
import P.M43362

noncomputable section

namespace w439130.w402975

open Polynomial V.w052580 V.w618655 v518328

theorem w859535 (F : Type) [Field F] [NumberField F] : 1 ≤ 1 + Real.log |(NumberField.discr F : ℝ)| :=
  le_add_of_nonneg_right ((Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm)

theorem w563648 {K : Type} [Field K] (O : ValuationSubring K) {p : K[X]} {x : K} (hp : ∀ j, p.coeff j ∈ O)
    (hx : p.eval x = 0) : p.leadingCoeff * x ∈ O := by
  obtain ⟨q, rfl⟩ := (mem_lifts (f := algebraMap O K) p).1 ((lifts_iff_coeff_lifts p).2 fun j => ⟨⟨_, hp j⟩, rfl⟩)
  obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.1
    (isIntegral_leadingCoeff_smul q x (by rwa [eval_map_algebraMap] at hx))
  rw [leadingCoeff_map_of_injective (IsFractionRing.injective O K), ← Algebra.smul_def, ← hc]
  exact c.2

variable {M : ℕ} {X : w379801 M} {m m' : ℕ} {f f' : X.K}

theorem v703907.v262091 (h : v703907 X m f) : X.w884518 (fun _ : Fin 1 => 1) m 0 f := by
  classical
  intro O b hO _ _
  obtain ⟨u, hu, hj, hf⟩ := h O hO
  let w : Fin X.n → X.K := fun l => if O.valuation (u l) = 1 then u l else 1 + u l
  have unit : ∀ l, O.valuation (w l) = 1 := fun l => by
    by_cases hl : O.valuation (u l) = 1
    · simp only [w, ite_eq_left hl, hl]
    · simp only [w, ite_eq_right hl]
      exact O.valuation.map_one_add_of_lt (lt_of_le_of_ne ((O.valuation_le_one_iff _).2 (hu l)) hl)
  have ne : ∏ l, w l ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ h₀ => by simpa [h₀] using unit l
  have w907786 : X.v542752 w = (∏ l, w l)⁻¹ * v882934 X u := by
    rw [← Finset.prod_inv_distrib, v882934, ← Matrix.det_mul_column, w379801.v542752]
    congr 1
    ext i j
    have : X.D j (w i) = X.D j (u i) := by
      simp only [w]
      split_ifs <;> simp
    simp only [Matrix.of_apply, this]
    ring
  refine ⟨w, w907786 ▸ mul_ne_zero (inv_ne_zero ne) hj, ?_, fun _ => unit⟩
  have : f / (X.x b ^ 0 * X.v542752 w ^ m) = f / v882934 X u ^ m * (∏ l, w l) ^ m := by
    rw [w907786, mul_pow, inv_pow]
    field_simp
  rw [this]
  exact mul_mem hf (pow_mem (prod_mem fun l _ => (O.valuation_le_one_iff _).1 (unit l).le) m)

theorem v703907.both (h : v703907 X m f) (h' : v703907 X m' f') (O : ValuationSubring X.K)
    (hO : w556954 ℚ X.n O) : ∃ u : Fin X.n → X.K, (∀ l, u l ∈ O) ∧ v882934 X u ≠ 0 ∧
      f / v882934 X u ^ m ∈ O ∧ f' / v882934 X u ^ m' ∈ O := by
  obtain ⟨u, hu, hj, hf⟩ := h O hO
  obtain ⟨u', hu', hj', hf'⟩ := h' O hO
  have key : ∀ (a b c : X.K) (n : ℕ), a ≠ 0 → c / a ^ n ∈ O → a / b ∈ O → c / b ^ n ∈ O := fun a b c n ha h₁ h₂ => by
    have := mul_mem h₁ (pow_mem h₂ n)
    rwa [div_pow, div_mul_div_cancel₀ (pow_ne_zero n ha)] at this
  rcases O.mem_or_inv_mem (v882934 X u / v882934 X u') with c | c
  · exact ⟨u', hu', hj', key _ _ _ _ hj hf c, hf'⟩
  · exact ⟨u, hu, hj, hf, key _ _ _ _ hj' hf' (by rwa [inv_div] at c)⟩

theorem v703907.mul (h : v703907 X m f) (h' : v703907 X m' f') : v703907 X (m + m') (f * f') := fun O hO =>
  (h.both h' O hO).imp fun u hu => ⟨hu.1, hu.2.1, by
    rw [pow_add, ← div_mul_div_comm]
    exact mul_mem hu.2.2.1 hu.2.2.2⟩

theorem v703907.v227210 (h : v703907 X m' f') {ι : Type} {a : ι → X.K} (ha : ∀ i, v703907 X m (a i)) (s : Finset ι) :
    v703907 X (s.card * m) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun O hO => (h O hO).imp fun u hu => ⟨hu.1, hu.2.1, by simp⟩
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm]
    exact (ha i).mul ih

theorem w905619 (h : ∀ i, ∃ τ : X.K, τ ≠ 0 ∧ v703907 X m τ ∧ v703907 X m (X.x i * τ)) :
    w524132 X ((M + 1) * m) := by
  choose τ h₀ h₁ h₂ using h
  refine ⟨∏ i, τ i, Finset.prod_ne_zero_iff.2 fun i _ => h₀ i, fun i => ?_⟩
  have := (h₁ 0).v227210 (a := fun b => (if i = b then X.x b else 1) * τ b) (m := m) (fun b => by
    split_ifs
    exacts [h₂ b, by simpa using h₁ b]) Finset.univ
  rwa [Finset.prod_mul_distrib, Finset.prod_ite_eq, ite_eq_left (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin] at this

theorem w669802 {s φ x : X.K} {δ : ℕ} {p : X.K[X]} (hs : s ≠ 0) (h : v703907 X 1 s) (h' : v703907 X 1 (φ * s))
    (hp : p ≠ 0) (hx : p.eval x = 0) (hc : ∀ j, ∃ r : ℚ[X], r.natDegree ≤ δ ∧ p.coeff j = aeval φ r) :
    ∃ τ : X.K, τ ≠ 0 ∧ v703907 X δ τ ∧ v703907 X δ (x * τ) := by
  have key : ∀ O, w556954 ℚ X.n O → ∃ u : Fin X.n → X.K, (∀ l, u l ∈ O) ∧ v882934 X u ≠ 0 ∧
      s ^ δ * p.leadingCoeff / v882934 X u ^ δ ∈ O ∧ x * (s ^ δ * p.leadingCoeff) / v882934 X u ^ δ ∈ O := by
    intro O hO
    obtain ⟨u, hu, hj, a, b⟩ := h.both h' O hO
    rw [pow_one] at a
    rw [pow_one, mul_div_assoc] at b
    have mem : ∀ j, (C ((s / v882934 X u) ^ δ) * p).coeff j ∈ O := fun j => by
      obtain ⟨r, hr, e⟩ := hc j
      rw [coeff_C_mul, e, aeval_eq_sum_range' (Nat.lt_succ_of_le hr), Finset.mul_sum]
      refine sum_mem fun i hi => ?_
      obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ (Finset.mem_range.1 hi))
      have := mul_mem (hO.1 (r.coeff i)) (mul_mem (pow_mem b i) (pow_mem a l))
      rw [Algebra.smul_def]
      convert this using 1
      ring
    have top := w563648 O mem (x := x) (by rw [eval_mul, hx, mul_zero])
    have lead := mem p.natDegree
    rw [leadingCoeff_mul, leadingCoeff_C] at top
    rw [coeff_C_mul, coeff_natDegree] at lead
    refine ⟨u, hu, hj, ?_, ?_⟩
    · convert lead using 1
      ring
    · convert top using 1
      ring
  exact ⟨_, mul_ne_zero (pow_ne_zero _ hs) (leadingCoeff_ne_zero.2 hp),
    fun O hO => (key O hO).imp fun _ a => ⟨a.1, a.2.1, a.2.2.1⟩,
    fun O hO => (key O hO).imp fun _ a => ⟨a.1, a.2.1, a.2.2.2⟩⟩

theorem w619519 (Ω : (Fin X.n → Derivation ℚ X.K X.K) → X.K)
    (w976298 : ∀ (A : Matrix (Fin X.n) (Fin X.n) X.K) D, Ω (fun i => ∑ j, A i j • D j) = A.det * Ω D)
    (h : ∀ O : ValuationSubring X.K, w556954 ℚ X.n O → ∃ (z : Fin X.n → X.K)
      (D : Fin X.n → Derivation ℚ X.K X.K), (∀ i, z i ∈ O) ∧ (∀ i j, D i (z j) = if i = j then 1 else 0) ∧
        Ω D ^ m * f ∈ O) : v703907 X m (Ω X.D ^ m * f) := by
  intro O hO
  obtain ⟨z, D, hz, dual, mem⟩ := h O hO
  obtain ⟨A, rfl⟩ : ∃ A : Matrix (Fin X.n) (Fin X.n) X.K, D = fun i => ∑ j, A i j • X.D j :=
    ⟨Matrix.of fun i j => X.D.repr (D i) j, funext fun i => (X.D.sum_repr (D i)).symm⟩
  have one : A.det * v882934 X z = 1 := by
    rw [v882934, ← Matrix.det_transpose (Matrix.of _), ← Matrix.det_mul, ← Matrix.det_one (n := Fin X.n)]
    congr 1
    ext i j
    rw [Matrix.one_apply, ← dual]
    simp [Matrix.mul_apply]
  refine ⟨z, hz, right_ne_zero_of_mul_eq_one one, ?_⟩
  rw [w976298, eq_inv_of_mul_eq_one_left one] at mem
  convert mem using 1
  rw [mul_pow, inv_pow]
  ring

end w439130.w402975
