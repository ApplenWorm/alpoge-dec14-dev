import P.M34223

noncomputable section

namespace w439130.w101341

section w875754

variable {K : Type} [Field K] [CharZero K] {n : ℕ}

theorem v948391 (δ : Derivation ℚ K K) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    δ (x * y) / (x * y) = δ x / x + δ y / y := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem v934963 (δ : Derivation ℚ K K) {x : K} (hx : x ≠ 0) : δ x⁻¹ / x⁻¹ = -(δ x / x) := by
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem v019585 (δ : Derivation ℚ K K) {y : K} (hy : y ≠ 0) (a : ℤ) :
    δ (y ^ a) / y ^ a = a * (δ y / y) := by
  refine Int.induction_on a (by simp) (fun k ih => ?_) fun k ih => ?_
  · rw [zpow_add_one₀ hy, v948391 δ (zpow_ne_zero _ hy) hy, ih]
    push_cast
    ring
  · rw [zpow_sub_one₀ hy, v948391 δ (zpow_ne_zero _ hy) (inv_ne_zero hy), ih, v934963 δ hy]
    push_cast
    ring

variable (O : ValuationSubring K)

omit [CharZero K] in
theorem w370725 (e : Oˣ) : (((e⁻¹ : Oˣ) : O) : K) = ((e : O) : K)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← MulMemClass.coe_mul, Units.inv_mul, OneMemClass.coe_one])

omit [CharZero K] in
theorem w233496 [IsDiscreteValuationRing O] {π : O} (hπ : Irreducible π) {x : K} (hx : x ≠ 0) :
    ∃ (a : ℤ) (e : Oˣ), x = (π : K) ^ a * ((e : O) : K) := by
  rcases O.mem_or_inv_mem x with h | h
  · have h0 : (⟨x, h⟩ : O) ≠ 0 := fun h0 => hx (congrArg Subtype.val h0)
    obtain ⟨k, e, he⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h0 hπ
    have hx' : x = ((e : O) : K) * (π : K) ^ k := by simpa using congrArg Subtype.val he
    exact ⟨k, e, by rw [hx', zpow_natCast, mul_comm]⟩
  · have h0 : (⟨x⁻¹, h⟩ : O) ≠ 0 := fun h0 => inv_ne_zero hx (congrArg Subtype.val h0)
    obtain ⟨k, e, he⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h0 hπ
    have hx' : x⁻¹ = ((e : O) : K) * (π : K) ^ k := by simpa using congrArg Subtype.val he
    refine ⟨-k, e⁻¹, ?_⟩
    rw [← inv_inv x, hx', mul_inv, zpow_neg, zpow_natCast, w370725, mul_comm]

omit [CharZero K] in
theorem w956376 {M : Matrix (Fin n) (Fin n) K} {l₁ l₂ : Fin n} (h12 : l₁ ≠ l₂)
    {p : Fin n → K} {c₁ c₂ : K} (h1 : M l₁ = c₁ • p) (h2 : M l₂ = c₂ • p) : M.det = 0 := by
  by_cases hc : c₁ = 0
  · exact Matrix.det_eq_zero_of_row_eq_zero l₁ fun j => by simp [h1, hc]
  · rw [← Matrix.det_updateRow_add_smul_self M h12.symm (-(c₂ / c₁))]
    refine Matrix.det_eq_zero_of_row_eq_zero l₂ fun j => ?_
    simp only [Matrix.updateRow_self, h1, h2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring

variable (D : Fin n → Derivation ℚ K K)

theorem w038238 {u : Fin n → K} (hu : ∀ l, O.valuation (u l) = 1) :
    O.valuation (w907786 D u) = O.valuation (v511422 D u) := by
  rw [w267048, map_mul, map_inv₀, map_prod, Finset.prod_eq_one fun l _ => hu l, inv_one, mul_one]

theorem w427930 [IsDiscreteValuationRing O] {π : O} (hπ : Irreducible π) {u : Fin n → K}
    (hu : ∀ l, u l ≠ 0) :
    ∃ w : Fin n → K, (∀ l, w l ∈ O) ∧ O.valuation (π : K) * O.valuation (w907786 D u) ≤ O.valuation (v511422 D w) := by
  classical
  have w452736 : (π : K) ≠ 0 := fun h => hπ.ne_zero (Subtype.ext h)
  choose a e he using fun l => w233496 O hπ (hu l)
  let ε : Fin n → K := fun l => ((e l : O) : K)
  have hε0 : ∀ l, ε l ≠ 0 := fun l h => (e l).ne_zero (Subtype.ext h)
  have w379503 : ∀ l, O.valuation (ε l) = 1 := fun l => O.valuation_unit (e l)
  let r : Fin n → Fin n → K := fun l j => D j (ε l) / ε l
  let p : Fin n → K := fun j => D j (π : K) / π
  let c : Fin n → K := fun l => (a l : K)
  have hrows : (fun i j => D j (u i) / u i : Fin n → Fin n → K) = r + fun l => c l • p := by
    funext i j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [he i, v948391 (D j) (zpow_ne_zero _ w452736) (hε0 i), v019585 (D j) w452736]
    simp only [r, p, c]
    ring
  let w : Finset (Fin n) → Fin n → K := fun s l => if l ∈ s then ε l else π
  have hw : ∀ s l, w s l ∈ O := by
    intro s l
    by_cases h : l ∈ s
    · simp [w, h, ε]
    · simp [w, h]
  have w335262 : ∀ s, w907786 D (w s) = Matrix.det (Matrix.of (s.piecewise r fun _ => p)) := by
    intro s
    have h : (fun i j => D j (w s i) / w s i : Fin n → Fin n → K) = s.piecewise r fun _ => p := by
      funext i j
      by_cases h : i ∈ s
      · simp [w, h, r, Finset.piecewise]
      · simp [w, h, p, Finset.piecewise]
    exact congrArg (fun f => Matrix.det (Matrix.of f)) h
  have w220495 : ∀ s : Finset (Fin n), O.valuation (π : K) *
      O.valuation (Matrix.det (Matrix.of (s.piecewise r fun l => c l • p))) ≤ O.valuation (v511422 D (w s)) := by
    intro s
    by_cases h2 : ∃ l₁ l₂, l₁ ≠ l₂ ∧ l₁ ∉ s ∧ l₂ ∉ s
    · obtain ⟨l₁, l₂, h12, h1, h2'⟩ := h2
      have hr1 : Matrix.of (s.piecewise r fun l => c l • p) l₁ = c l₁ • p := by
        funext j
        simp [Finset.piecewise, h1]
      have w367731 : Matrix.of (s.piecewise r fun l => c l • p) l₂ = c l₂ • p := by
        funext j
        simp [Finset.piecewise, h2']
      rw [w956376 h12 hr1 w367731, map_zero, mul_zero]
      exact zero_le
    · push Not at h2
      by_cases hs : ∀ l, l ∈ s
      · have hM : Matrix.of (s.piecewise r fun l => c l • p) = Matrix.of fun l j => D j (ε l) / ε l := by
          ext l j
          simp [Finset.piecewise, hs l, r]
        have hws : w s = ε := by
          funext l
          simp [w, hs l]
        rw [hM, hws]
        change O.valuation (π : K) * O.valuation (w907786 D ε) ≤ _
        rw [w038238 O D w379503]
        exact mul_le_of_le_one_left' (O.valuation_le_one π)
      · push Not at hs
        obtain ⟨l₀, hl₀⟩ := hs
        have w660186 : ∀ l, l ≠ l₀ → l ∈ s := fun l hl => h2 l₀ l (Ne.symm hl) hl₀
        have hM : Matrix.of (s.piecewise r fun l => c l • p) =
            (Matrix.of (s.piecewise r fun _ => p)).updateRow l₀ (c l₀ • p) := by
          ext l j
          by_cases hl : l = l₀
          · subst hl
            simp [Finset.piecewise, hl₀]
          · simp [Finset.piecewise, w660186 l hl, Matrix.updateRow_ne hl]
        have hN : (Matrix.of (s.piecewise r fun _ => p)).updateRow l₀ p =
            Matrix.of (s.piecewise r fun _ => p) := by
          ext l j
          by_cases hl : l = l₀
          · subst hl
            simp [Finset.piecewise, hl₀]
          · simp [Matrix.updateRow_ne hl]
        rw [hM, Matrix.det_updateRow_smul, hN, ← w335262 s, w267048]
        have w728137 : ∏ l, w s l = (π : K) * ∏ l ∈ Finset.univ.erase l₀, ε l := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l₀)]
          congr 1
          · simp [w, hl₀]
          · exact Finset.prod_congr rfl fun l hl => by simp [w, w660186 l (Finset.ne_of_mem_erase hl)]
        have hv1 : O.valuation (∏ l ∈ Finset.univ.erase l₀, ε l) = 1 := by
          rw [map_prod]
          exact Finset.prod_eq_one fun l _ => w379503 l
        have hc : O.valuation (c l₀) ≤ 1 := (O.valuation_le_one_iff _).2 (intCast_mem O (a l₀))
        have w236690 : O.valuation (π : K) ≠ 0 := (Valuation.ne_zero_iff _).2 w452736
        rw [w728137, map_mul, map_mul, map_inv₀, map_mul, hv1, mul_one, mul_left_comm,
          mul_left_comm (O.valuation (π : K)), mul_inv_cancel₀ w236690, mul_one]
        exact mul_le_of_le_one_left' hc
  obtain ⟨s₀, -, hs₀⟩ := Finset.exists_max_image Finset.univ (fun s => O.valuation (v511422 D (w s)))
    Finset.univ_nonempty
  refine ⟨w s₀, hw s₀, ?_⟩
  have hsum : w907786 D u = ∑ s : Finset (Fin n), Matrix.det (Matrix.of (s.piecewise r fun l => c l • p)) := by
    rw [w907786, show (Matrix.of fun i j => D j (u i) / u i) = Matrix.of (r + fun l => c l • p) from
      congrArg Matrix.of hrows]
    exact Matrix.detRowAlternating.map_add_univ r _
  rw [← map_mul, hsum, Finset.mul_sum]
  refine Valuation.map_sum_le _ fun s _ => ?_
  rw [map_mul]
  exact (w220495 s).trans (hs₀ s (Finset.mem_univ s))

end w875754

end w439130.w101341
