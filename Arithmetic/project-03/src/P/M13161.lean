import P.M51572

namespace w823596.w711555

open NumberField Module

section Indep
variable {M Ω ι : Type*} [Monoid M] [NormedField Ω] [IsUltrametricDist Ω]

theorem w187782 (χ : ι → M →* Ω) {R : ℝ} (hR : 1 ≤ R) (hχ : ∀ i y, ‖χ i y‖ ≤ 1)
    (hs : ∀ i j, i ≠ j → ∃ y, 1 ≤ R * ‖χ i y - χ j y‖) (n : ℕ) :
    ∀ (s : Finset ι) (a : ι → Ω) (c : ℝ), s.card = n → (∀ y, ‖∑ i ∈ s, a i * χ i y‖ < c) →
      ∀ i ∈ s, ‖a i‖ < R ^ n * c := by
  classical
  induction n with
  | zero => intro s a c h _ i hi; simp [Finset.card_eq_zero.1 h] at hi
  | succ n ih =>
    intro s a c h ha i hi
    have hc : 0 < c := (norm_nonneg _).trans_lt (ha 1)
    by_cases hj : ∃ j ∈ s, j ≠ i
    · obtain ⟨j, hj, hji⟩ := hj
      obtain ⟨y₀, hy⟩ := hs i j hji.symm
      have h1 := ih (s.erase j) (fun l => a l * (χ l y₀ - χ j y₀)) c
        (by rw [Finset.card_erase_of_mem hj, h]; rfl) (fun y => by
          rw [Finset.sum_erase _ (by simp)]
          have e : ∑ l ∈ s, a l * (χ l y₀ - χ j y₀) * χ l y =
              ∑ l ∈ s, a l * χ l (y₀ * y) - χ j y₀ * ∑ l ∈ s, a l * χ l y := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun l _ => by rw [map_mul]; ring
          rw [e]
          refine v586311 (ha _) ?_
          rw [norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hχ j y₀)).trans_lt (ha y))
        i (Finset.mem_erase.2 ⟨hji.symm, hi⟩)
      rw [norm_mul] at h1
      calc ‖a i‖ ≤ ‖a i‖ * (R * ‖χ i y₀ - χ j y₀‖) := le_mul_of_one_le_right (norm_nonneg _) hy
        _ = R * (‖a i‖ * ‖χ i y₀ - χ j y₀‖) := by ring
        _ < R * (R ^ n * c) := by gcongr
        _ = _ := by ring
    · have e : s = {i} := Finset.eq_singleton_iff_unique_mem.2
        ⟨hi, fun j h => by_contra fun h' => hj ⟨j, h, h'⟩⟩
      have := ha 1
      simp only [e, Finset.sum_singleton, map_one, mul_one] at this
      exact this.trans_le (le_mul_of_one_le_left hc.le (one_le_pow₀ hR))

theorem w601666 [Fintype ι] (χ : ι → M →* Ω) {R : ℝ} (hR : 1 ≤ R) (hχ : ∀ i y, ‖χ i y‖ ≤ 1)
    (hs : ∀ i j, i ≠ j → ∃ y, 1 ≤ R * ‖χ i y - χ j y‖) (a : ι → Ω)
    (ha : ∀ y, ‖∑ i, a i * χ i y‖ ≤ 1) (i : ι) : ‖a i‖ ≤ R ^ Fintype.card ι := by
  by_contra h
  have h0 : 0 < R ^ Fintype.card ι := by positivity
  have := w187782 χ hR hχ hs _ Finset.univ a (‖a i‖ / R ^ Fintype.card ι) rfl
    (fun y => (ha y).trans_lt ((one_lt_div h0).2 (not_le.1 h))) i (Finset.mem_univ i)
  rw [Finset.card_univ, mul_div_cancel₀ _ h0.ne'] at this
  exact lt_irrefl _ this

theorem w004440 [Fintype ι] [DecidableEq ι] (B : Matrix ι ι Ω) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i j, ‖B i j‖ ≤ c) : ‖B.det‖ ≤ c ^ Fintype.card ι := by
  rw [Matrix.det_apply]
  refine v812981 _ (by positivity) fun σ _ => ?_
  have : ‖Equiv.Perm.sign σ • ∏ i, B (σ i) i‖ = ‖∏ i, B (σ i) i‖ := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [this, norm_prod, ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => h _ _

end Indep

variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [NumberField K]

theorem w358873 (φ : 𝓞 K →+ PadicAlgCl p) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, ‖φ (RingOfIntegers.basis K i)‖ ≤ c) (y : 𝓞 K) : ‖φ y‖ ≤ c := by
  rw [← (RingOfIntegers.basis K).sum_repr y, map_sum]
  refine v812981 _ hc fun i _ => ?_
  rw [map_zsmul, zsmul_eq_mul, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (IsUltrametricDist.norm_intCast_le_one _ _)).trans (h i)

theorem w189194 {R : ℝ} (hR : 1 ≤ R)
    (hs : ∀ ι τ : K →+* PadicAlgCl p, ι ≠ τ → ∃ y : 𝓞 K, 1 ≤ R * ‖ι y - τ y‖) :
    1 ≤ R ^ (2 * finrank ℚ K ^ 2) * ‖(discr K : PadicAlgCl p)‖ := by
  classical
  have hd : Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 K)) = finrank ℚ K :=
    (finrank_eq_card_basis (integralBasis K)).symm
  let e : Free.ChooseBasisIndex ℤ (𝓞 K) ≃ (K →ₐ[ℚ] PadicAlgCl p) :=
    Fintype.equivOfCardEq (hd.trans (AlgHom.card ℚ K _).symm)
  have h1 := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ (PadicAlgCl p)
    (integralBasis K) e
  rw [← coe_discr, map_intCast] at h1
  set A := Algebra.embeddingsMatrixReindex ℚ (PadicAlgCl p) (integralBasis K) e with hA
  have h0 : A.det ≠ 0 := by
    intro h
    rw [h, zero_pow two_ne_zero, Int.cast_eq_zero] at h1
    exact discr_ne_zero K h1
  have h2 := A.mul_nonsing_inv (Ne.isUnit h0)
  let χ : Free.ChooseBasisIndex ℤ (𝓞 K) → 𝓞 K →+* PadicAlgCl p := fun j =>
    (e j : K →+* PadicAlgCl p).comp (algebraMap (𝓞 K) K)
  have h3 : ∀ j l, ‖A⁻¹ j l‖ ≤ R ^ finrank ℚ K := by
    intro j l
    rw [← hd]
    refine w601666 (fun j => (χ j : 𝓞 K →* PadicAlgCl p)) hR (fun j y => w265827 _ y)
      (fun i j hij => hs _ _ fun h => hij (e.injective (AlgHom.coe_ringHom_injective h)))
      (fun j => A⁻¹ j l) (fun y => ?_) j
    have := w358873
      (∑ j, (AddMonoidHom.mulLeft (A⁻¹ j l)).comp (χ j : 𝓞 K →+ PadicAlgCl p)) zero_le_one
      (fun i => ?_) y
    · simpa using this
    · have h4 : ∑ j, A⁻¹ j l * χ j (RingOfIntegers.basis K i) = (1 : Matrix _ _ _) i l := by
        rw [← h2, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_comm]
        congr 1
        simp [hA, χ, Algebra.embeddingsMatrixReindex]
      have h5 : ‖∑ j, A⁻¹ j l * χ j (RingOfIntegers.basis K i)‖ ≤ 1 := by
        rw [h4, Matrix.one_apply]
        split_ifs <;> simp
      simpa using h5
  have h4 := w004440 A⁻¹ (by positivity) h3
  have h5 : ‖A.det‖ * ‖A⁻¹.det‖ = 1 := by
    rw [← norm_mul, ← Matrix.det_mul, h2, Matrix.det_one, norm_one]
  rw [hd, ← pow_mul] at h4
  have w911673 : 1 ≤ R ^ (finrank ℚ K * finrank ℚ K) * ‖A.det‖ := by
    rw [← h5, mul_comm]; gcongr
  rw [h1, norm_pow, mul_comm 2, pow_mul, ← mul_pow, pow_two (finrank ℚ K)]
  exact one_le_pow₀ w911673

theorem v973109 {ι τ : K →+* PadicAlgCl p} {δ : ℝ} (h1 : δ < 1)
    (h : ∀ x : 𝓞 K, ‖ι x - τ x‖ ≤ δ) {z : K} (hz : ‖ι z‖ ≤ 1) : ‖ι z - τ z‖ ≤ δ := by
  obtain ⟨n, d, hd, e⟩ := w876982 ι hz
  have h2 : ‖τ d‖ = 1 := (w245466 (hd ▸ (h d).trans_lt h1)).trans hd
  have h3 : ‖τ z‖ ≤ 1 := by
    have := w265827 τ n
    rwa [← e, map_mul, norm_mul, h2, mul_one] at this
  have h4 : (ι z - τ z) * ι d = ι n - τ n - τ z * (ι d - τ d) := by
    rw [← e, map_mul, map_mul]; ring
  have h5 : ‖ι n - τ n - τ z * (ι d - τ d)‖ ≤ δ := v796781 (h n) (by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) h3).trans (h d))
  rwa [← h4, norm_mul, hd, mul_one] at h5

theorem w503726 {ι τ : K →+* PadicAlgCl p} {c : ℝ} (hc : c ≤ 1)
    (h : ∀ x : 𝓞 K, ‖ι x - τ x‖ < c)
    (h' : ∀ δ, 0 ≤ δ → δ < c → (∀ z, ‖ι z‖ ≤ 1 → ‖ι z - τ z‖ ≤ δ) →
      ∀ z, ‖ι z‖ ≤ 1 → ‖ι z - τ z‖ ≤ (p : ℝ)⁻¹ * δ) : ι = τ := by
  obtain ⟨i, hi⟩ := Finite.exists_max fun i =>
    ‖ι (RingOfIntegers.basis K i) - τ (RingOfIntegers.basis K i)‖
  let φ : 𝓞 K →+ PadicAlgCl p :=
    { toFun := fun x => ι x - τ x
      map_zero' := by simp
      map_add' := fun x y => by push_cast; rw [map_add, map_add]; ring }
  have h1 : ∀ x : 𝓞 K, ‖ι x - τ x‖ ≤
      ‖ι (RingOfIntegers.basis K i) - τ (RingOfIntegers.basis K i)‖ :=
    fun x => w358873 φ (norm_nonneg _) hi x
  have h0 := h (RingOfIntegers.basis K i)
  have h3 := h' _ (norm_nonneg _) h0 (fun z hz => v973109 (h0.trans_le hc) h1 hz) _
    (w265827 ι (RingOfIntegers.basis K i))
  have h4 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ w459553
  have h5 : ∀ x : 𝓞 K, ι x = τ x := fun x => by
    refine sub_eq_zero.1 (norm_le_zero_iff.1 ((h1 x).trans ?_))
    nlinarith [norm_nonneg (ι (RingOfIntegers.basis K i) - τ (RingOfIntegers.basis K i))]
  exact IsLocalization.ringHom_ext (nonZeroDivisors (𝓞 K)) (RingHom.ext h5)

theorem w212589 (hu : w334899 K p) (ι τ : K →+* PadicAlgCl p) (w713276 : ι ≠ τ) :
    ∃ y : 𝓞 K, 1 ≤ 1 * ‖ι y - τ y‖ := by
  by_contra h
  simp only [one_mul, not_exists, not_le] at h
  refine w713276 (w503726 le_rfl h fun δ h0 h1 h2 x hx => ?_)
  obtain ⟨N, -, -, hN, h3⟩ := w385787 ι
  have w462571 : ∀ i : ℕ, ‖ι x ^ i‖ ≤ 1 := fun i => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx
  have h4 : ‖ι (x ^ (N + 1) - x)‖ < 1 := by
    rw [map_sub, map_pow, show ι x ^ (N + 1) - ι x = ι x * (ι x ^ N - 1) by ring, norm_mul]
    rcases hx.eq_or_lt with h5 | h5
    · rw [h5, one_mul]; exact h3 x h5
    · exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) h5 (v796781 (w462571 N) norm_one.le)
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans w459553
  have h5 : ‖ι ((x ^ (N + 1) - x) / p)‖ ≤ 1 := by
    rw [map_div₀, norm_div, map_natCast, v919161, div_le_one (by positivity)]
    rcases eq_or_ne (x ^ (N + 1) - x) 0 with h5 | h5
    · simp [h5]
    obtain ⟨m, hm⟩ := hu ι _ h5
    rw [hm, zpow_lt_one_iff_right₀ w459553] at h4
    rw [hm, ← zpow_neg_one, zpow_le_zpow_iff_right₀ w459553]
    omega
  have w911673 := h2 _ h5
  rw [map_div₀, map_div₀, map_natCast, map_natCast, ← sub_div, norm_div, v919161,
    div_le_iff₀ (by positivity), mul_comm] at w911673
  set S := ∑ i ∈ Finset.range (N + 1), ι x ^ i * τ x ^ (N + 1 - 1 - i) with hS
  have h7 : ‖S‖ < 1 := by
    have e : S = ((N + 1 : ℕ) : PadicAlgCl p) * ι x ^ N - ∑ i ∈ Finset.range (N + 1),
        ι x ^ i * (ι (x ^ (N + 1 - 1 - i)) - τ (x ^ (N + 1 - 1 - i))) := by
      have := geom_sum₂_self (ι x) (N + 1)
      rw [Nat.add_sub_cancel] at this
      rw [← this, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        simp only [map_pow, Nat.add_sub_cancel]; ring
    rw [e]
    refine v586311 ?_ (w745503 _ one_pos fun i _ => ?_)
    · rw [norm_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (w623558.2 hN) (w462571 N)
    · rw [norm_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_right (w462571 i) (norm_nonneg _)
        ((h2 _ (by rw [map_pow]; exact w462571 _)).trans_lt h1)
  have w376869 : ‖1 - S‖ = 1 := by simpa using w245466 (a := 1) (b := 1 - S) (by simpa using h7)
  have w004267 : ι (x ^ (N + 1) - x) - τ (x ^ (N + 1) - x) = -((1 - S) * (ι x - τ x)) := by
    rw [sub_mul, hS, geom_sum₂_mul, map_sub, map_sub, map_pow, map_pow]; ring
  rwa [w004267, norm_neg, norm_mul, w376869, one_mul] at w911673

theorem w015980 {n : ℕ} (hn : n ≠ 0) :
    ‖(n : PadicAlgCl p)‖ * ((p ^ n.factorization p : ℕ) : ℝ) = 1 := by
  have h1 : ‖((n / p ^ n.factorization p : ℕ) : PadicAlgCl p)‖ = 1 :=
    le_antisymm (IsUltrametricDist.norm_natCast_le_one _ _)
      (not_lt.1 fun h => Nat.not_dvd_ordCompl hp.out hn (w623558.1 h))
  have h2 := congrArg (fun x : ℕ => ‖(x : PadicAlgCl p)‖) (Nat.ordProj_mul_ordCompl_eq_self n p)
  simp only [Nat.cast_mul, norm_mul, h1, mul_one, Nat.cast_pow, norm_pow, v919161] at h2
  rw [← h2, Nat.cast_pow, ← mul_pow, inv_mul_cancel₀ (zero_lt_one.trans w459553).ne', one_pow]

theorem w809897 {n : ℕ} (hn : n ≠ 0) : 1 ≤ ‖(n : PadicAlgCl p)‖ * n := by
  rw [← w015980 (p := p) hn]
  gcongr
  exact Nat.ordProj_le p hn

theorem w248229 [IsGalois ℚ K] (ι τ : K →+* PadicAlgCl p) (w713276 : ι ≠ τ) :
    ∃ y : 𝓞 K, 1 ≤ ((finrank ℚ K * p : ℕ) : ℝ) * ‖ι y - τ y‖ := by
  by_contra h
  set m := finrank ℚ K with hm
  have hm0 : m ≠ 0 := finrank_pos.ne'
  have hmp : m * p ≠ 0 := mul_ne_zero hm0 hp.out.ne_zero
  have w497460 : (1 : ℝ) ≤ (m * p : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero hmp
  let _ : Algebra K (PadicAlgCl p) := ι.toAlgebra
  have : IsScalarTower ℚ K (PadicAlgCl p) :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let σ : K ≃ₐ[ℚ] K := τ.toRatAlgHom.restrictNormal' K
  have hσ : ∀ z, ι (σ z) = τ z := fun z => τ.toRatAlgHom.restrictNormal_commutes K z
  have w751958 : σ ^ m = 1 := by rw [hm, ← IsGalois.card_aut_eq_finrank, pow_card_eq_one']
  refine w713276 (w503726 (c := ((m * p : ℕ) : ℝ)⁻¹) (inv_le_one_of_one_le₀ w497460)
    (fun x => ?_) fun δ h0 h1 h2 x hx => ?_)
  · rw [← one_div, lt_div_iff₀' (by positivity)]
    exact not_le.1 fun h' => h ⟨x, h'⟩
  have hδ : δ ≤ 1 := h1.le.trans (inv_le_one_of_one_le₀ w497460)
  have h3 : ∀ i : ℕ, ‖ι ((σ ^ i) x) - ι x‖ ≤ δ := by
    intro i
    induction i with
    | zero => simpa using h0
    | succ i ih =>
      have h4 : ‖ι ((σ ^ i) x)‖ ≤ 1 := by simpa using v707039 (ih.trans hδ) hx
      have h5 := v796781 ih (h2 _ h4)
      rwa [sub_sub_sub_cancel_left, ← hσ, ← AlgEquiv.mul_apply, ← pow_succ'] at h5
  set T := ∑ i ∈ Finset.range m, (σ ^ i) x with hT
  have h4 : ι T - τ T = 0 := by
    rw [hT, map_sum, map_sum, ← Finset.sum_sub_distrib]
    have := Finset.sum_range_sub' (fun i => ι ((σ ^ i) x)) m
    simp only [w751958, pow_zero, sub_self] at this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => by rw [← hσ, ← AlgEquiv.mul_apply, ← pow_succ']
  have h5 : ‖ι T - m * ι x‖ ≤ δ := by
    rw [hT, map_sum, ← nsmul_eq_mul, ← Finset.card_range m, ← Finset.sum_const,
      Finset.card_range, ← Finset.sum_sub_distrib]
    exact v812981 _ h0 fun i _ => h3 i
  have hn : 0 < ‖((m * p : ℕ) : PadicAlgCl p)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 hmp)
  have w911673 : ‖ι ((T - m * x) / (m * p : ℕ))‖ ≤ 1 := by
    rw [map_div₀, norm_div, map_natCast, div_le_one hn, map_sub, map_mul, map_natCast]
    refine h5.trans (h1.le.trans ?_)
    rw [← one_div, div_le_iff₀ (by positivity)]
    exact w809897 hmp
  have h7 := h2 _ w911673
  have w376869 : ι x - τ x = -(p * (ι ((T - m * x) / (m * p : ℕ)) - τ ((T - m * x) / (m * p : ℕ)))) := by
    have : (m : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.2 hm0
    have : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
    simp only [map_div₀, map_sub, map_mul, map_natCast, Nat.cast_mul]
    rw [sub_eq_zero.1 h4]
    field_simp
    ring
  rw [w376869, norm_neg, norm_mul, v919161]
  gcongr

end w823596.w711555
