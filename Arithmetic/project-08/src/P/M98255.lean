module

public import P.M49856

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField WeierstrassCurve Polynomial

section w738162

variable {K : Type} [Field K] [CharZero K]

omit [CharZero K] in
private theorem w567364 (t : K) :
    w362772 1728 t = { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -27, a₆ := -54 * t } := by
  simp [w362772]

omit [CharZero K] in
private theorem w201777 (t : K) :
    w362772 0 t = { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -27 * t, a₆ := -54 } := by
  simp [w362772]

private noncomputable def w974053 (W : WeierstrassCurve K) (u : Kˣ) :
    VariableChange K :=
  letI : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  letI : Invertible (3 : K) := invertibleOfNonzero three_ne_zero
  ⟨u, 0, 0, 0⟩ * W.toShortNF

private theorem w608668 (W : WeierstrassCurve K) (u : Kˣ) :
    w974053 W u • W =
      { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -W.c₄ / (48 * (u : K) ^ 4),
        a₆ := -W.c₆ / (864 * (u : K) ^ 6) } := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  let : Invertible (3 : K) := invertibleOfNonzero three_ne_zero
  have hs : (W.toShortNF • W).IsShortNF := W.toShortNF_spec
  have hu : W.toShortNF.u = 1 := by
    simp [toShortNF, toCharNeTwoNF, VariableChange.mul_def]
  have h4 : (W.toShortNF • W).c₄ = W.c₄ := by
    rw [variableChange_c₄, hu]; simp
  have w911673 : (W.toShortNF • W).c₆ = W.c₆ := by
    rw [variableChange_c₆, hu]; simp
  have ha4 : (W.toShortNF • W).a₄ = -W.c₄ / 48 := by
    rw [← h4, c₄_of_isShortNF]; field_simp
  have w601993 : (W.toShortNF • W).a₆ = -W.c₆ / 864 := by
    rw [← w911673, c₆_of_isShortNF]; field_simp
  have hu0 : (u : K) ≠ 0 := u.ne_zero
  rw [w974053, mul_smul]
  ext
  · simp [variableChange_a₁]
  · simp [variableChange_a₂, a₂_of_isShortNF]
  · simp [variableChange_a₃]
  · simp only [variableChange_a₄, a₁_of_isShortNF, a₂_of_isShortNF, a₃_of_isShortNF, ha4,
      Units.val_inv_eq_inv_val]
    field_simp
    ring
  · simp only [variableChange_a₆, a₁_of_isShortNF, a₂_of_isShortNF, a₃_of_isShortNF, ha4, w601993,
      Units.val_inv_eq_inv_val]
    field_simp
    ring

private theorem w159820 (W : WeierstrassCurve K) (v : K) (w573381 : v ^ 4 = W.c₄)
    (w961853 : v ≠ 0) : ∃ C : VariableChange K, C • W = w362772 1728 (W.c₆ / v ^ 6) := by
  refine ⟨w974053 W (Units.mk0 (v / 6) (by simpa using w961853)), ?_⟩
  rw [w608668, w567364, ← w573381]
  simp only [Units.val_mk0]
  congr 1 <;> field_simp <;> ring

private theorem w887731 (W : WeierstrassCurve K) (v : K) (w573381 : v ^ 6 = W.c₆)
    (w961853 : v ≠ 0) : ∃ C : VariableChange K, C • W = w362772 0 (W.c₄ / v ^ 4) := by
  refine ⟨w974053 W (Units.mk0 (v / 6) (by simpa using w961853)), ?_⟩
  rw [w608668, w201777, ← w573381]
  simp only [Units.val_mk0]
  congr 1 <;> field_simp <;> ring

end w738162

section w262670

variable {L : Type} [Field L] [NumberField L]

private theorem w431697 (w : HeightOneSpectrum (𝓞 L)) (n : ℕ) :
    w.valuation L (n : L) ≤ 1 := by
  simpa using w.valuation_le_one (K := L) (n : 𝓞 L)

private theorem w847099 (w : HeightOneSpectrum (𝓞 L)) (w911673 : w.valuation L 6 = 1) :
    w.valuation L 1728 = 1 := by
  have w558977 := w431697 w 2
  have w771970 := w431697 w 3
  have h23 : w.valuation L (2 : ℕ) * w.valuation L (3 : ℕ) = 1 := by
    rw [← map_mul, ← w911673]; norm_num
  have h2 : w.valuation L (2 : ℕ) = 1 :=
    le_antisymm w558977 (h23 ▸ mul_le_of_le_one_right' w771970)
  have h3 : w.valuation L (3 : ℕ) = 1 := by rw [h2, one_mul] at h23; exact h23
  have : (1728 : L) = (2 : ℕ) ^ 6 * (3 : ℕ) ^ 3 := by norm_num
  rw [this, map_mul, map_pow, map_pow, h2, h3, one_pow, one_pow, one_mul]

private theorem w327057 (W : WeierstrassCurve L) (w : HeightOneSpectrum (𝓞 L))
    (hΔ : W.Δ ≠ 0) (hc : W.c₄ ≠ 0) (w911673 : w.valuation L 6 = 1)
    (hj : w.valuation L (w420111 W - 1728) < 1) : w.valuation L (W.c₆ ^ 2 / W.c₄ ^ 3) < 1 := by
  have h1728 := w847099 w w911673
  have w173450 : w.valuation L (w420111 W) = 1 := by
    have : w420111 W = 1728 + (w420111 W - 1728) := by ring
    rw [this, Valuation.map_add_eq_of_lt_left _ (h1728 ▸ hj), h1728]
  have hrel : W.c₆ ^ 2 / W.c₄ ^ 3 = (w420111 W - 1728) / w420111 W := by
    have hc3 : W.c₄ ^ 3 ≠ 0 := pow_ne_zero 3 hc
    have := W.c_relation
    simp only [w420111]
    field_simp
    linear_combination this
  rw [hrel, map_div₀, w173450, div_one]
  exact hj

private theorem w664146 (W : WeierstrassCurve L) (w : HeightOneSpectrum (𝓞 L))
    (hΔ : W.Δ ≠ 0) (hc : W.c₆ ≠ 0) (w911673 : w.valuation L 6 = 1)
    (hj : w.valuation L (w420111 W) < 1) : w.valuation L (W.c₄ ^ 3 / W.c₆ ^ 2) < 1 := by
  have h1728 := w847099 w w911673
  have w173450 : w.valuation L (w420111 W - 1728) = 1 := by
    rw [Valuation.map_sub_eq_of_lt_right _ (h1728 ▸ hj), h1728]
  have hrel : W.c₄ ^ 3 / W.c₆ ^ 2 = w420111 W / (w420111 W - 1728) := by
    have := W.c_relation
    have h2 : W.c₆ ^ 2 = W.c₄ ^ 3 - 1728 * W.Δ := by linear_combination this
    have w713276 : W.c₄ ^ 3 - 1728 * W.Δ ≠ 0 := h2 ▸ pow_ne_zero 2 hc
    have hne' : W.c₄ ^ 3 / W.Δ - 1728 ≠ 0 := by
      rw [div_sub' hΔ]
      exact div_ne_zero (by simpa [mul_comm] using w713276) hΔ
    simp only [w420111]
    rw [h2, eq_div_iff hne', div_mul_eq_mul_div, div_eq_iff w713276]
    field_simp
  rw [hrel, map_div₀, w173450, div_one]
  exact hj

private theorem w071798 {x : WithZero (Multiplicative ℤ)} {n : ℕ} (hn : n ≠ 0)
    (h : x ^ n < 1) : x < 1 := by
  have := hn
  by_contra hx
  exact (not_lt.2 (one_le_pow₀ (not_lt.1 hx))) h

end w262670

section Torsion

private theorem w844610 {K A : Type} [Field K] [Field A] [Algebra K A]
    (j₀ : ℤ) : (w362772 j₀ (0 : K)).baseChange A = w362772 j₀ (0 : A) := by
  unfold w362772
  split_ifs <;> ext <;> simp [WeierstrassCurve.baseChange, map_ofNat]

private theorem w162593 {K : Type} [Field K] [CharZero K] (j₀ : ℤ) :
    (w362772 j₀ (0 : K)).Δ ≠ 0 := by
  unfold w362772
  split_ifs <;> norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

open Classical in
private theorem w427115 {K : Type} [Field K] (W : WeierstrassCurve K)
    (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) (x : K) (hx : x ^ 3 + W.a₄ * x + W.a₆ = 0)
    (hd : 3 * x ^ 2 + W.a₄ ≠ 0) :
    ∃ P : W.toAffine.Point, P.xRep 0 = x ∧ P ≠ 0 ∧ 2 • P = 0 := by
  have h : W.toAffine.Nonsingular x 0 := by
    rw [Affine.nonsingular_iff', Affine.equation_iff']
    refine ⟨by rw [h1, h2, h3]; linear_combination -hx, Or.inl ?_⟩
    rw [h1, h2]
    exact fun h => hd (by linear_combination -h)
  refine ⟨.some x 0 h, by simp, Affine.Point.some_ne_zero h, ?_⟩
  rw [two_nsmul]
  exact Affine.Point.add_of_Y_eq rfl (by simp [Affine.negY, h1, h3])

open Classical in
private theorem w173288 {K : Type} [Field K] (W : WeierstrassCurve K)
    (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) (x₁ x₂ x₃ : K)
    (hx : ∀ x ∈ [x₁, x₂, x₃], x ^ 3 + W.a₄ * x + W.a₆ = 0 ∧ 3 * x ^ 2 + W.a₄ ≠ 0)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) :
    ∃ S : Finset W.toAffine.Point, S.card = 2 ^ 2 ∧ ∀ P ∈ S, 2 • P = 0 := by
  obtain ⟨P₁, e₁, n₁, t₁⟩ := w427115 W h1 h2 h3 x₁ (hx x₁ (by simp)).1
    (hx x₁ (by simp)).2
  obtain ⟨P₂, e₂, n₂, t₂⟩ := w427115 W h1 h2 h3 x₂ (hx x₂ (by simp)).1
    (hx x₂ (by simp)).2
  obtain ⟨P₃, e₃, n₃, t₃⟩ := w427115 W h1 h2 h3 x₃ (hx x₃ (by simp)).1
    (hx x₃ (by simp)).2
  have d : ∀ {P Q : W.toAffine.Point}, P.xRep 0 ≠ Q.xRep 0 → P ≠ Q := fun h e => h (e ▸ rfl)
  have w714907 : P₁ ≠ P₂ := d (by rw [e₁, e₂]; exact h12)
  have w098115 : P₁ ≠ P₃ := d (by rw [e₁, e₃]; exact h13)
  have w431165 : P₂ ≠ P₃ := d (by rw [e₂, e₃]; exact h23)
  have m1 : P₁ ∉ ({P₂, P₃} : Finset W.toAffine.Point) := by
    intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    obtain h | h := hmem
    exacts [w714907 h, w098115 h]
  have m0 : (0 : W.toAffine.Point) ∉ ({P₁, P₂, P₃} : Finset W.toAffine.Point) := by
    intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    obtain h | h | h := hmem
    exacts [n₁ h.symm, n₂ h.symm, n₃ h.symm]
  refine ⟨{0, P₁, P₂, P₃}, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem m0, Finset.card_insert_of_notMem m1, Finset.card_pair w431165]
    norm_num
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro P (rfl | rfl | rfl | rfl)
    exacts [smul_zero 2, t₁, t₂, t₃]

open Classical in
private theorem w962687 (w703352 : w293809) {L : Type} [Field L]
    [NumberField L] (j₀ : ℤ) (p : ℕ) (hp : p.Prime) :
    ∃ S : Finset (w316265 (w362772 j₀ (0 : L))), S.card = p ^ 2 ∧
      ∀ P ∈ S, p • P = 0 := by
  rcases hp.eq_two_or_odd' with rfl | hodd
  · have hW := w844610 (K := L) (A := AlgebraicClosure L) j₀
    set W := (w362772 j₀ (0 : L)).baseChange (AlgebraicClosure L)
    have h1 : W.a₁ = 0 := by rw [hW]; unfold w362772; split_ifs <;> rfl
    have h2 : W.a₂ = 0 := by rw [hW]; unfold w362772; split_ifs <;> rfl
    have h3 : W.a₃ = 0 := by rw [hW]; unfold w362772; split_ifs <;> rfl
    by_cases hj : j₀ = 1728
    · have h4 : W.a₄ = -27 := by rw [hW]; simp [w362772, hj]
      have w911673 : W.a₆ = 0 := by rw [hW]; simp [w362772, hj]
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (27 : AlgebraicClosure L) two_pos
      have hr0 : r ≠ 0 := by rintro rfl; norm_num at hr
      refine w173288              W h1 h2 h3 0 r (-r) ?_ hr0.symm ?_ ?_
      · simp only [List.mem_cons, List.not_mem_nil, or_false, h4, w911673]
        rintro x (h | h | h) <;> rw [h]
        · norm_num
        · refine ⟨by linear_combination r * hr, ?_⟩
          rw [show 3 * r ^ 2 + -27 = (54 : AlgebraicClosure L) by linear_combination 3 * hr]
          norm_num
        · refine ⟨by linear_combination -r * hr, ?_⟩
          rw [show 3 * (-r) ^ 2 + -27 = (54 : AlgebraicClosure L) by linear_combination 3 * hr]
          norm_num
      · simpa using hr0
      · intro h
        exact hr0 (by linear_combination h / 2)
    · have h4 : W.a₄ = 0 := by rw [hW]; simp [w362772, hj]
      have w911673 : W.a₆ = -54 := by rw [hW]; simp [w362772, hj]
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (54 : AlgebraicClosure L) three_pos
      obtain ⟨ω, hω⟩ := IsAlgClosed.exists_root
        (C 1 * X ^ 2 + C 1 * X + C 1 : (AlgebraicClosure L)[X])
        (by rw [degree_quadratic one_ne_zero]; simp)
      simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_X, eval_C, one_mul] at hω
      have hr0 : r ≠ 0 := by rintro rfl; norm_num at hr
      have w038838 : ω ≠ 0 := by rintro rfl; norm_num at hω
      have w437343 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
      have w700684 : ω ≠ 1 := by rintro rfl; norm_num at hω
      have w310437 : ω ^ 2 ≠ 1 := by
        intro h
        have : ω = -2 := by linear_combination hω - h
        rw [this] at h
        norm_num at h
      have w697808 : ω ≠ ω ^ 2 := by
        intro h
        have : ω = -1 / 2 := by linear_combination (hω + h) / 2
        rw [this] at h
        norm_num at h
      refine w173288            W h1 h2 h3 r (ω * r) (ω ^ 2 * r) ?_ ?_ ?_ ?_
      · simp only [List.mem_cons, List.not_mem_nil, or_false, h4, w911673, zero_mul, add_zero]
        rintro x (h | h | h) <;> rw [h]
        · exact ⟨by linear_combination hr, by simp [hr0]⟩
        · exact ⟨by linear_combination ω ^ 3 * hr + 54 * w437343, by simp [hr0, w038838]⟩
        · exact ⟨by linear_combination ω ^ 6 * hr + 54 * (ω ^ 3 + 1) * w437343,
            by simp [hr0, w038838]⟩
      · intro h
        exact w700684 (mul_right_cancel₀ hr0 (by rw [one_mul]; exact h)).symm
      · intro h
        exact w310437 (mul_right_cancel₀ hr0 (by rw [one_mul]; exact h)).symm
      · intro h
        exact w697808 (mul_right_cancel₀ hr0 h)
  · have h3 : 3 ≤ p := by
      rcases hodd with ⟨k, rfl⟩
      have := hp.two_le
      omega
    have : Fact p.Prime := ⟨hp⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    obtain ⟨e, ⟨he, -⟩, -⟩ := w703352 L (w362772 j₀ (0 : L)) p (w162593 j₀) h3
    refine ⟨Finset.univ.image e, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ he, Finset.card_univ]
      simp [ZMod.card]
    · simp only [Finset.mem_image, Finset.mem_univ, true_and]
      rintro _ ⟨a, rfl⟩
      rw [← map_nsmul]
      convert e.map_zero
      ext i
      simp

open Classical in
private noncomputable def w445631 {K : Type} [Field K]
    {W : WeierstrassCurve K} : W.toAffine.Point → Finset K
  | 0 => ∅
  | .some x y _ => {x, y}

open Classical in
private theorem w195591 {L E : Type} [Field L] [Field E] [Algebra L E]
    (W : WeierstrassCurve L) (K : IntermediateField L E)
    (S : Finset (W.baseChange E).toAffine.Point) (p : ℕ) (hS : ∀ P ∈ S, p • P = 0)
    (hK : ∀ P ∈ S, ∀ x ∈ w445631 P, x ∈ K) :
    ∃ s : Finset (W.baseChange K).toAffine.Point, s.card = S.card ∧ ∀ P ∈ s, p • P = 0 := by
  have hpre : ∀ P ∈ S, ∃ Q : (W.baseChange K).toAffine.Point,
      Affine.Point.map (W' := W) K.val Q = P := by
    intro P hP
    rcases P with _ | ⟨x, y, h⟩
    · exact ⟨0, rfl⟩
    · have hx := hK _ hP x (by simp [w445631])
      have hy := hK _ hP y (by simp [w445631])
      exact ⟨.some (⟨x, hx⟩ : K) ⟨y, hy⟩
        ((W.toAffine.baseChange_nonsingular K.val.injective _ _).mp h), rfl⟩
  choose! g hg using hpre
  refine ⟨S.image g, Finset.card_image_of_injOn fun P hP Q hQ h => ?_, ?_⟩
  · rw [← hg P hP, ← hg Q hQ]
    exact congrArg _ h
  · simp only [Finset.mem_image]
    rintro _ ⟨P, hP, rfl⟩
    apply Affine.Point.map_injective (W' := W) K.val
    rw [map_nsmul, hg P hP, hS P hP, map_zero]

end Torsion

section w817985

private theorem w466029 {L : Type} [Field L] [NumberField L] (W : WeierstrassCurve L)
    (w : HeightOneSpectrum (𝓞 L)) (j₀ : ℤ) (hΔ : W.Δ ≠ 0) (w095346 : j₀ = 0 ∨ j₀ = 1728)
    (h4 : j₀ = 1728 → W.c₄ ≠ 0) (w911673 : j₀ = 0 → W.c₆ ≠ 0) (w626395 : w.valuation L 6 = 1)
    (w610183 : w.valuation L (w420111 W - j₀) < 1) (L' : Type) [Field L'] [NumberField L']
    [Algebra L L'] (v : L') (w085552 : j₀ = 1728 → v ^ 4 = algebraMap L L' W.c₄)
    (w851861 : j₀ = 0 → v ^ 6 = algebraMap L L' W.c₆) :
    ∃ (w' : HeightOneSpectrum (𝓞 L')) (e : ℕ) (t₀ : L') (C : VariableChange L'),
      0 < e ∧ (∀ x : L, w'.valuation L' (algebraMap L L' x) = w.valuation L x ^ e) ∧
      w'.valuation L' t₀ < 1 ∧ C • W.baseChange L' = w362772 j₀ t₀ := by
  obtain ⟨Q⟩ := Ideal.nonempty_primesOver (S := 𝓞 L') w.asIdeal
  let w' : HeightOneSpectrum (𝓞 L') :=
    ⟨Q.1, Q.2.1, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q.1⟩
  have : w'.asIdeal.LiesOver w.asIdeal := Q.2.2
  have he : 0 < w.asIdeal.ramificationIdx' w'.asIdeal :=
    Nat.pos_of_ne_zero
      (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w'.asIdeal w.ne_bot)
  have w107972 : ∀ x : L, w'.valuation L' (algebraMap L L' x) =
      w.valuation L x ^ w.asIdeal.ramificationIdx' w'.asIdeal :=
    fun x => (HeightOneSpectrum.valuation_liesOver L' w w' x).symm
  have w148024 : (W.baseChange L').c₄ = algebraMap L L' W.c₄ := map_c₄ _ _
  have w833170 : (W.baseChange L').c₆ = algebraMap L L' W.c₆ := map_c₆ _ _
  refine ⟨w', w.asIdeal.ramificationIdx' w'.asIdeal, ?_⟩
  rcases w095346 with rfl | rfl
  · have hc : W.c₆ ≠ 0 := w911673 rfl
    have w573381 := w851861 rfl
    have w961853 : v ≠ 0 := by
      rintro rfl
      rw [zero_pow (by norm_num), eq_comm, map_eq_zero] at w573381
      exact hc w573381
    obtain ⟨C, hC⟩ := w887731 (W.baseChange L') v (by rw [w573381, w833170]) w961853
    refine ⟨_, C, he, w107972, ?_, hC⟩
    apply w071798 three_ne_zero
    rw [← map_pow, show ((W.baseChange L').c₄ / v ^ 4) ^ 3 =
      algebraMap L L' (W.c₄ ^ 3 / W.c₆ ^ 2) by rw [w148024, map_div₀, map_pow, map_pow, ← w573381]; ring,
      w107972]
    exact pow_lt_one₀ zero_le (w664146 W w hΔ hc w626395 (by simpa using w610183)) he.ne'
  · have hc : W.c₄ ≠ 0 := h4 rfl
    have w573381 := w085552 rfl
    have w961853 : v ≠ 0 := by
      rintro rfl
      rw [zero_pow (by norm_num), eq_comm, map_eq_zero] at w573381
      exact hc w573381
    obtain ⟨C, hC⟩ := w159820 (W.baseChange L') v (by rw [w573381, w148024]) w961853
    refine ⟨_, C, he, w107972, ?_, hC⟩
    apply w071798 two_ne_zero
    rw [← map_pow, show ((W.baseChange L').c₆ / v ^ 6) ^ 2 =
      algebraMap L L' (W.c₆ ^ 2 / W.c₄ ^ 3) by rw [w833170, map_div₀, map_pow, map_pow, ← w573381]; ring,
      w107972]
    exact pow_lt_one₀ zero_le (w327057 W w hΔ hc w626395 (by simpa using w610183)) he.ne'

end w817985

open Classical in
theorem w306284 : w739684 := by
  intro w703352 L _ _ W w j₀ p hΔ hp w095346 h4 w911673 w626395 _ w610183
  obtain ⟨S, w279961, w567422⟩ := w962687 w703352 (L := L) j₀ p hp
  obtain ⟨v, w573381⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap L (AlgebraicClosure L) (if j₀ = 1728 then W.c₄ else W.c₆))
    (n := if j₀ = 1728 then 4 else 6) (by split_ifs <;> norm_num)
  let K := IntermediateField.adjoin L
    ((insert v (S.biUnion w445631) : Finset (AlgebraicClosure L)) : Set (AlgebraicClosure L))
  have : FiniteDimensional L K :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have : NumberField K := NumberField.of_module_finite L K
  have hdesc := w195591 (w362772 j₀ (0 : L)) K S p w567422 fun P hP x hx =>
    IntermediateField.subset_adjoin L _
      (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨P, hP, hx⟩)))
  rw [w844610] at hdesc
  obtain ⟨s, hscard, w757773⟩ := hdesc
  have w118537 : v ∈ K := IntermediateField.subset_adjoin L _ (by simp)
  have w432456 : ∀ n (c : L), v ^ n = algebraMap L (AlgebraicClosure L) c →
      (⟨v, w118537⟩ : K) ^ n = algebraMap L K c := fun n c h => by
    apply Subtype.ext
    simpa using h
  obtain ⟨w', e, t₀, C, he, w107972, ht, hC⟩ := w466029 W w j₀ hΔ w095346 h4 w911673 w626395 w610183 K
    ⟨v, w118537⟩ (fun h => w432456 4 _ (by simpa [h] using w573381))
    (fun h => w432456 6 _ (by simpa [h] using w573381))
  exact ⟨K, inferInstance, inferInstance, inferInstance, w', e, t₀, C, s, he, w107972, ht, hC,
    hscard.trans w279961, by convert w757773⟩

end w387988
