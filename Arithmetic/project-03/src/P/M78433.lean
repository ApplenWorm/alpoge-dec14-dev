module
public import P.M23976

@[expose] public section

noncomputable section
namespace w387988.w897473.w251721
open w387988.w897473
open NumberField Module Polynomial IntermediateField w439130.V w439130.V.w618655 w351061

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

lemma w821822 (hV : w189488) {O : v566686 F K} {x z : K} (hx : x ∈ O.1)
    (hz : z ∈ O.1) : v080867 O (x * z) = v080867 O x * v080867 O z := by
  obtain ⟨φ, hφ, -, -⟩ := (hV F K).1 O
  have h := map_mul φ ⟨x, hx⟩ ⟨z, hz⟩
  rw [hφ, hφ, hφ] at h
  exact h

lemma w358510 (hV : w189488) {O : v566686 F K} {x z : K} (hx : x ∈ O.1)
    (hz : z ∈ O.1) : v080867 O (x - z) = v080867 O x - v080867 O z := by
  obtain ⟨φ, hφ, -, -⟩ := (hV F K).1 O
  have h := map_sub φ ⟨x, hx⟩ ⟨z, hz⟩
  rw [hφ, hφ, hφ] at h
  exact h

omit [NumberField F] in
lemma w701609 {t y x : K} (hx : x ∈ Algebra.adjoin F {t, y}) :
    ∃ w : F[X][X], x = w588340 t y w := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · exact ⟨C X, by simp [w588340]⟩
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨X, by simp [w588340]⟩
  | algebraMap c => exact ⟨C (C c), by simp [w588340]⟩
  | add x z _ _ hx hz =>
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hz
    exact ⟨p + q, by simp [w588340]⟩
  | mul x z _ _ hx hz =>
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hz
    exact ⟨p * q, by simp [w588340]⟩

omit [NumberField F] in
lemma w457097 (A B : F[X][X]) : ∃ d, w027929 A d ∧ w027929 B d := by
  refine ⟨A.natDegree + B.natDegree + ∑ i ∈ Finset.range (A.natDegree + 1), (A.coeff i).natDegree +
    ∑ i ∈ Finset.range (B.natDegree + 1), (B.coeff i).natDegree, ⟨by omega, fun i => ?_⟩,
    ⟨by omega, fun i => ?_⟩⟩
  · by_cases hi : i ≤ A.natDegree
    · have := Finset.single_le_sum (s := Finset.range (A.natDegree + 1))
        (f := fun i => (A.coeff i).natDegree) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (show i < A.natDegree + 1 by omega))
      omega
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  · by_cases hi : i ≤ B.natDegree
    · have := Finset.single_le_sum (s := Finset.range (B.natDegree + 1))
        (f := fun i => (B.coeff i).natDegree) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (show i < B.natDegree + 1 by omega))
      omega
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp

omit [NumberField F] in
lemma w595519 {t y : K} {D : Derivation F K K} (hD : D t = 1)
    (w : F[X][X]) : ∃ w' : F[X][X],
      D (w588340 t y w) = w588340 t y w' + w588340 t y (derivative w) * D y := by
  induction w using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨p', hp'⟩ := hp
    obtain ⟨q', hq'⟩ := hq
    refine ⟨p' + q', ?_⟩
    simp only [w588340, eval₂_add, map_add] at hp' hq' ⊢
    rw [hp', hq']
    ring
  | monomial n c =>
    refine ⟨monomial n (derivative c), ?_⟩
    simp only [w588340, eval₂_monomial, derivative_monomial, Derivation.leibniz,
      Derivation.leibniz_pow, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Derivation.map_aeval, hD,
      smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast, mul_one]
    ring

omit [NumberField F] in
lemma w208805 (a b : F) (w : F[X][X]) (hw : w.evalEval a b = 0) :
    ∃ w₁ w₂ : F[X][X], w = C (X - C a) * w₁ + (X - C (C b)) * w₂ ∧
      w₂.evalEval a b = (derivative w).evalEval a b := by
  set w354588 := w.map (evalRingHom a) with hwa
  have h1 : C (X - C a) ∣ w - w354588.map C := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    simp only [coeff_sub, coeff_map, hwa, coe_evalRingHom]
    exact X_sub_C_dvd_sub_C_eval
  obtain ⟨w₁, hw₁⟩ := h1
  have hb : w354588.eval b = 0 := by
    rw [← hw, hwa, eval_map, evalEval, ← coe_evalRingHom, eval, Polynomial.hom_eval₂]
    simp
  obtain ⟨w₂, hw₂⟩ : X - C b ∣ w354588 := by rw [dvd_iff_isRoot]; exact hb
  have w428092 : w354588.map C = (X - C (C b)) * w₂.map C := by
    rw [hw₂, Polynomial.map_mul]
    simp
  have hw' : w = C (X - C a) * w₁ + (X - C (C b)) * w₂.map C := by
    rw [← w428092, ← hw₁]
    ring
  refine ⟨w₁, w₂.map C, hw', ?_⟩
  conv_rhs => rw [hw']
  simp [evalEval, derivative_mul]

lemma w167115 (hV : w189488) {P : F[X][X]} {t y : K}
    (hM : w887255 P t y) {O : v566686 F K} (w686547 : t ∈ O.1) (w598112 : y ∈ O.1)
    (hs : v080867 O (w588340 t y (derivative P)) ≠ 0) (k : ℕ) :
    ∀ w : F[X][X], ∀ o ∈ O.1, w588340 t y w = (t - algebraMap F K (v080867 O t)) ^ k * o →
      ∃ u v : F[X][X], v080867 O (w588340 t y v) ≠ 0 ∧
        w588340 t y w * w588340 t y v = (t - algebraMap F K (v080867 O t)) ^ k * w588340 t y u := by
  set a := v080867 O t with ha
  set b := v080867 O y with hb
  have hcst : ∀ c : F, algebraMap F K c ∈ O.1 := O.2.1
  have w993450 : t - algebraMap F K a ∈ O.1 := sub_mem w686547 (hcst a)
  have w551961 : t - algebraMap F K a ≠ 0 := by
    intro h
    apply hM.transcendental
    rw [sub_eq_zero.1 h]
    exact isAlgebraic_algebraMap a
  have w509497 : v080867 O (t - algebraMap F K a) = 0 := by
    rw [w358510 hV w686547 (hcst a), ((hV F K).1 O).choose_spec.2.1 a, ha, sub_self]
  have w000881 : ∀ w : F[X][X], w588340 t y w ∈ O.1 ∧
      v080867 O (w588340 t y w) = w.evalEval a b := fun w => w966050 hV w686547 w598112 w
  have hP0 : w588340 t y P = 0 := hM.root
  obtain ⟨p₁, p₂, hP, hp₂⟩ := w208805 a b P (by
    rw [← (w000881 P).2, hP0]
    obtain ⟨φ, hφ, -, -⟩ := (hV F K).1 O
    have := hφ 0
    rw [map_zero] at this
    exact this.symm)
  have w492689 : v080867 O (w588340 t y p₂) ≠ 0 := by
    rw [(w000881 p₂).2, hp₂, ← (w000881 (derivative P)).2]
    exact hs
  have w239979 : w588340 t y P = (t - algebraMap F K a) * w588340 t y p₁ +
      (y - algebraMap F K b) * w588340 t y p₂ := by
    conv_lhs => rw [hP]
    simp [w588340]
  induction k with
  | zero =>
    intro w o _ _
    refine ⟨w, 1, ?_, by simp [w588340]⟩
    rw [(w000881 1).2]
    simp
  | succ k ih =>
    intro w o ho hw
    have hwv : w.evalEval a b = 0 := by
      rw [← (w000881 w).2, hw, w821822 hV (pow_mem w993450 _) ho, pow_succ,
        w821822 hV (pow_mem w993450 _) w993450, w509497]
      simp
    obtain ⟨w₁, w₂, hw', -⟩ := w208805 a b w hwv
    have w959934 : w588340 t y w = (t - algebraMap F K a) * w588340 t y w₁ +
        (y - algebraMap F K b) * w588340 t y w₂ := by
      conv_lhs => rw [hw']
      simp [w588340]
    have key : (t - algebraMap F K a) * w588340 t y (w₁ * p₂ - w₂ * p₁) =
        (t - algebraMap F K a) * ((t - algebraMap F K a) ^ k * (o * w588340 t y p₂)) := by
      have e1 : w588340 t y (w₁ * p₂ - w₂ * p₁) = w588340 t y w₁ * w588340 t y p₂ -
          w588340 t y w₂ * w588340 t y p₁ := by simp [w588340]
      rw [e1]
      linear_combination (-(w588340 t y p₂)) * w959934 + (w588340 t y w₂) * w239979 -
        (w588340 t y w₂) * hP0 + (w588340 t y p₂) * hw
    obtain ⟨u, v, w573381, huv⟩ := ih (w₁ * p₂ - w₂ * p₁) (o * w588340 t y p₂)
      (mul_mem ho (w000881 p₂).1) (mul_left_cancel₀ w551961 key)
    refine ⟨u, p₂ * v, ?_, ?_⟩
    · have e2 : w588340 t y (p₂ * v) = w588340 t y p₂ * w588340 t y v := by simp [w588340]
      rw [e2, w821822 hV (w000881 p₂).1 (w000881 v).1]
      exact mul_ne_zero w492689 w573381
    · have e2 : w588340 t y (p₂ * v) = w588340 t y p₂ * w588340 t y v := by simp [w588340]
      have e1 : w588340 t y (w₁ * p₂ - w₂ * p₁) = w588340 t y w₁ * w588340 t y p₂ -
          w588340 t y w₂ * w588340 t y p₁ := by simp [w588340]
      rw [e2, pow_succ]
      rw [e1] at huv
      linear_combination (w588340 t y p₂ * w588340 t y v) * w959934 -
        (w588340 t y w₂ * w588340 t y v) * w239979 + (w588340 t y w₂ * w588340 t y v) * hP0 +
        (t - algebraMap F K a) * huv

lemma w638132 (hV : w189488) {P : F[X][X]} {t y : K} (hM : w887255 P t y)
    {D : Derivation F K K} (hD : D t = 1) {O : v566686 F K} (w686547 : t ∈ O.1) (w598112 : y ∈ O.1)
    (hs : v080867 O (w588340 t y (derivative P)) ≠ 0) : ∀ f ∈ O.1, D f ∈ O.1 := by
  intro f hf
  set a := v080867 O t with ha
  have hcst : ∀ c : F, algebraMap F K c ∈ O.1 := O.2.1
  have w000881 : ∀ w : F[X][X], w588340 t y w ∈ O.1 ∧
      v080867 O (w588340 t y w) = w.evalEval a (v080867 O y) := fun w => w966050 hV w686547 w598112 w
  have w551961 : t - algebraMap F K a ≠ 0 := by
    intro h
    apply hM.transcendental
    rw [sub_eq_zero.1 h]
    exact isAlgebraic_algebraMap a
  have w215061 : D y ∈ O.1 := by
    obtain ⟨P', hP'⟩ := w595519 (y := y) hD P
    have hP0 : w588340 t y P = 0 := hM.root
    rw [hP0, map_zero] at hP'
    have hinv := (w323794 hV (w000881 (derivative P)).1 hs).1
    have w713276 : w588340 t y (derivative P) ≠ 0 := by
      intro h0
      apply hs
      rw [h0]
      obtain ⟨φ, hφ, -, -⟩ := (hV F K).1 O
      have := hφ 0
      rw [map_zero] at this
      exact this.symm
    have : D y = -(w588340 t y P') * (w588340 t y (derivative P))⁻¹ := by
      field_simp
      linear_combination -hP'
    rw [this]
    exact mul_mem (neg_mem (w000881 P').1) hinv
  have w755036 : ∀ w : F[X][X], D (w588340 t y w) ∈ O.1 := by
    intro w
    obtain ⟨w', hw'⟩ := w595519 (y := y) hD w
    rw [hw']
    exact add_mem (w000881 w').1 (mul_mem (w000881 _).1 w215061)
  have w741467 : f ∈ F⟮t, y⟯ := by rw [hM.adjoin_eq]; trivial
  obtain ⟨r, hr, s, hs', rfl⟩ := (IntermediateField.mem_adjoin_iff_div).1 w741467
  obtain ⟨u₀, rfl⟩ := w701609 hr
  obtain ⟨v₀, rfl⟩ := w701609 hs'
  by_cases hv₀ : w588340 t y v₀ = 0
  · rw [hv₀, div_zero, map_zero]
    exact zero_mem _
  obtain ⟨d, w513159, w624778⟩ := w457097 P v₀
  obtain ⟨V, R, hR, -, w741127⟩ := w890746 hM w513159 w624778 hv₀
  obtain ⟨R₁, hR₁, w392499⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd R hR a
  have w184387 : R₁.eval a ≠ 0 := by
    intro h
    exact w392499 (dvd_iff_isRoot.2 h)
  set m := R.rootMultiplicity a
  set f := w588340 t y u₀ / w588340 t y v₀ with w388461
  have hfR : w588340 t y (u₀ * V) =
      (t - algebraMap F K a) ^ m * (f * aeval t R₁) := by
    have e : w588340 t y (u₀ * V) = w588340 t y u₀ * w588340 t y V := by simp [w588340]
    have e2 : aeval t R = (t - algebraMap F K a) ^ m * aeval t R₁ := by
      conv_lhs => rw [hR₁]
      simp
    rw [e, w388461]
    field_simp
    linear_combination (w588340 t y u₀) * w741127 + (w588340 t y u₀) * e2
  have w107174 : aeval t R₁ ∈ O.1 := by
    have := (w000881 (C R₁)).1
    simpa [w588340] using this
  obtain ⟨u, v, w573381, huv⟩ := w167115 hV hM w686547 w598112 hs m (u₀ * V)
    (f * aeval t R₁) (mul_mem hf w107174) hfR
  set q := w588340 t y (C R₁ * v) with hq
  have w221290 : q = aeval t R₁ * w588340 t y v := by rw [hq]; simp [w588340]
  have hqv : v080867 O q ≠ 0 := by
    rw [(w000881 _).2]
    simp only [evalEval, eval_mul, eval_C]
    rw [← evalEval, ← (w000881 v).2]
    exact mul_ne_zero w184387 w573381
  have hfq : f * q = w588340 t y u := by
    rw [hfR] at huv
    rw [w221290]
    apply mul_left_cancel₀ (pow_ne_zero m w551961)
    linear_combination huv
  have w781514 := (w323794 hV (w000881 _).1 hqv).1
  have w190203 : q ≠ 0 := by
    intro h0
    apply hqv
    rw [h0]
    obtain ⟨φ, hφ, -, -⟩ := (hV F K).1 O
    have := hφ 0
    rw [map_zero] at this
    exact this.symm
  have hDf : D f = (D (w588340 t y u) - f * D q) * q⁻¹ := by
    have h1 := congrArg D hfq
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
    field_simp
    linear_combination h1
  rw [hDf]
  exact mul_mem (sub_mem (w755036 u) (mul_mem hf (w755036 _))) w781514

end w387988.w897473.w251721
