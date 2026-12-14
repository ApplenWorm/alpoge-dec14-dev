import P.M85346

noncomputable section

namespace w439130.w057554

open Classical w439130.w469703 Polynomial IntermediateField Module

namespace w247296

theorem w392076 (γ : Γ) (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (w553964 γ, -w875373 γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp only [w553964, w875373, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe,
    neg_neg]
  rfl

theorem w159508 (a b : ℤ) :
    ((Multiplicative.ofAdd (toLex ((0 : ℝ), a)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ≤
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), b)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ↔ a ≤ b := by
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  simp

theorem w295601 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : w875373 (γ * δ) = w875373 γ + w875373 δ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hδ
  rw [← WithZero.coe_mul]
  simp only [w875373, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
  change -(ofLex (Multiplicative.toAdd a + Multiplicative.toAdd b)).2 = _
  simp only [ofLex_add, Prod.snd_add]
  ring

theorem w291038 : w875373 (1 : Γ) = 0 := by
  simp only [w875373, one_ne_zero, ↓reduceDIte]
  rfl

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem w541077 {u : Valuation F Γ} (hu : w877358 K u) {g : F} (hg : g ≠ 0) :
    u g = ((Multiplicative.ofAdd (toLex ((0 : ℝ), -w875373 (u g))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  have h := w392076 (u g) ((Valuation.ne_zero_iff u).mpr hg)
  rwa [hu.1 g] at h

theorem w931963 {u : Valuation F Γ} (hu : w877358 K u) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    u g ≤ u h ↔ w875373 (u h) ≤ w875373 (u g) := by
  have e1 := w541077 hu hg
  have e2 := w541077 hu hh
  constructor
  · intro h1
    rw [e1, e2, w159508] at h1
    omega
  · intro h1
    rw [e1, e2, w159508]
    omega

theorem w137283 {u : Valuation F Γ} (hu : w877358 K u) {c : K} (hc : c ≠ 0) :
    u (algebraMap K F c) = 1 := by
  have h0 : algebraMap K F c ≠ 0 := (_root_.map_ne_zero _).mpr hc
  rw [w541077 hu h0, hu.2 c]
  rfl

theorem w384338 {u : Valuation F Γ} (hu : w877358 K u) (c : K) : u (algebraMap K F c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [w137283 hu hc]

theorem w086619 {u : Valuation F Γ} (hu : w877358 K u) {g : F} (hg : g ≠ 0) :
    u g < 1 ↔ 0 < w875373 (u g) := by
  have h2 : u 1 ≤ u g ↔ w875373 (u g) ≤ w875373 (u 1) := w931963 hu one_ne_zero hg
  rw [map_one, w291038] at h2
  rw [← not_le, h2]
  omega

theorem w018514 {u : Valuation F Γ} {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w875373 (u (g * h)) = w875373 (u g) + w875373 (u h) := by
  rw [map_mul, w295601 ((Valuation.ne_zero_iff u).mpr hg) ((Valuation.ne_zero_iff u).mpr hh)]

end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def lam {x : F} (hx : Transcendental K x) : RatFunc K →ₐ[K] F :=
  RatFunc.liftAlgHom (aeval x) (fun P hP => mem_nonZeroDivisors_of_ne_zero (by
    intro h0
    exact nonZeroDivisors.ne_zero hP
      ((transcendental_iff_injective.mp hx) (by rw [h0, map_zero]))))

theorem w039000 {x : F} (hx : Transcendental K x) : Function.Injective (lam hx) :=
  RatFunc.liftAlgHom_injective _ (transcendental_iff_injective.mp hx)

theorem w545814 {x : F} (hx : Transcendental K x) (P : K[X]) :
    lam hx (algebraMap K[X] (RatFunc K) P) = aeval x P := by
  have h := RatFunc.liftAlgHom_apply_div (K := K) (aeval x)
    (fun P hP => mem_nonZeroDivisors_of_ne_zero (by
      intro h0
      exact nonZeroDivisors.ne_zero hP
        ((transcendental_iff_injective.mp hx) (by rw [h0, map_zero])))) P 1
  simp only [map_one, div_one] at h
  exact h

theorem w527490 {x : F} (hx : Transcendental K x) : lam hx RatFunc.X = x := by
  rw [← RatFunc.algebraMap_X, w545814, aeval_X]

theorem w099354 {x : F} (hx : Transcendental K x) (c : K) :
    lam hx (RatFunc.C c) = algebraMap K F c := by
  rw [← RatFunc.algebraMap_eq_C]
  exact AlgHom.commutes _ _

theorem w172392 {x : F} (hx : Transcendental K x) (r : RatFunc K) :
    lam hx r = aeval x r.num / aeval x r.denom := by
  conv_lhs => rw [← RatFunc.num_div_denom r]
  rw [map_div₀, w545814, w545814]

theorem w994483 {x : F} (hx : Transcendental K x) {P : K[X]} (hP : P ≠ 0) : aeval x P ≠ 0 := by
  intro h0
  exact hP ((transcendental_iff_injective.mp hx) (by rw [h0, map_zero]))

theorem w194972 (P Q W : K[X]) (hQ : Q ≠ 0) (hW : W.natDegree ≤ 1) :
    P ^ 2 + W * P * Q - X ^ 3 * Q ^ 2 ≠ 0 := by
  intro h
  have hR : (X ^ 3 * Q ^ 2 : K[X]).natDegree = 3 + 2 * Q.natDegree := by
    rw [natDegree_mul (by simp) (pow_ne_zero _ hQ), natDegree_X_pow, natDegree_pow]
  have hL : P ^ 2 + W * P * Q = X ^ 3 * Q ^ 2 := by linear_combination h
  have h2 : (P ^ 2).natDegree = 2 * P.natDegree := by rw [natDegree_pow]
  have h3 : (W * P * Q).natDegree ≤ 1 + P.natDegree + Q.natDegree := by
    calc (W * P * Q).natDegree ≤ (W * P).natDegree + Q.natDegree := natDegree_mul_le
      _ ≤ W.natDegree + P.natDegree + Q.natDegree := by
          have := natDegree_mul_le (p := W) (q := P); omega
      _ ≤ _ := by omega
  rcases lt_or_ge (W * P * Q).natDegree (P ^ 2).natDegree with hlt | w112245
  · have := natDegree_add_eq_left_of_natDegree_lt hlt
    rw [hL, hR, h2] at this
    omega
  · have := natDegree_add_le (P ^ 2) (W * P * Q)
    rw [hL, hR, max_eq_right w112245] at this
    omega

variable {D : Derivation K F F} {α : K} {x y : F}

theorem w270874 (hd : w624042 D α x y) (r : RatFunc K) : lam hd.free r ≠ y := by
  intro hr
  have h1 : r ^ 2 + (algebraMap K (RatFunc K) α * RatFunc.X + 1) * r - RatFunc.X ^ 3 = 0 := by
    apply w039000 hd.free
    simp only [map_sub, map_add, map_mul, map_pow, map_one, map_zero, AlgHom.commutes, w527490, hr]
    linear_combination hd.eq
  have hQ : r.denom ≠ 0 := r.denom_ne_zero
  have hQ' : algebraMap K[X] (RatFunc K) r.denom ≠ 0 := by
    simpa using hQ
  apply w194972 r.num r.denom (C α * X + 1) hQ (by compute_degree)
  apply (IsFractionRing.injective K[X] (RatFunc K))
  rw [← RatFunc.num_div_denom r] at h1
  field_simp at h1
  simp only [map_sub, map_add, map_mul, map_pow, map_one, map_zero, RatFunc.algebraMap_C,
    RatFunc.algebraMap_X]
  simp only [RatFunc.algebraMap_eq_C] at h1 ⊢
  linear_combination h1

theorem v255836 (hd : w624042 D α x y) (a b : RatFunc K)
    (h : lam hd.free a + lam hd.free b * y = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst hb
    simp only [map_zero, zero_mul, add_zero] at h
    exact ⟨(map_eq_zero_iff _ (w039000 hd.free)).mp h, rfl⟩
  · exfalso
    apply w270874 hd (-a / b)
    have hb' : lam hd.free b ≠ 0 := (map_ne_zero_iff _ (w039000 hd.free)).mpr hb
    rw [map_div₀, map_neg]
    field_simp
    linear_combination -h

theorem w506093 [CharZero K] (hd : w624042 D α x y) : 2 * y + algebraMap K F α * x + 1 ≠ 0 := by
  intro h
  have := (v255836 hd (algebraMap K (RatFunc K) α * RatFunc.X + 1) 2
    (by simp only [map_add, map_mul, AlgHom.commutes, w527490, map_one, map_ofNat]
        linear_combination h)).2
  exact two_ne_zero this

theorem w157196 [CharZero K] (hd : w624042 D α x y) : D y = 3 * x ^ 2 - algebraMap K F α * y := by
  have h := congrArg D hd.eq
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_algebraMap,
    smul_eq_mul, nsmul_eq_mul, hd.field] at h
  apply mul_left_cancel₀ (w506093 hd)
  push_cast at h
  linear_combination h
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable {D : Derivation K F F} {α : K} {x y : F}

theorem v814383 (hd : w624042 D α x y) (g : F) :
    ∃ a b : RatFunc K, g = lam hd.free a + lam hd.free b * y := by
  have hW : lam hd.free (algebraMap K (RatFunc K) α * RatFunc.X + 1) =
      algebraMap K F α * x + 1 := by simp [w527490, w099354]
  let S : Subalgebra K F :=
    { carrier := {g | ∃ a b : RatFunc K, g = lam hd.free a + lam hd.free b * y}
      mul_mem' := by
        rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
        refine ⟨a * c + b * d * RatFunc.X ^ 3,
          a * d + b * c - b * d * (algebraMap K (RatFunc K) α * RatFunc.X + 1), ?_⟩
        simp only [map_add, map_mul, map_sub, map_pow, w527490, hW]
        linear_combination (lam hd.free b * lam hd.free d) * hd.eq
      add_mem' := by
        rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
        exact ⟨a + c, b + d, by simp only [map_add]; ring⟩
      algebraMap_mem' := fun c => ⟨algebraMap K (RatFunc K) c, 0, by simp [w099354]⟩ }
  have hinv : ∀ g ∈ S, g⁻¹ ∈ S := by
    rintro _ ⟨a, b, rfl⟩
    by_cases h0 : lam hd.free a + lam hd.free b * y = 0
    · rw [h0, inv_zero]
      exact ⟨0, 0, by simp⟩
    have hc : lam hd.free (a - b * (algebraMap K (RatFunc K) α * RatFunc.X + 1)) +
        lam hd.free (-b) * y ≠ 0 := by
      intro h1
      obtain ⟨h2, h3⟩ := v255836 hd _ _ h1
      have hb : b = 0 := neg_eq_zero.mp h3
      rw [hb, zero_mul, sub_zero] at h2
      apply h0
      rw [h2, hb]
      simp
    have hN : lam hd.free (a ^ 2 - a * b * (algebraMap K (RatFunc K) α * RatFunc.X + 1) -
        b ^ 2 * RatFunc.X ^ 3) = (lam hd.free a + lam hd.free b * y) *
        (lam hd.free (a - b * (algebraMap K (RatFunc K) α * RatFunc.X + 1)) +
          lam hd.free (-b) * y) := by
      simp only [map_sub, map_mul, map_pow, map_neg, w527490, hW]
      linear_combination (lam hd.free b) ^ 2 * hd.eq
    refine ⟨(a - b * (algebraMap K (RatFunc K) α * RatFunc.X + 1)) /
        (a ^ 2 - a * b * (algebraMap K (RatFunc K) α * RatFunc.X + 1) - b ^ 2 * RatFunc.X ^ 3),
      -b / (a ^ 2 - a * b * (algebraMap K (RatFunc K) α * RatFunc.X + 1) - b ^ 2 * RatFunc.X ^ 3),
      ?_⟩
    rw [map_div₀, map_div₀, hN, div_mul_eq_mul_div, ← add_div]
    field_simp
    rw [eq_comm, div_self]
    rwa [mul_comm y]
  have hle : K⟮x, y⟯ ≤ S.toIntermediateField hinv := by
    rw [adjoin_le_iff]
    intro z hz
    rcases hz with rfl | rfl
    · exact ⟨RatFunc.X, 0, by simp [w527490]⟩
    · exact ⟨0, 1, by simp⟩
  have hg : g ∈ K⟮x, y⟯ := by rw [hd.gen]; trivial
  obtain ⟨a, b, h⟩ := hle hg
  exact ⟨a, b, h⟩

def w293067 (r : RatFunc K) : RatFunc K :=
  (algebraMap K[X] (RatFunc K) (derivative r.num) * algebraMap K[X] (RatFunc K) r.denom -
    algebraMap K[X] (RatFunc K) r.num * algebraMap K[X] (RatFunc K) (derivative r.denom)) /
    algebraMap K[X] (RatFunc K) r.denom ^ 2

theorem w755351 {x : F} (hx : Transcendental K x) (D : Derivation K F F) (r : RatFunc K) :
    D (lam hx r) = lam hx (w293067 r) * D x := by
  have hQ : aeval x r.denom ≠ 0 := w994483 hx r.denom_ne_zero
  rw [w172392, Derivation.leibniz_div, Derivation.map_aeval, Derivation.map_aeval]
  simp only [w293067, map_div₀, map_sub, map_mul, map_pow, w545814, smul_eq_mul]
  field_simp

theorem w219772 [CharZero K] (r : RatFunc K) (h : w293067 r = 0) :
    ∃ c : K, r = algebraMap K (RatFunc K) c := by
  have hQ : algebraMap K[X] (RatFunc K) r.denom ≠ 0 := by simpa using r.denom_ne_zero
  have h1 : derivative r.num * r.denom - r.num * derivative r.denom = 0 := by
    apply RatFunc.algebraMap_injective K
    rw [w293067, div_eq_zero_iff] at h
    rcases h with h | h
    · simpa [map_sub, map_mul] using h
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h) hQ
  have h2 : r.denom ∣ derivative r.denom * r.num :=
    ⟨derivative r.num, by linear_combination -h1⟩
  have h3 : r.denom ∣ derivative r.denom :=
    (RatFunc.isCoprime_num_denom r).symm.dvd_of_dvd_mul_right h2
  have h4 : derivative r.denom = 0 := Polynomial.dvd_derivative_iff.mp h3
  have h5 : derivative r.num = 0 := by
    rw [h4, mul_zero, sub_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_right r.denom_ne_zero
  have w911673 := Polynomial.derivative_eq_zero.mp h5
  have h7 := Polynomial.derivative_eq_zero.mp h4
  have w376869 : r.denom = 1 := (Polynomial.Monic.natDegree_eq_zero (RatFunc.monic_denom r)).mp h7
  refine ⟨r.num.coeff 0, ?_⟩
  conv_lhs => rw [← RatFunc.num_div_denom r]
  rw [w376869, eq_C_of_natDegree_eq_zero w911673, map_one, div_one, RatFunc.algebraMap_C,
    RatFunc.algebraMap_eq_C, coeff_C_zero]
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable {D : Derivation K F F} {α : K} {x y : F}

theorem w273437 (P Q f : K[X]) (c : K) (hQ : Q ≠ 0) (hf : f.natDegree = 3)
    (h : P ^ 2 * f = C c * Q ^ 2) : P = 0 := by
  by_contra hP
  have w029106 : f ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hf
    omega
  have hL : (P ^ 2 * f).natDegree = 2 * P.natDegree + 3 := by
    rw [natDegree_mul (pow_ne_zero _ hP) w029106, natDegree_pow, hf]
  by_cases hc : c = 0
  · rw [hc, C_0, zero_mul] at h
    exact mul_ne_zero (pow_ne_zero _ hP) w029106 h
  · have hR : (C c * Q ^ 2).natDegree = 2 * Q.natDegree := by
      rw [natDegree_C_mul hc, natDegree_pow]
    rw [h, hR] at hL
    omega

theorem w171513 : w293067 (0 : RatFunc K) = 0 := by simp [w293067]

theorem w786194 [CharZero K] (hd : w624042 D α x y) (g : F) (hg : D g = 0) :
    ∃ c : K, g = algebraMap K F c := by
  obtain ⟨a, b, rfl⟩ := v814383 hd g
  have hW : lam hd.free (algebraMap K (RatFunc K) α * RatFunc.X + 1) =
      algebraMap K F α * x + 1 := by simp [w527490, w099354]
  have he := w506093 hd
  have key : lam hd.free (w293067 a * (algebraMap K (RatFunc K) α * RatFunc.X + 1) +
      2 * RatFunc.X ^ 3 * w293067 b + 3 * RatFunc.X ^ 2 * b) +
      lam hd.free (2 * w293067 a - (algebraMap K (RatFunc K) α * RatFunc.X + 1) * w293067 b -
        algebraMap K (RatFunc K) α * b) * y = 0 := by
    rw [← hg]
    simp only [map_add, Derivation.leibniz, smul_eq_mul, w755351 hd.free D, hd.field, w157196 hd,
      map_mul, map_sub, map_pow, map_ofNat, w527490, hW, AlgHom.commutes]
    linear_combination (-2 * lam hd.free (w293067 b)) * hd.eq
  obtain ⟨w456038, w475049⟩ := v255836 hd _ _ key
  have K1 := congrArg (lam hd.free) w456038
  have K2 := congrArg (lam hd.free) w475049
  simp only [map_add, map_mul, map_sub, map_pow, map_ofNat, w527490, hW, AlgHom.commutes,
    map_zero] at K1 K2
  have h4 : D (4 : F) = 0 := by
    have := D.map_algebraMap (4 : K)
    rwa [map_ofNat] at this
  have hD0 : D (lam hd.free (b ^ 2 * ((algebraMap K (RatFunc K) α * RatFunc.X + 1) ^ 2 +
      4 * RatFunc.X ^ 3))) = 0 := by
    simp only [map_mul, map_pow, map_add, map_ofNat, hW, w527490]
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_mul, smul_eq_mul,
      nsmul_eq_mul, w755351 hd.free D, hd.field, Derivation.map_algebraMap, map_ofNat,
      Derivation.map_one_eq_zero, h4]
    push_cast
    linear_combination (4 * (2 * y + algebraMap K F α * x + 1) * lam hd.free b) * K1 -
      (2 * (2 * y + algebraMap K F α * x + 1) * lam hd.free b * (algebraMap K F α * x + 1)) * K2
  rw [w755351 hd.free D, hd.field] at hD0
  have hr := (map_eq_zero_iff _ (w039000 hd.free)).mp ((mul_eq_zero.mp hD0).resolve_right he)
  obtain ⟨c, hc⟩ := w219772 _ hr
  have hb : b = 0 := by
    have hQ' : algebraMap K[X] (RatFunc K) b.denom ≠ 0 := by simpa using b.denom_ne_zero
    have w724196 : b.num ^ 2 * ((C α * X + 1) ^ 2 + 4 * X ^ 3) = C c * b.denom ^ 2 := by
      apply RatFunc.algebraMap_injective K
      rw [← RatFunc.num_div_denom b] at hc
      field_simp at hc
      simp only [map_add, map_mul, map_pow, map_one, map_ofNat, RatFunc.algebraMap_C,
        RatFunc.algebraMap_X]
      simp only [RatFunc.algebraMap_eq_C] at hc
      linear_combination hc
    have := w273437 _ _ _ c b.denom_ne_zero (by compute_degree!) w724196
    exact RatFunc.num_eq_zero_iff.mp this
  subst hb
  have ha : w293067 a = 0 := by
    have : (2 : RatFunc K) * w293067 a = 0 := by
      simp only [w171513, mul_zero, sub_zero] at w475049
      linear_combination w475049
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  obtain ⟨c, rfl⟩ := w219772 a ha
  exact ⟨c, by simp [w099354]⟩
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem w750255 {u : Valuation F Γ} (hu : w877358 K u) {p q : F} (hp : u p ≤ 1) (hq : u q ≤ 1) :
    ∀ a ∈ Algebra.adjoin K {p, q}, u a ≤ 1 := by
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem z hz => rcases hz with rfl | rfl <;> assumption
  | algebraMap c => exact w384338 hu c
  | add a b _ _ ha hb => exact (u.map_add a b).trans (max_le ha hb)
  | mul a b _ _ ha hb => rw [map_mul]; exact mul_le_one' ha hb

theorem w523319 (D : Derivation K F F) {p q : F} (hp : D p ∈ Algebra.adjoin K {p, q})
    (hq : D q ∈ Algebra.adjoin K {p, q}) :
    ∀ a ∈ Algebra.adjoin K {p, q}, D a ∈ Algebra.adjoin K {p, q} := by
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem z hz => rcases hz with rfl | rfl <;> assumption
  | algebraMap c => rw [D.map_algebraMap]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b ha' hb' ha hb =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem ha' hb) (mul_mem hb' ha)

theorem w174988 {p q : F} (p0 q0 : K) :
    ∀ a ∈ Algebra.adjoin K {p, q}, ∃ c : K, ∃ A ∈ Algebra.adjoin K {p, q},
      ∃ B ∈ Algebra.adjoin K {p, q},
      a = algebraMap K F c + (p - algebraMap K F p0) * A + (q - algebraMap K F q0) * B := by
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with rfl | rfl
    · exact ⟨p0, 1, one_mem _, 0, zero_mem _, by ring⟩
    · exact ⟨q0, 0, zero_mem _, 1, one_mem _, by ring⟩
  | algebraMap c => exact ⟨c, 0, zero_mem _, 0, zero_mem _, by ring⟩
  | add a b _ _ ha hb =>
    obtain ⟨c, A, hA, B, hB, rfl⟩ := ha
    obtain ⟨c', A', hA', B', hB', rfl⟩ := hb
    exact ⟨c + c', A + A', add_mem hA hA', B + B', add_mem hB hB', by rw [map_add]; ring⟩
  | mul a b _ hb' ha hb =>
    obtain ⟨c, A, hA, B, hB, rfl⟩ := ha
    obtain ⟨c', A', hA', B', hB', rfl⟩ := hb
    refine ⟨c * c', A * (algebraMap K F c' + (p - algebraMap K F p0) * A' +
        (q - algebraMap K F q0) * B') + algebraMap K F c * A',
      add_mem (mul_mem hA hb') (mul_mem (Subalgebra.algebraMap_mem _ c) hA'),
      B * (algebraMap K F c' + (p - algebraMap K F p0) * A' + (q - algebraMap K F q0) * B') +
        algebraMap K F c * B',
      add_mem (mul_mem hB hb') (mul_mem (Subalgebra.algebraMap_mem _ c) hB'), ?_⟩
    rw [map_mul]
    ring

theorem w465083 {a b : Γ} (ha : a < 1) (hb : b ≤ 1) : a * b < 1 :=
  lt_of_le_of_lt (mul_le_of_le_one_right' hb) ha

theorem w125587 {u : Valuation F Γ} (hu : w877358 K u) {p : F} {p0 : K}
    (h : u (p - algebraMap K F p0) ≤ 1) : u p ≤ 1 := by
  have e : p = (p - algebraMap K F p0) + algebraMap K F p0 := by ring
  rw [e]
  exact (u.map_add _ _).trans (max_le h (w384338 hu p0))
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem w667821 {u : Valuation F Γ} (hu : w877358 K u) (D : Derivation K F F) {p q π : F}
    {p0 q0 : K} (w618899 : u (p - algebraMap K F p0) < 1) (w329053 : u (q - algebraMap K F q0) < 1)
    (w452736 : π ≠ 0) (hπ : u π < 1) {S1 T1 w649985 w074002 : F}
    (hS1 : S1 ∈ Algebra.adjoin K {p, q}) (w857782 : T1 ∈ Algebra.adjoin K {p, q})
    (hS2 : w649985 ∈ Algebra.adjoin K {p, q}) (w944431 : w074002 ∈ Algebra.adjoin K {p, q})
    (hu1 : u S1 = 1) (hu2 : u w649985 = 1)
    (h1 : (p - algebraMap K F p0) * S1 = π * T1) (h2 : (q - algebraMap K F q0) * w649985 = π * w074002)
    (w762077 : ∀ g, ∃ a ∈ Algebra.adjoin K {p, q}, ∃ b ∈ Algebra.adjoin K {p, q}, g = a / b)
    (w238492 : D p ∈ Algebra.adjoin K {p, q}) (w221092 : D q ∈ Algebra.adjoin K {p, q}) :
    ∀ g, u g ≤ 1 → u (D g) ≤ 1 := by
  have hle := w750255 hu (w125587 hu w618899.le) (w125587 hu w329053.le)
  have hm : ∀ a ∈ Algebra.adjoin K {p, q}, u a < 1 →
      ∃ a' ∈ Algebra.adjoin K {p, q}, ∃ s ∈ Algebra.adjoin K {p, q}, u s = 1 ∧ a * s = π * a' := by
    intro a ha hlt
    obtain ⟨c, A, hA, B, hB, rfl⟩ := w174988 p0 q0 a ha
    have hc : c = 0 := by
      by_contra hc
      have w220781 : u ((p - algebraMap K F p0) * A + (q - algebraMap K F q0) * B) < 1 := by
        apply lt_of_le_of_lt (u.map_add _ _)
        apply max_lt
        · rw [map_mul]; exact w465083 w618899 (hle A hA)
        · rw [map_mul]; exact w465083 w329053 (hle B hB)
      have w005232 : u (algebraMap K F c) < 1 := by
        have e : algebraMap K F c = (algebraMap K F c + (p - algebraMap K F p0) * A +
            (q - algebraMap K F q0) * B) - ((p - algebraMap K F p0) * A +
            (q - algebraMap K F q0) * B) := by ring
        rw [e]
        exact lt_of_le_of_lt (u.map_sub _ _) (max_lt hlt w220781)
      rw [w137283 hu hc] at w005232
      exact lt_irrefl _ w005232
    subst hc
    refine ⟨T1 * A * w649985 + w074002 * B * S1,
      add_mem (mul_mem (mul_mem w857782 hA) hS2) (mul_mem (mul_mem w944431 hB) hS1),
      S1 * w649985, mul_mem hS1 hS2, by rw [map_mul, hu1, hu2, one_mul], ?_⟩
    rw [map_zero, zero_add]
    linear_combination (A * w649985) * h1 + (B * S1) * h2
  have w088828 : ∀ b ∈ Algebra.adjoin K {p, q}, b ≠ 0 → 0 ≤ w875373 (u b) := fun b hb w055743 => by
    have h := (w931963 hu w055743 one_ne_zero).mp (by rw [map_one]; exact hle b hb)
    rwa [map_one, w291038] at h
  have w959148 : 0 < w875373 (u π) := (w086619 hu w452736).mp hπ
  have hdesc : ∀ n : ℕ, ∀ a ∈ Algebra.adjoin K {p, q}, ∀ b ∈ Algebra.adjoin K {p, q}, b ≠ 0 →
      w875373 (u b) ≤ n → u (a / b) ≤ 1 →
      ∃ a' ∈ Algebra.adjoin K {p, q}, ∃ s ∈ Algebra.adjoin K {p, q}, u s = 1 ∧ a / b = a' / s := by
    intro n
    induction n with
    | zero =>
      intro a ha b hb w055743 hn _
      refine ⟨a, ha, b, hb, ?_, rfl⟩
      apply le_antisymm (hle b hb)
      have := (w931963 hu one_ne_zero w055743).mpr (by rw [map_one, w291038]; omega)
      rwa [map_one] at this
    | succ n ih =>
      intro a ha b hb w055743 hn hab
      by_cases hb1 : u b = 1
      · exact ⟨a, ha, b, hb, hb1, rfl⟩
      have w780458 : u b < 1 := lt_of_le_of_ne (hle b hb) hb1
      obtain ⟨b', hb', s, hs, hus, hbs⟩ := hm b hb w780458
      have hs0 : s ≠ 0 := by
        intro h; rw [h, map_zero] at hus; exact zero_ne_one hus
      have w878976 : b' ≠ 0 := by
        intro h; rw [h, mul_zero] at hbs; exact mul_ne_zero w055743 hs0 hbs
      by_cases ha0 : a = 0
      · exact ⟨0, zero_mem _, 1, one_mem _, by rw [map_one], by rw [ha0, zero_div, zero_div]⟩
      have halt : u a < 1 := by
        have e : u a = u (a / b) * u b := by rw [← map_mul, div_mul_cancel₀ _ w055743]
        rw [e, mul_comm]
        exact w465083 w780458 hab
      obtain ⟨a', ha', s', hs', w799783, w994966⟩ := hm a ha halt
      have w782775 : s' ≠ 0 := by
        intro h; rw [h, map_zero] at w799783; exact zero_ne_one w799783
      have heq : a / b = (a' * s) / (s' * b') := by
        rw [div_eq_div_iff w055743 (mul_ne_zero w782775 w878976)]
        apply mul_left_cancel₀ w452736
        linear_combination (π * b') * w994966 - (π * a') * hbs
      have w738012 : w875373 (u b) = w875373 (u π) + w875373 (u b') := by
        have := congrArg (fun z => w875373 (u z)) hbs
        rw [w018514 w055743 hs0, w018514 w452736 w878976, hus, w291038, add_zero] at this
        exact this
      rw [heq]
      refine ih (a' * s) (mul_mem ha' hs) (s' * b') (mul_mem hs' hb') (mul_ne_zero w782775 w878976)
        ?_ (heq ▸ hab)
      rw [w018514 w782775 w878976, w799783, w291038, zero_add]
      omega
  intro g hg
  obtain ⟨a, ha, b, hb, rfl⟩ := w762077 g
  by_cases w055743 : b = 0
  · rw [w055743, div_zero, map_zero, map_zero]
    exact zero_le
  obtain ⟨a', ha', s, hs, hus, he⟩ :=
    hdesc (w875373 (u b)).toNat a ha b hb w055743 (by have := w088828 b hb w055743; omega) hg
  have hs0 : s ≠ 0 := by
    intro h; rw [h, map_zero] at hus; exact zero_ne_one hus
  rw [he, Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_mul]
  have hinv : u (s⁻¹ ^ 2) = 1 := by rw [map_pow, map_inv₀, hus, inv_one, one_pow]
  rw [hinv, one_mul]
  refine (u.map_sub _ _).trans (max_le ?_ ?_)
  · rw [map_mul]; exact mul_le_one' (hle s hs) (hle _ (w523319 D w238492 w221092 a' ha'))
  · rw [map_mul]; exact mul_le_one' (hle a' ha') (hle _ (w523319 D w238492 w221092 s hs))
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem w712834 {u : Valuation F Γ} (hu : w877358 K u) {g : F} (hg : g ≠ 0) :
    1 < u g ↔ w875373 (u g) < 0 := by
  have h2 : u g ≤ u 1 ↔ w875373 (u 1) ≤ w875373 (u g) := w931963 hu hg one_ne_zero
  rw [map_one, w291038] at h2
  rw [← not_le, h2]
  omega

theorem w681133 {u : Valuation F Γ} (hu : w877358 K u) {g : F} (h : u (g * g) ≤ u g) : u g ≤ 1 := by
  by_cases hg : g = 0
  · simp [hg]
  have h1 := (w931963 hu (mul_ne_zero hg hg) hg).mp h
  rw [w018514 hg hg] at h1
  have h2 := (w931963 hu hg one_ne_zero).mpr (by rw [map_one, w291038]; omega)
  rwa [map_one] at h2

theorem w025711 {u : Valuation F Γ} (hu : w877358 K u) {g : F} (h : u (g * g * g) ≤ u g) :
    u g ≤ 1 := by
  by_cases hg : g = 0
  · simp [hg]
  have h1 := (w931963 hu (mul_ne_zero (mul_ne_zero hg hg) hg) hg).mp h
  rw [w018514 (mul_ne_zero hg hg) hg, w018514 hg hg] at h1
  have h2 := (w931963 hu hg one_ne_zero).mpr (by rw [map_one, w291038]; omega)
  rwa [map_one] at h2

variable {D : Derivation K F F} {α : K} {x y : F}

theorem w901653 {α x0 w253539 : K} (hα : α ^ 3 ≠ 27) (h0 : w253539 ^ 2 + α * x0 * w253539 + w253539 = x0 ^ 3)
    (h1 : 2 * w253539 + α * x0 + 1 = 0) : 3 * x0 ^ 2 - α * w253539 ≠ 0 := by
  intro h2
  have hx3 : x0 ^ 3 = -w253539 ^ 2 := by linear_combination w253539 * h1 - h0
  have hy : w253539 * (w253539 - 1) = 0 := by linear_combination -(x0 * h2) - w253539 * h1 + 3 * hx3
  rcases mul_eq_zero.mp hy with hy | hy
  · subst hy
    have : x0 = 0 := by
      have : x0 ^ 3 = 0 := by linear_combination hx3
      exact pow_eq_zero_iff (by norm_num) |>.mp this
    subst this
    norm_num at h1
  · have hy1 : w253539 = 1 := by linear_combination hy
    subst hy1
    apply hα
    have hax : α * x0 = -3 :=     by linear_combination h1
    have : (α * x0) ^ 3 = α ^     3 * x0 ^ 3 := by ring
    rw [hax, hx3] at this
    linear_combination this

theorem w414030 {u : Valuation F Γ} (hu : w877358 K u) (hd : w624042 D α x y) (hx : u x ≤ 1) :
    u y ≤ 1 := by
  by_contra hy
  push Not at hy
  apply absurd _ (not_le.mpr hy)
  apply w681133 hu
  have e : y * y = x ^ 3 - (algebraMap K F α * x + 1) * y := by linear_combination hd.eq
  rw [e]
  refine (u.map_sub _ _).trans (max_le ?_ ?_)
  · rw [map_pow]; exact (pow_le_one' hx 3).trans hy.le
  · rw [map_mul]
    apply mul_le_of_le_one_left'
    refine (u.map_add _ _).trans (max_le ?_ (by rw [map_one]))
    rw [map_mul]; exact mul_le_one' (w384338 hu α) hx

theorem w480295 {u : Valuation F Γ} (hu : w877358 K u) (hd : w624042 D α x y) (hx : 1 < u x) :
    1 < u y := by
  by_contra hy
  push Not at hy
  apply absurd _ (not_le.mpr hx)
  apply w025711 hu
  have e : x * x * x = y * y + (algebraMap K F α * x + 1) * y := by linear_combination -hd.eq
  rw [e]
  refine (u.map_add _ _).trans (max_le ?_ ?_)
  · rw [map_mul]; exact (mul_le_one' hy hy).trans hx.le
  · rw [map_mul]
    refine (mul_le_of_le_one_right' hy).trans ?_
    refine (u.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul]; exact mul_le_of_le_one_left' (w384338 hu α)
    · rw [map_one]; exact hx.le
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable {D : Derivation K F F} {α : K} {x y : F}

theorem w885599 {u : Valuation F Γ} (hu : w877358 K u) (hd : w624042 D α x y) (hx : 1 < u x) :
    u (y⁻¹) < 1 ∧ u (x * y⁻¹) < 1 := by
  have hy := w480295 hu hd hx
  have hy0 : y ≠ 0 := by
    rintro rfl; rw [map_zero] at hy; exact absurd hy (not_lt.mpr zero_le)
  have hx0 : x ≠ 0 := by
    rintro rfl; rw [map_zero] at hx; exact absurd hx (not_lt.mpr zero_le)
  have hs0 : y⁻¹ ≠ 0 := inv_ne_zero hy0
  have w954706 : 0 < w875373 (u y⁻¹) := by
    have h1 := w018514 (u := u) hs0 hy0
    rw [inv_mul_cancel₀ hy0, map_one, w291038] at h1
    have := (w712834 hu hy0).mp hy
    omega
  have hs : u y⁻¹ < 1 := (w086619 hu hs0).mpr w954706
  refine ⟨hs, ?_⟩
  have w846707 : x * y⁻¹ ≠ 0 := mul_ne_zero hx0 hs0
  by_contra ht
  push Not at ht
  have w639853 : w875373 (u (x * y⁻¹)) ≤ 0 := by
    have := (w931963 hu one_ne_zero w846707).mp (by rwa [map_one])
    rwa [map_one, w291038] at this
  have e : x * y⁻¹ * (x * y⁻¹) * x = 1 + algebraMap K F α * (x * y⁻¹) + y⁻¹ := by
    field_simp
    linear_combination -hd.eq
  have hle : u (x * y⁻¹ * (x * y⁻¹) * x) ≤ u (x * y⁻¹) := by
    rw [e]
    refine (u.map_add _ _).trans (max_le ((u.map_add _ _).trans (max_le (by rwa [map_one]) ?_))
      (hs.le.trans ht))
    rw [map_mul]
    exact mul_le_of_le_one_left' (w384338 hu α)
  have h1 := (w931963 hu (mul_ne_zero (mul_ne_zero w846707 w846707) hx0) w846707).mp hle
  rw [w018514 (mul_ne_zero w846707 w846707) hx0, w018514 w846707 w846707] at h1
  have := (w712834 hu hx0).mp hx
  omega

theorem w968242 [IsAlgClosed K] {u : Valuation F Γ} (hu : w877358 K u) {x : F} (hx1 : u x ≤ 1)
    (hx : ∀ c : K, ¬ u (x - algebraMap K F c) < 1) :
    ∀ n : ℕ, ∀ P : K[X], P.natDegree ≤ n → P ≠ 0 → u (aeval x P) = 1 := by
  have w745081 : ∀ c : K, u (x - algebraMap K F c) = 1 := fun c =>
    le_antisymm ((u.map_sub _ _).trans (max_le hx1 (w384338 hu c))) (not_lt.mp (hx c))
  intro n
  induction n with
  | zero =>
    intro P hP hP0
    rw [eq_C_of_natDegree_le_zero hP, aeval_C]
    apply w137283 hu
    intro h0
    apply hP0
    rw [eq_C_of_natDegree_le_zero hP, h0, C_0]
  | succ n ih =>
    intro P hP hP0
    by_cases hd : P.natDegree = 0
    · exact ih P (by omega) hP0
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P
      (by rw [degree_eq_natDegree hP0]; exact_mod_cast hd)
    have w022361 := mul_divByMonic_eq_iff_isRoot.mpr hr
    have w307765 : P /ₘ (X - C r) ≠ 0 := by
      intro h; rw [h, mul_zero] at w022361; exact hP0 w022361.symm
    have w308868 : (P /ₘ (X - C r)).natDegree ≤ n := by
      rw [natDegree_divByMonic _ (monic_X_sub_C r), natDegree_X_sub_C]; omega
    rw [← w022361, map_mul, map_mul, ih _ w308868 w307765, map_sub, aeval_X, aeval_C, w745081, mul_one]

theorem w273411 [IsAlgClosed K] {u : Valuation F Γ} (hu : w877358 K u) (hd : w624042 D α x y)
    (hx1 : u x ≤ 1) (hx : ∀ c : K, ¬ u (x - algebraMap K F c) < 1) (g : F) : u g ≤ 1 := by
  have w605702 : ∀ r : RatFunc K, u (lam hd.free r) ≤ 1 := by
    intro r
    by_cases hr : r = 0
    · simp [hr]
    rw [w172392, map_div₀, w968242 hu hx1 hx _ _ le_rfl (mt RatFunc.num_eq_zero_iff.mp hr),
      w968242 hu hx1 hx _ _ le_rfl r.denom_ne_zero, div_one]
  obtain ⟨a, b, rfl⟩ := v814383 hd g
  refine (u.map_add _ _).trans (max_le (w605702 a) ?_)
  rw [map_mul]
  exact mul_le_one' (w605702 b) (w414030 hu hd hx1)

theorem w471479 [IsAlgClosed K] {u : Valuation F Γ} (hu : w877358 K u) (hd : w624042 D α x y)
    {x0 : K} (hx0 : u (x - algebraMap K F x0) < 1) :
    ∃ w253539 : K, w253539 ^ 2 + α * x0 * w253539 + w253539 = x0 ^ 3 ∧ u (y - algebraMap K F w253539) < 1 := by
  have hx1 : u x ≤ 1 := w125587 hu hx0.le
  have hy1 : u y ≤ 1 := w414030 hu hd hx1
  have w795580 : (X ^ 2 + C (α * x0 + 1) * X - C (x0 ^ 3) : K[X]).degree = 2 := by
    compute_degree!
  obtain ⟨w223984, w690084⟩ := IsAlgClosed.exists_root
    (X ^ 2 + C (α * x0 + 1) * X - C (x0 ^ 3) : K[X]) (by rw [w795580]; norm_num)
  have h1 : w223984 ^ 2 + α * x0 * w223984 + w223984 = x0 ^ 3 := by
    simp only [IsRoot, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C] at w690084
    linear_combination w690084
  have h2 : (-(α * x0 + 1) - w223984) ^ 2 + α * x0 * (-(α * x0 + 1) - w223984) + (-(α * x0 + 1) - w223984) =
      x0 ^ 3 := by linear_combination h1
  have hxm : x ∈ Algebra.adjoin K {x, y} := Algebra.subset_adjoin (by simp)
  have w895458 : y ∈ Algebra.adjoin K {x, y} := Algebra.subset_adjoin (by simp)
  have hc : ∀ c : K, algebraMap K F c ∈ Algebra.adjoin K {x, y} :=
    fun c => Subalgebra.algebraMap_mem _ c
  have hle := w750255 hu hx1 hy1
  have w728137 : (y - algebraMap K F w223984) * (y - algebraMap K F (-(α * x0 + 1) - w223984)) =
      (x - algebraMap K F x0) * (x ^ 2 + x * algebraMap K F x0 + algebraMap K F x0 ^ 2 -
        algebraMap K F α * y) := by
    have H1 := congrArg (algebraMap K F) h1
    simp only [map_add, map_mul, map_pow, map_sub, map_neg, map_one] at H1 ⊢
    linear_combination hd.eq - H1
  have w740289 : u ((y - algebraMap K F w223984) * (y - algebraMap K F (-(α * x0 + 1) - w223984))) < 1 := by
    rw [w728137, map_mul]
    exact w465083 hx0 (hle _ (sub_mem (add_mem (add_mem (pow_mem hxm 2)
      (mul_mem hxm (hc x0))) (pow_mem (hc x0) 2)) (mul_mem (hc α) w895458)))
  by_cases hlt : u (y - algebraMap K F w223984) < 1
  · exact ⟨w223984, h1, hlt⟩
  · refine ⟨_, h2, ?_⟩
    have heq : u (y - algebraMap K F w223984) = 1 :=
      le_antisymm (hle _ (sub_mem w895458 (hc w223984))) (not_lt.mp hlt)
    rw [map_mul, heq, one_mul] at w740289
    exact w740289
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable {D : Derivation K F F} {α : K} {x y : F}

theorem w320796 {u : Valuation F Γ} (hu : w877358 K u) {c : K} (hc : c ≠ 0) {h : F}
    (hh : u h < 1) : u (algebraMap K F c + h) = 1 := by
  rw [u.map_add_eq_of_lt_left (by rwa [w137283 hu hc]), w137283 hu hc]

theorem w596575 [CharZero K] (hα : α ^ 3 ≠ 27) {u : Valuation F Γ} (hu : w877358 K u)
    (hd : w624042 D α x y) {x0 w253539 : K} (h0 : w253539 ^ 2 + α * x0 * w253539 + w253539 = x0 ^ 3)
    (hx0 : u (x - algebraMap K F x0) < 1) (hy0 : u (y - algebraMap K F w253539) < 1) :
    ∀ g, u g ≤ 1 → u (D g) ≤ 1 := by
  have hxm : x ∈ Algebra.adjoin K {x, y} := Algebra.subset_adjoin (by simp)
  have w895458 : y ∈ Algebra.adjoin K {x, y} := Algebra.subset_adjoin (by simp)
  have hc : ∀ c : K, algebraMap K F c ∈ Algebra.adjoin K {x, y} :=
    fun c => Subalgebra.algebraMap_mem _ c
  have H0 := congrArg (algebraMap K F) h0
  simp only [map_add, map_mul, map_pow] at H0
  have w762077 : ∀ g, ∃ a ∈ Algebra.adjoin K {x, y}, ∃ b ∈ Algebra.adjoin K {x, y}, g = a / b := by
    intro g
    have hg : g ∈ K⟮x, y⟯ := by rw [hd.gen]; trivial
    exact mem_adjoin_iff_div.mp hg
  have w252782 : D x ∈ Algebra.adjoin K {x, y} := by
    rw [hd.field]
    exact add_mem (add_mem (mul_mem (by simpa using hc 2) w895458) (mul_mem (hc α) hxm)) (one_mem _)
  have w215061 : D y ∈ Algebra.adjoin K {x, y} := by
    rw [w157196 hd]
    exact sub_mem (mul_mem (by simpa using hc 3) (pow_mem hxm 2)) (mul_mem (hc α) w895458)
  have w961844 : x - algebraMap K F x0 ≠ 0 := by
    intro h
    apply w994483 hd.free (X_sub_C_ne_zero x0)
    simpa using h
  have w049452 : y - algebraMap K F w253539 ≠ 0 := by
    intro h
    apply w270874 hd (RatFunc.C w253539)
    rw [w099354]
    linear_combination -h
  have hAB : (y - algebraMap K F w253539) * (y + algebraMap K F w253539 + algebraMap K F α * x + 1) =
      (x - algebraMap K F x0) * (x ^ 2 + x * algebraMap K F x0 + algebraMap K F x0 ^ 2 -
        algebraMap K F α * algebraMap K F w253539) := by
    linear_combination hd.eq - H0
  have w106705 : y + algebraMap K F w253539 + algebraMap K F α * x + 1 ∈ Algebra.adjoin K {x, y} :=
    add_mem (add_mem (add_mem w895458 (hc w253539)) (mul_mem (hc α) hxm)) (one_mem _)
  have w536209 : x ^ 2 + x * algebraMap K F x0 + algebraMap K F x0 ^ 2 -
      algebraMap K F α * algebraMap K F w253539 ∈ Algebra.adjoin K {x, y} :=
    sub_mem (add_mem (add_mem (pow_mem hxm 2) (mul_mem hxm (hc x0))) (pow_mem (hc x0) 2))
      (mul_mem (hc α) (hc w253539))
  have hle := w750255 hu (w125587 hu hx0.le) (w125587 hu hy0.le)
  by_cases he : 2 * w253539 + α * x0 + 1 = 0
  · have hB1 : u (x ^ 2 + x * algebraMap K F x0 + algebraMap K F x0 ^ 2 -
        algebraMap K F α * algebraMap K F w253539) = 1 := by
      have e : x ^ 2 + x * algebraMap K F x0 + algebraMap K F x0 ^ 2 -
          algebraMap K F α * algebraMap K F w253539 = algebraMap K F (3 * x0 ^ 2 - α * w253539) +
          (x - algebraMap K F x0) * (x + 2 * algebraMap K F x0) := by
        simp only [map_sub, map_mul, map_pow, map_ofNat]; ring
      rw [e]
      refine w320796 hu (w901653 hα h0 he) ?_
      rw [map_mul]
      exact w465083 hx0 (hle _ (add_mem hxm (mul_mem (by simpa using hc 2) (hc x0))))
    exact w667821 hu D hx0 hy0 w049452 hy0 w536209 w106705 (one_mem _) (one_mem _) hB1 (map_one u)
      hAB.symm (by ring) w762077 w252782 w215061
  · have hA1 : u (y + algebraMap K F w253539 + algebraMap K F α * x + 1) = 1 := by
      have e : y + algebraMap K F w253539 + algebraMap K F α * x + 1 =
          algebraMap K F (2 * w253539 + α * x0 + 1) + ((y - algebraMap K F w253539) +
          algebraMap K F α * (x - algebraMap K F x0)) := by
        simp only [map_add, map_mul, map_one, map_ofNat]; ring
      rw [e]
      refine w320796 hu he ((u.map_add _ _).trans_lt (max_lt hy0 ?_))
      rw [map_mul, mul_comm]
      exact w465083 hx0 (w384338 hu α)
    exact w667821 hu D hx0 hy0 w961844 hx0 (one_mem _) (one_mem _) w106705 w536209 (map_one u) hA1
      (by ring) hAB w762077 w252782 w215061
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable {D : Derivation K F F} {α : K} {x y : F}

theorem w569351 [CharZero K] {u : Valuation F Γ} (hu : w877358 K u) (hd : w624042 D α x y)
    (hx : 1 < u x) : ∀ g, u g ≤ 1 → u (D g) ≤ 1 := by
  obtain ⟨hs, ht⟩ := w885599 hu hd hx
  have hy0 : y ≠ 0 := by
    have hy := w480295 hu hd hx
    rintro rfl; rw [map_zero] at hy; exact absurd hy (not_lt.mpr zero_le)
  have hx0 : x ≠ 0 := by
    rintro rfl; rw [map_zero] at hx; exact absurd hx (not_lt.mpr zero_le)
  have hs0 : y⁻¹ ≠ 0 := inv_ne_zero hy0
  have w846707 : x * y⁻¹ ≠ 0 := mul_ne_zero hx0 hs0
  have htm : x * y⁻¹ ∈ Algebra.adjoin K {x * y⁻¹, y⁻¹} := Algebra.subset_adjoin (by simp)
  have w387345 : y⁻¹ ∈ Algebra.adjoin K {x * y⁻¹, y⁻¹} := Algebra.subset_adjoin (by simp)
  have hc : ∀ c : K, algebraMap K F c ∈ Algebra.adjoin K {x * y⁻¹, y⁻¹} :=
    fun c => Subalgebra.algebraMap_mem _ c
  have w857491 : ∀ a ∈ Algebra.adjoin K {x, y}, ∃ n : ℕ,
      a * y⁻¹ ^ n ∈ Algebra.adjoin K {x * y⁻¹, y⁻¹} := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem z hz =>
      rcases hz with rfl | rfl
      · exact ⟨1, by rw [pow_one]; exact htm⟩
      · exact ⟨1, by rw [pow_one, mul_inv_cancel₀ hy0]; exact one_mem _⟩
    | algebraMap c => exact ⟨0, by rw [pow_zero, mul_one]; exact hc c⟩
    | add a b _ _ ha hb =>
      obtain ⟨n, hn⟩ := ha
      obtain ⟨m, hm⟩ := hb
      refine ⟨n + m, ?_⟩
      have e : (a + b) * y⁻¹ ^ (n + m) = a * y⁻¹ ^ n * y⁻¹ ^ m + b * y⁻¹ ^ m * y⁻¹ ^ n := by ring
      rw [e]
      exact add_mem (mul_mem hn (pow_mem w387345 m)) (mul_mem hm (pow_mem w387345 n))
    | mul a b _ _ ha hb =>
      obtain ⟨n, hn⟩ := ha
      obtain ⟨m, hm⟩ := hb
      refine ⟨n + m, ?_⟩
      have e : a * b * y⁻¹ ^ (n + m) = a * y⁻¹ ^ n * (b * y⁻¹ ^ m) := by ring
      rw [e]
      exact mul_mem hn hm
  have w762077 : ∀ g, ∃ a ∈ Algebra.adjoin K {x * y⁻¹, y⁻¹},
      ∃ b ∈ Algebra.adjoin K {x * y⁻¹, y⁻¹}, g = a / b := by
    intro g
    have hg : g ∈ K⟮x, y⟯ := by rw [hd.gen]; trivial
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_adjoin_iff_div.mp hg
    obtain ⟨n, hn⟩ := w857491 a ha
    obtain ⟨m, hm⟩ := w857491 b hb
    refine ⟨a * y⁻¹ ^ n * y⁻¹ ^ m, mul_mem hn (pow_mem w387345 m),
      b * y⁻¹ ^ m * y⁻¹ ^ n, mul_mem hm (pow_mem w387345 n), ?_⟩
    field_simp
  have hDs : D y⁻¹ = -3 * (x * y⁻¹) ^ 2 + algebraMap K F α * y⁻¹ := by
    rw [Derivation.leibniz_inv, w157196 hd, smul_eq_mul]
    field_simp
    ring
  have w378312 : D (x * y⁻¹) = -1 - algebraMap K F α * (x * y⁻¹) - 2 * y⁻¹ := by
    rw [Derivation.leibniz, hDs, hd.field, smul_eq_mul, smul_eq_mul]
    field_simp
    linear_combination 3 * hd.eq
  have w265249 : D (x * y⁻¹) ∈ Algebra.adjoin K {x * y⁻¹, y⁻¹} := by
    rw [w378312]
    exact sub_mem (sub_mem (neg_mem (one_mem _)) (mul_mem (hc α) htm))
      (mul_mem (by simpa using hc 2) w387345)
  have w223482 : D y⁻¹ ∈ Algebra.adjoin K {x * y⁻¹, y⁻¹} := by
    rw [hDs]
    exact add_mem (mul_mem (by simpa using hc (-3)) (pow_mem htm 2)) (mul_mem (hc α) w387345)
  have hS : u (1 + algebraMap K F α * (x * y⁻¹) + y⁻¹) = 1 := by
    rw [add_assoc]
    apply u.map_one_add_of_lt
    refine (u.map_add _ _).trans_lt (max_lt ?_ hs)
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (w384338 hu α)) ht
  have h2 : (y⁻¹ - algebraMap K F 0) * (1 + algebraMap K F α * (x * y⁻¹) + y⁻¹) =
      x * y⁻¹ * (x * y⁻¹) ^ 2 := by
    rw [map_zero, sub_zero]
    field_simp
    linear_combination hd.eq
  exact w667821 hu D (p0 := 0) (q0 := 0) (by simpa using ht) (by simpa using hs) w846707 ht
    (one_mem _) (one_mem _)
    (add_mem (add_mem (one_mem _) (mul_mem (hc α) htm)) w387345) (pow_mem htm 2)
    (map_one u) hS (by simp) h2 w762077 w265249 w223482

theorem w609380 [CharZero K] [IsAlgClosed K] (hα : α ^ 3 ≠ 27) (hd : w624042 D α x y) :
    ∀ u, w877358 K u → ∀ g, u g ≤ 1 → u (D g) ≤ 1 := by
  intro u hu g hg
  by_cases hx : u x ≤ 1
  · by_cases hc : ∃ c : K, u (x - algebraMap K F c) < 1
    · obtain ⟨x0, hx0⟩ := hc
      obtain ⟨w253539, h0, hy0⟩ := w471479 hu hd hx0
      exact w596575 hα hu hd h0 hx0 hy0 g hg
    · exact w273411 hu hd hx (fun c h => hc ⟨c, h⟩) _
  · exact w569351 hu hd (not_le.mp hx) g hg
end

def v739766 : Multiplicative ℤ →* Multiplicative (ℝ ×ₗ ℤ) :=
  AddMonoidHom.toMultiplicative
    { toFun := fun n => toLex ((0 : ℝ), n)
      map_zero' := rfl
      map_add' := fun a b => by rw [← toLex_add, Prod.mk_add_mk, add_zero] }

theorem w794393 : Monotone v739766 := by
  intro a b h
  change Multiplicative.ofAdd (toLex ((0 : ℝ), Multiplicative.toAdd a)) ≤
    Multiplicative.ofAdd (toLex ((0 : ℝ), Multiplicative.toAdd b))
  rw [Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  exact Or.inr ⟨rfl, h⟩

theorem w895877 (a : Multiplicative ℤ) : w875373 ((v739766 a : Multiplicative (ℝ ×ₗ ℤ)) : Γ) =
    -Multiplicative.toAdd a := by
  simp only [w875373, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
  rfl

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem w136630 (v : Valuation F (WithZero (Multiplicative ℤ)))
    (w573381 : ∀ c : K, c ≠ 0 → v (algebraMap K F c) = 1) :
    w877358 K (v.map (WithZero.map' v739766) (WithZero.map'_mono w794393)) := by
  constructor
  · intro g
    rw [Valuation.map_apply]
    rcases eq_or_ne (v g) 0 with h | h
    · rw [h, map_zero]; simp [w553964]
    · obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.mp h
      rw [← ha, WithZero.map'_coe]
      simp only [w553964, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
      rfl
  · intro c
    rw [Valuation.map_apply]
    rcases eq_or_ne c 0 with h | h
    · rw [h, map_zero, map_zero, map_zero]; simp [w875373]
    · rw [w573381 c h, map_one]; exact w291038

theorem w331250 (v : Valuation F (WithZero (Multiplicative ℤ)))
    (w573381 : ∀ c : K, c ≠ 0 → v (algebraMap K F c) = 1) {z : F} (hz : z ≠ 0) (h : v z < 1) :
    v.map (WithZero.map' v739766) (WithZero.map'_mono w794393) z < 1 := by
  rw [w086619 (w136630 v w573381) hz, Valuation.map_apply]
  obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.mp ((Valuation.ne_zero_iff v).mpr hz)
  rw [← ha, WithZero.map'_coe, w895877]
  rw [← ha, ← WithZero.coe_one, WithZero.coe_lt_coe] at h
  have : Multiplicative.toAdd a < 0 := h
  omega

theorem w767654 {x z : F} (hx : Transcendental K x) (hz : Transcendental K z) (w : RatFunc K)
    (hw : lam hz w = x) (r : RatFunc K) : ∃ r' : RatFunc K, lam hx r = lam hz r' := by
  refine ⟨aeval w r.num / aeval w r.denom, ?_⟩
  rw [w172392, map_div₀, ← aeval_algHom_apply, ← aeval_algHom_apply, hw]
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem w718779 [CharZero K] {z y : F} (hz : Transcendental K z)
    (hfin : ∀ g : F, ∃ r s : RatFunc K, g = lam hz r + lam hz s * y) :
    ∃ u : Valuation F Γ, w877358 K u ∧ u z < 1 := by
  let _ : Algebra K[X] F := (aeval z).toRingHom.toAlgebra
  let _ : Algebra (RatFunc K) F := (lam hz).toRingHom.toAlgebra
  have _ : IsScalarTower K[X] (RatFunc K) F :=
    IsScalarTower.of_algebraMap_eq (fun P => (w545814 hz P).symm)
  have _ : FiniteDimensional (RatFunc K) F := by
    refine Module.finite_def.mpr ⟨{1, y}, ?_⟩
    rw [eq_top_iff]
    intro g _
    obtain ⟨r, s, rfl⟩ := hfin g
    simp only [Finset.coe_insert, Finset.coe_singleton]
    refine Submodule.add_mem _ ?_ ?_
    · have e : lam hz r = r • (1 : F) := by rw [Algebra.smul_def, mul_one]; rfl
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · have e : lam hz s * y = s • y := by rw [Algebra.smul_def]; rfl
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have _ : Algebra.IsSeparable (RatFunc K) F := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have := integralClosure.isDedekindDomain K[X] (RatFunc K) F
  have := integralClosure.isFractionRing_of_finite_extension (A := K[X]) (RatFunc K) F
  have w552476 : IsIntegral K[X] z := by
    have e : z = algebraMap K[X] F X := by
      change z = aeval z X
      rw [aeval_X]
    rw [e]
    exact isIntegral_algebraMap
  have w333658 : z ≠ 0 := fun h => hz (by rw [h]; exact isAlgebraic_zero)
  let w332852 : integralClosure K[X] F := ⟨z, w552476⟩
  have w247376 : ¬ IsUnit w332852 := by
    rintro ⟨w, hw⟩
    have h1 : z * ((w⁻¹ : (integralClosure K[X] F)ˣ) : integralClosure K[X] F).1 = 1 := by
      have := congrArg Subtype.val w.mul_inv
      rw [hw] at this
      exact this
    have hint : IsIntegral K[X] z⁻¹ := by
      rw [← eq_inv_of_mul_eq_one_right h1]
      exact ((w⁻¹ : (integralClosure K[X] F)ˣ) : integralClosure K[X] F).2
    have hint' : IsIntegral K[X] (RatFunc.X⁻¹ : RatFunc K) := by
      rw [← isIntegral_algHom_iff (IsScalarTower.toAlgHom K[X] (RatFunc K) F) (w039000 hz)]
      convert hint
      change lam hz RatFunc.X⁻¹ = z⁻¹
      rw [map_inv₀, w527490]
    obtain ⟨P, hP⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint'
    have w769764 : P * X = 1 := by
      apply RatFunc.algebraMap_injective K
      rw [map_mul, hP, RatFunc.algebraMap_X, map_one, inv_mul_cancel₀ RatFunc.X_ne_zero]
    have := congrArg (eval 0) w769764
    simp at this
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (Ideal.span {w332852})
    (by rw [Ne, Ideal.span_singleton_eq_top]; exact w247376)
  have hMb : M ≠ ⊥ := by
    intro h
    have := hle (Ideal.mem_span_singleton_self w332852)
    rw [h, Ideal.mem_bot] at this
    exact w333658 (congrArg Subtype.val this)
  let P : IsDedekindDomain.HeightOneSpectrum (integralClosure K[X] F) := ⟨M, hM.isPrime, hMb⟩
  have hvc : ∀ c : K, c ≠ 0 → P.valuation F (algebraMap K F c) = 1 := by
    have w399561 : ∀ c : K, P.valuation F (algebraMap K F c) ≤ 1 := by
      intro c
      have w536415 : IsIntegral K[X] (algebraMap K F c) := by
        have e : algebraMap K F c = algebraMap K[X] F (C c) := by
          change algebraMap K F c = aeval z (C c)
          rw [aeval_C]
        rw [e]
        exact isIntegral_algebraMap
      exact P.valuation_le_one ⟨_, w536415⟩
    intro c hc
    have hmul : P.valuation F (algebraMap K F c) * P.valuation F (algebraMap K F c⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
    apply le_antisymm (w399561 c)
    rw [← hmul]
    exact mul_le_of_le_one_right' (w399561 c⁻¹)
  refine ⟨_, w136630 _ hvc, w331250 _ hvc w333658 ?_⟩
  exact (P.valuation_lt_one_iff_mem w332852).mpr (hle (Ideal.mem_span_singleton_self w332852))
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable {D : Derivation K F F} {α : K} {x y : F}

def v325187 (hd : w624042 D α x y) (g : F) : RatFunc K × RatFunc K :=
  ((v814383 hd g).choose, (v814383 hd g).choose_spec.choose)

theorem w723237 (hd : w624042 D α x y) (g : F) :
    g = lam hd.free (v325187 hd g).1 + lam hd.free (v325187 hd g).2 * y :=
  (v814383 hd g).choose_spec.choose_spec

theorem w623698 (hd : w624042 D α x y) (a b : RatFunc K) :
    v325187 hd (lam hd.free a + lam hd.free b * y) = (a, b) := by
  have h := w723237 hd (lam hd.free a + lam hd.free b * y)
  have h2 := v255836 hd (a - (v325187 hd (lam hd.free a + lam hd.free b * y)).1)
    (b - (v325187 hd (lam hd.free a + lam hd.free b * y)).2)
    (by rw [map_sub, map_sub]; linear_combination h)
  ext
  · exact (sub_eq_zero.mp h2.1).symm
  · exact (sub_eq_zero.mp h2.2).symm

def conj (hd : w624042 D α x y) (g : F) : F :=
  lam hd.free ((v325187 hd g).1 - (v325187 hd g).2 * (algebraMap K (RatFunc K) α * RatFunc.X + 1)) +
    lam hd.free (-(v325187 hd g).2) * y

theorem w280180 (hd : w624042 D α x y) (a b : RatFunc K) :
    conj hd (lam hd.free a + lam hd.free b * y) =
      lam hd.free (a - b * (algebraMap K (RatFunc K) α * RatFunc.X + 1)) +
        lam hd.free (-b) * y := by
  rw [conj, w623698]

def sig (hd : w624042 D α x y) : F →+* F where
  toFun := conj hd
  map_one' := by
    have h := w280180 hd 1 0
    simp only [map_one, map_zero, zero_mul, add_zero, sub_zero, neg_zero] at h
    exact h
  map_zero' := by
    have h := w280180 hd 0 0
    simp only [map_zero, zero_mul, add_zero, sub_zero, neg_zero] at h
    exact h
  map_add' g h := by
    rw [w723237 hd g, w723237 hd h]
    have e : lam hd.free (v325187 hd g).1 + lam hd.free (v325187 hd g).2 * y +
        (lam hd.free (v325187 hd h).1 + lam hd.free (v325187 hd h).2 * y) =
        lam hd.free ((v325187 hd g).1 + (v325187 hd h).1) + lam hd.free ((v325187 hd g).2 + (v325187 hd h).2) * y := by
      simp only [map_add]; ring
    rw [e, w280180, w280180, w280180]
    simp only [map_add, map_sub, map_mul, map_neg]
    ring
  map_mul' g h := by
    rw [w723237 hd g, w723237 hd h]
    have hW : lam hd.free (algebraMap K (RatFunc K) α * RatFunc.X + 1) =
        algebraMap K F α * x + 1 := by simp [w527490, w099354]
    set a := (v325187 hd g).1
    set b := (v325187 hd g).2
    set c := (v325187 hd h).1
    set d := (v325187 hd h).2
    have e : (lam hd.free a + lam hd.free b * y) * (lam hd.free c + lam hd.free d * y) =
        lam hd.free (a * c + b * d * RatFunc.X ^ 3) + lam hd.free (a * d + b * c -
          b * d * (algebraMap K (RatFunc K) α * RatFunc.X + 1)) * y := by
      simp only [map_add, map_mul, map_sub, map_pow, w527490, hW]
      linear_combination (lam hd.free b * lam hd.free d) * hd.eq
    rw [e, w280180, w280180, w280180]
    simp only [map_add, map_mul, map_sub, map_pow, map_neg, w527490, hW]
    linear_combination (-(lam hd.free b * lam hd.free d)) * hd.eq

theorem w774579 (hd : w624042 D α x y) (c : K) :
    sig hd (algebraMap K F c) = algebraMap K F c := by
  have h := w280180 hd (algebraMap K (RatFunc K) c) 0
  simp only [map_zero, zero_mul, add_zero, sub_zero, neg_zero, AlgHom.commutes] at h
  exact h

theorem w116483 (hd : w624042 D α x y) (a b : RatFunc K) :
    (lam hd.free a + lam hd.free b * y) + sig hd (lam hd.free a + lam hd.free b * y) =
      lam hd.free (2 * a - b * (algebraMap K (RatFunc K) α * RatFunc.X + 1)) := by
  change _ + conj hd _ = _
  rw [w280180]
  simp only [map_add, map_sub, map_mul, map_neg, map_ofNat]
  ring

theorem w672926 (hd : w624042 D α x y) (a b : RatFunc K) :
    (lam hd.free a + lam hd.free b * y) * sig hd (lam hd.free a + lam hd.free b * y) =
      lam hd.free (a ^ 2 - a * b * (algebraMap K (RatFunc K) α * RatFunc.X + 1) -
        b ^ 2 * RatFunc.X ^ 3) := by
  change _ * conj hd _ = _
  have hW : lam hd.free (algebraMap K (RatFunc K) α * RatFunc.X + 1) =
      algebraMap K F α * x + 1 := by simp [w527490, w099354]
  rw [w280180]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, w527490, hW]
  linear_combination -(lam hd.free b) ^ 2 * hd.eq

theorem w569003 (hd : w624042 D α x y) {u : Valuation F Γ} (hu : w877358 K u) :
    w877358 K (u.comap (sig hd)) :=
  ⟨fun g => hu.1 _, fun c => by rw [Valuation.comap_apply, w774579]; exact hu.2 c⟩
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable {D : Derivation K F F} {α : K} {x y : F}

theorem w506731 {u : Valuation F Γ} (hu : w877358 K u) {x : F} (hx : u x ≤ 1) (P : K[X]) :
    u (aeval x P) ≤ 1 := by
  induction P using Polynomial.induction_on with
  | C a => rw [aeval_C]; exact w384338 hu a
  | add p q hp hq => rw [map_add]; exact (u.map_add _ _).trans (max_le hp hq)
  | monomial n a _ =>
    rw [map_mul, map_pow, aeval_C, aeval_X, map_mul, map_pow]
    exact mul_le_one' (w384338 hu a) (pow_le_one' hx _)

theorem w169546 {u : Valuation F Γ} (hu : w877358 K u) {x : F} (hx : 1 < u x) :
    ∀ n : ℕ, ∀ P : K[X], P.natDegree = n + 1 → 1 < u (aeval x P) := by
  have step : ∀ P : K[X], 1 ≤ u (aeval x (divX P)) → 1 < u (aeval x P) := by
    intro P hQ
    have e := X_mul_divX_add P
    have h1 : 1 < u (x * aeval x (divX P)) := by
      rw [map_mul]
      exact lt_of_lt_of_le hx (le_mul_of_one_le_right' hQ)
    rw [← e, map_add, map_mul, aeval_X, aeval_C,
      u.map_add_eq_of_lt_left (lt_of_le_of_lt (w384338 hu _) h1)]
    exact h1
  intro n
  induction n with
  | zero =>
    intro P hP
    apply step
    have hQ : (divX P).natDegree = 0 := by rw [natDegree_divX_eq_natDegree_tsub_one, hP]
    have w307765 : divX P ≠ 0 := by
      intro h
      have e := X_mul_divX_add P
      rw [h, mul_zero, zero_add] at e
      rw [← e, natDegree_C] at hP
      omega
    rw [eq_C_of_natDegree_eq_zero hQ, aeval_C, w137283 hu]
    intro h0
    apply w307765
    rw [eq_C_of_natDegree_eq_zero hQ, h0, C_0]
  | succ n ih =>
    intro P hP
    apply step
    exact (ih _ (by rw [natDegree_divX_eq_natDegree_tsub_one, hP]; rfl)).le

theorem w570902 [CharZero K] (hd : w624042 D α x y) (a : K) :
    ∃ u : Valuation F Γ, w877358 K u ∧ u (x - algebraMap K F a) < 1 := by
  have hz : Transcendental K (x - algebraMap K F a) := fun h => hd.free (by
    have := h.add (isAlgebraic_algebraMap (A := F) a)
    rwa [sub_add_cancel] at this)
  have hw : lam hz (RatFunc.X + RatFunc.C a) = x := by
    rw [map_add, w527490, w099354, sub_add_cancel]
  apply w718779 hz (y := y)
  intro g
  obtain ⟨r, s, rfl⟩ := v814383 hd g
  obtain ⟨r', hr'⟩ := w767654 hd.free hz _ hw r
  obtain ⟨s', hs'⟩ := w767654 hd.free hz _ hw s
  exact ⟨r', s', by rw [hr', hs']⟩

theorem w783795 [CharZero K] (hd : w624042 D α x y) :
    ∃ u : Valuation F Γ, w877358 K u ∧ 1 < u x := by
  have hz : Transcendental K x⁻¹ := fun h => hd.free (IsAlgebraic.inv_iff.mp h)
  have hw : lam hz RatFunc.X⁻¹ = x := by rw [map_inv₀, w527490, inv_inv]
  obtain ⟨u, hu, w960908⟩ : ∃ u : Valuation F Γ, w877358 K u ∧ u x⁻¹ < 1 := by
    apply w718779 hz (y := y)
    intro g
    obtain ⟨r, s, rfl⟩ := v814383 hd g
    obtain ⟨r', hr'⟩ := w767654 hd.free hz _ hw r
    obtain ⟨s', hs'⟩ := w767654 hd.free hz _ hw s
    exact ⟨r', s', by rw [hr', hs']⟩
  refine ⟨u, hu, ?_⟩
  have hx0 : x ≠ 0 := fun h => hd.free (by rw [h]; exact isAlgebraic_zero)
  have h1 := (w086619 hu (inv_ne_zero hx0)).mp w960908
  have h2 := w018514 (u := u) (inv_ne_zero hx0) hx0
  rw [inv_mul_cancel₀ hx0, map_one, w291038] at h2
  exact (w712834 hu hx0).mpr (by omega)

theorem w238712 [CharZero K] [IsAlgClosed K] (hd : w624042 D α x y) (r : RatFunc K)
    (h : ∀ u : Valuation F Γ, w877358 K u → u (lam hd.free r) ≤ 1) :
    ∃ c : K, r = algebraMap K (RatFunc K) c := by
  have hden : r.denom = 1 := by
    by_contra w713276
    have w579870 : r.denom.natDegree ≠ 0 := fun h0 =>
      w713276 ((Polynomial.Monic.natDegree_eq_zero (RatFunc.monic_denom r)).mp h0)
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root r.denom
      (by rw [degree_eq_natDegree r.denom_ne_zero]; exact_mod_cast w579870)
    obtain ⟨u, hu, hua⟩ := w570902 hd a
    have hx1 : u x ≤ 1 := w125587 hu hua.le
    have w675188 : u (aeval x r.denom) < 1 := by
      rw [← mul_divByMonic_eq_iff_isRoot.mpr ha, map_mul, map_mul, map_sub, aeval_X, aeval_C]
      exact w465083 hua (w506731 hu hx1 _)
    have hna : r.num.eval a ≠ 0 := by
      intro h0
      obtain ⟨p, q, hpq⟩ := RatFunc.isCoprime_num_denom r
      have := congrArg (eval a) hpq
      rw [eval_add, eval_mul, eval_mul, h0, ha.eq_zero, eval_one] at this
      simp at this
    have hnum : u (aeval x r.num) = 1 := by
      have w432456 : (r.num - C (r.num.eval a)).IsRoot a := by simp [IsRoot]
      have e := mul_divByMonic_eq_iff_isRoot.mpr w432456
      have e2 : aeval x r.num = algebraMap K F (r.num.eval a) + (x - algebraMap K F a) *
          aeval x ((r.num - C (r.num.eval a)) /ₘ (X - C a)) := by
        have := congrArg (aeval x) e
        simp only [map_mul, map_sub, aeval_X, aeval_C] at this
        rw [this]
        ring
      rw [e2]
      exact w320796 hu hna (by rw [map_mul]; exact w465083 hua (w506731 hu hx1 _))
    have w694113 : aeval x r.num = lam hd.free r * aeval x r.denom := by
      rw [w172392]
      field_simp [w994483 hd.free r.denom_ne_zero]
    have hlt : u (aeval x r.num) < 1 := by
      rw [w694113, map_mul, mul_comm]
      exact w465083 w675188 (h u hu)
    rw [hnum] at hlt
    exact lt_irrefl _ hlt
  have w549597 : r.num.natDegree = 0 := by
    by_contra w713276
    obtain ⟨u, hu, w960908⟩ := w783795 hd
    have hgt := w169546 hu w960908 (r.num.natDegree - 1) r.num (by omega)
    have hl := h u hu
    rw [w172392, hden, map_one, div_one] at hl
    exact absurd hgt (not_lt.mpr hl)
  refine ⟨r.num.coeff 0, ?_⟩
  conv_lhs => rw [← RatFunc.num_div_denom r]
  rw [hden, eq_C_of_natDegree_eq_zero w549597, map_one, div_one, RatFunc.algebraMap_C,
    RatFunc.algebraMap_eq_C, coeff_C_zero]

theorem w737929 [CharZero K] [IsAlgClosed K] (hd : w624042 D α x y) (g : F)
    (hg : ∀ u : Valuation F Γ, w877358 K u → u g ≤ 1) : ∃ c : K, g = algebraMap K F c := by
  obtain ⟨a, b, rfl⟩ := v814383 hd g
  have hs : ∀ u : Valuation F Γ, w877358 K u →
      u (sig hd (lam hd.free a + lam hd.free b * y)) ≤ 1 :=
    fun u hu => hg (u.comap (sig hd)) (w569003 hd hu)
  obtain ⟨t, ht⟩ := w238712 hd _ (fun u hu => by
    rw [← w116483 hd]
    exact (u.map_add _ _).trans (max_le (hg u hu) (hs u hu)))
  obtain ⟨n, hn⟩ := w238712 hd _ (fun u hu => by
    rw [← w672926 hd, map_mul]
    exact mul_le_one' (hg u hu) (hs u hu))
  have w592256 := w116483 hd a b
  have hnm := w672926 hd a b
  rw [ht, AlgHom.commutes] at w592256
  rw [hn, AlgHom.commutes] at hnm
  have w795580 : (X ^ 2 - C t * X + C n : K[X]).degree = 2 := by compute_degree!
  obtain ⟨r1, hr1⟩ := IsAlgClosed.exists_root (X ^ 2 - C t * X + C n : K[X])
    (by rw [w795580]; norm_num)
  have hr : r1 ^ 2 - t * r1 + n = 0 := by
    simpa [IsRoot] using hr1
  have hR := congrArg (algebraMap K F) hr
  simp only [map_add, map_sub, map_mul, map_pow, map_zero] at hR
  have hfac : (lam hd.free a + lam hd.free b * y - algebraMap K F r1) *
      (lam hd.free a + lam hd.free b * y - algebraMap K F (t - r1)) = 0 := by
    rw [map_sub]
    linear_combination (lam hd.free a + lam hd.free b * y) * w592256 - hnm - hR
  rcases mul_eq_zero.mp hfac with h | h
  · exact ⟨r1, sub_eq_zero.mp h⟩
  · exact ⟨t - r1, sub_eq_zero.mp h⟩
end

end w247296

theorem w247296 : w209990 := by
  intro p _ F _ _ D α x y hd hα
  exact ⟨w247296.w786194 hd, w247296.w609380 hα hd, w247296.w737929 hd⟩

end w439130.w057554
