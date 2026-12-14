import P.M03121

noncomputable section

namespace w439130.w559789.Field

open Classical MvPolynomial w439130.w469703 w439130.w057554 w439130.w559789.w451509 IntermediateField NumberField Height Module
open IsDedekindDomain w208215

namespace w258714

theorem w130399 (x : WithZero (Multiplicative ℤ)) (hx : x < 1) :
    x ≤ WithZero.exp (-1 : ℤ) := by
  by_cases h : x = 0
  · rw [h]; exact zero_le
  rw [← WithZero.exp_log h] at hx ⊢
  rw [WithZero.exp_lt_one_iff] at hx
  rw [WithZero.exp_le_exp]
  omega

theorem w047740 (x : WithZero (Multiplicative ℤ)) (a m : ℕ) (ha : 0 < a)
    (hm : m * a ≤ 6 + a) (hx : x ^ a ≤ WithZero.exp (-7 : ℤ)) :
    x ≤ WithZero.exp (-(m : ℤ)) := by
  by_cases h : x = 0
  · rw [h]; exact zero_le
  rw [← WithZero.exp_log h, ← WithZero.exp_nsmul, WithZero.exp_le_exp, nsmul_eq_mul] at hx
  rw [← WithZero.exp_log h, WithZero.exp_le_exp]
  have hm' : (m : ℤ) * a ≤ 6 + a := by exact_mod_cast hm
  have ha' : (0 : ℤ) < a := by exact_mod_cast ha
  by_contra hc
  push Not at hc
  nlinarith

theorem w010785 (m k : ℕ) :
    WithZero.exp (-(m : ℤ)) ^ k = WithZero.exp (-((m * k : ℕ) : ℤ)) := by
  rw [← WithZero.exp_nsmul]
  congr 1
  push_cast
  rw [nsmul_eq_mul]
  ring

theorem w910039 (n : ℕ) (a : Fin 7) : v490912 a * (v258725 n / v490912 a) = v258725 n := by
  apply Nat.mul_div_cancel'
  have h : v490912 a ∣ 84 := by fin_cases a <;> decide
  exact dvd_mul_of_dvd_left h _

theorem w192632 {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ)))
    (x φ : K) (hφ : φ ≠ 0) (hx : v x ≤ v φ) : v (x / φ) ≤ 1 := by
  have hφ' : v φ ≠ 0 := (Valuation.ne_zero_iff v).mpr hφ
  rw [Valuation.map_div]
  exact (div_le_one₀ (zero_lt_iff.mpr hφ')).mpr hx

theorem w017939 {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ))) (n : ℕ)
    (w042989 p g h α : K) (E : Fin 4 → Fin 7 → Fin 7 → K) (l : Fin 4 → K)
    (hF0 : w042989 ≠ 0) (w573381 : v w042989 < 1)
    (hp : v p ≤ v (w042989 ^ (2 * n ^ 2))) (hg : v g ≤ v (w042989 ^ (2 * n ^ 2)))
    (hh : v h ≤ v (w042989 ^ (2 * n ^ 2))) (hE : ∀ i a j, v (E i a j) ≤ v (w042989 ^ (2 * n ^ 2)))
    (hl : ∀ i, v (l i) = 1 ∨ v (l i) ≤ WithZero.exp (-7 : ℤ))
    (r1 : p ^ n = w042989 * g * (w042989 ^ (2 * n ^ 2)) ^ (n - 1))
    (r2 : ∑ i, ∑ a, E i a 0 = w042989 ^ (2 * n ^ 2) + w042989 * h)
    (w080042 : ∀ i a, a ≠ 0 →
      E i a 0 * l i * w042989 ^ (2 * n ^ 2) = p * E i a 1 + w042989 * E i a 2 * w042989 ^ (2 * n ^ 2))
    (w773159 : ∀ i a, a ≠ 0 →
      E i a 0 * p ^ (a : ℕ) = (l i * E i a 3 + w042989 ^ 7 * E i a 4) * (w042989 ^ (2 * n ^ 2)) ^ (a : ℕ))
    (w126696 : ∀ i a, (E i a 0 * α - w042989 ^ v258725 n * E i a 6) * (w042989 ^ (2 * n ^ 2)) ^ (v258725 n / v490912 a) =
      p ^ (v258725 n / v490912 a) * E i a 5) :
    v α ≤ WithZero.exp (-(v258725 n : ℤ)) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exfalso
    simp only [pow_zero, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, Nat.zero_sub] at r1 hg
    have h1 : v (w042989 * g) < 1 := by
      rw [Valuation.map_mul, map_one] at *
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hg) w573381
    rw [← r1, map_one] at h1
    exact lt_irrefl _ h1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set φ := w042989 ^ (2 * (m + 1) ^ 2) with w121837
  have w018247 : φ ≠ 0 := pow_ne_zero _ hF0
  set N := v258725 (m + 1) with hN
  set ϖ := p / φ with w026115
  set γ := g / φ with w228540
  set η := h / φ with w978582
  set e : Fin 4 → Fin 7 → Fin 7 → K := fun i a j => E i a j / φ with w768611
  have hγ : v γ ≤ 1 := w192632 v _ _ w018247 hg
  have hη : v η ≤ 1 := w192632 v _ _ w018247 hh
  have he : ∀ i a j, v (e i a j) ≤ 1 := fun i a j => w192632 v _ _ w018247 (hE i a j)
  have w081843 : ϖ ^ (m + 1) = w042989 * γ := by
    simp only [w026115, w228540, div_pow, r1, Nat.add_sub_cancel]
    field_simp
    ring
  have hsum : ∑ i, ∑ a, e i a 0 = 1 + w042989 * η := by
    simp only [w768611, w978582]
    simp_rw [← Finset.sum_div]
    rw [r2]
    field_simp
  have h1 : ∀ i a, a ≠ 0 → e i a 0 * l i = ϖ * e i a 1 + w042989 * e i a 2 := by
    intro i a ha
    simp only [w768611, w026115]
    field_simp
    linear_combination w080042 i a ha
  have h2 : ∀ i a, a ≠ 0 →
      e i a 0 * ϖ ^ (a : ℕ) = l i * e i a 3 + w042989 ^ 7 * e i a 4 := by
    intro i a ha
    simp only [w768611, w026115, div_pow]
    field_simp
    linear_combination w773159 i a ha
  have h3 : ∀ i a, e i a 0 * α = ϖ ^ (N / v490912 a) * e i a 5 + w042989 ^ N * e i a 6 := by
    intro i a
    simp only [w768611, w026115, div_pow]
    field_simp
    linear_combination w126696 i a
  have w444425 : v w042989 ≤ WithZero.exp (-1 : ℤ) := w130399 _ w573381
  have w783453 : v ϖ < 1 := by
    by_contra hc
    have hle : 1 ≤ v ϖ ^ (m + 1) := one_le_pow_of_one_le' (not_lt.mp hc) _
    rw [← map_pow, w081843, Valuation.map_mul] at hle
    exact absurd (lt_of_le_of_lt (mul_le_of_le_one_right' hγ) w573381) (not_lt.mpr hle)
  obtain ⟨i, a, hia⟩ : ∃ i a, v (e i a 0) = 1 := by
    by_contra hno
    push Not at hno
    have hlt : v (∑ i, ∑ a, e i a 0) < 1 :=
      Valuation.map_sum_lt v one_ne_zero fun i _ => Valuation.map_sum_lt v one_ne_zero
        fun a _ => lt_of_le_of_ne (he i a 0) (hno i a)
    have hs : v (w042989 * η) < 1 := by
      rw [Valuation.map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hη) w573381
    rw [hsum, Valuation.map_one_add_of_lt v hs] at hlt
    exact lt_irrefl _ hlt
  have w859224 : v (w042989 ^ 7) ≤ WithZero.exp (-7 : ℤ) := by
    rw [map_pow]
    refine (pow_le_pow_left' w444425 7).trans (le_of_eq ?_)
    rw [← WithZero.exp_nsmul]; rfl
  have hm : v ϖ ≤ WithZero.exp (-(v490912 a : ℤ)) := by
    by_cases ha : a = 0
    · subst ha
      simpa [v490912] using w130399 _ w783453
    have w239942 : v (l i) < 1 := by
      have hq := congrArg v (h1 i a ha)
      rw [Valuation.map_mul, hia, one_mul] at hq
      rw [hq]
      refine Valuation.map_add_lt v ?_ ?_
      · rw [Valuation.map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' (he i a 1)) w783453
      · rw [Valuation.map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' (he i a 2)) w573381
    have w392591 : v (l i) ≤ WithZero.exp (-7 : ℤ) :=
      (hl i).resolve_left (ne_of_lt w239942)
    have w702062 : 0 < (a : ℕ) := Nat.pos_of_ne_zero fun h => ha (Fin.ext h)
    apply w047740 _ a (v490912 a) w702062
    · simp only [v490912, ha, ↓reduceIte]; exact Nat.div_mul_le_self _ _
    · have hq := congrArg v (h2 i a ha)
      rw [Valuation.map_mul, hia, one_mul, map_pow] at hq
      rw [hq]
      refine Valuation.map_add_le v ?_ ?_
      · rw [Valuation.map_mul]; exact (mul_le_of_le_one_right' (he i a 3)).trans w392591
      · rw [Valuation.map_mul]; exact (mul_le_of_le_one_right' (he i a 4)).trans w859224
  have w462571 : v (ϖ ^ (N / v490912 a)) ≤ WithZero.exp (-(N : ℤ)) := by
    rw [map_pow]
    refine (pow_le_pow_left' hm _).trans (le_of_eq ?_)
    rw [w010785, hN, w910039]
  have w804405 : v (w042989 ^ N) ≤ WithZero.exp (-(N : ℤ)) := by
    rw [map_pow]
    refine (pow_le_pow_left' w444425 N).trans (le_of_eq ?_)
    rw [← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg, mul_one]
  have hq := congrArg v (h3 i a)
  rw [Valuation.map_mul, hia, one_mul] at hq
  rw [hq]
  refine Valuation.map_add_le v ?_ ?_
  · rw [Valuation.map_mul]; exact (mul_le_of_le_one_right' (he i a 5)).trans w462571
  · rw [Valuation.map_mul]; exact (mul_le_of_le_one_right' (he i a 6)).trans w804405

theorem w858969 {F : Type} [Field F] (r : Polynomial F) (k : ℕ) :
    (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) F) r).coeff (Finsupp.single 0 k) =
      r.coeff k := by
  conv_lhs => rw [r.as_sum_support]
  simp only [map_sum, Polynomial.aeval_monomial, MvPolynomial.coeff_sum,
    MvPolynomial.algebraMap_eq, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
    mul_one, MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    rw [ite_eq_right_iff]
    intro h
    exact absurd (Finsupp.single_injective 0 h) hb
  · intro hk
    simp [Polynomial.notMem_support_iff.mp hk]

theorem w232708 {F : Type} [Field F] (r : Polynomial F) (x0 w253539 : F) :
    MvPolynomial.eval ![x0, w253539] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) F) r) =
      r.eval x0 := by
  have := MvPolynomial.eval_toMvPolynomial ![x0, w253539] (0 : Fin 2) r
  simpa [Polynomial.toMvPolynomial] using this

theorem w237142 {F : Type} [Field F] (f : Polynomial ℤ) (x0 w253539 : F) :
    MvPolynomial.eval ![x0, w253539] (up f F) = Polynomial.aeval x0 f := by
  unfold up
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
  congr 1
  · ext; simp
  · simp

theorem w196998 {K : Type} [Field K] (w : Valuation K (WithZero (Multiplicative ℤ)))
    (n : ℕ) (hn : 1 ≤ n) (e : K) (a : Fin n → K) (ha : ∀ j, w (a j) ≤ 1)
    (h : e ^ n + ∑ j, a j * e ^ (j : ℕ) = 0) : w e ≤ 1 := by
  by_contra hlt
  rw [not_le] at hlt
  have he : e ^ n = -∑ j, a j * e ^ (j : ℕ) := eq_neg_of_add_eq_zero_left h
  have hsum : w (∑ j, a j * e ^ (j : ℕ)) ≤ w e ^ (n - 1) := by
    refine w.map_sum_le fun j _ => ?_
    rw [map_mul, map_pow]
    calc w (a j) * w e ^ (j : ℕ) ≤ 1 * w e ^ (n - 1) := by
          refine mul_le_mul' (ha j) (pow_le_pow_right' hlt.le ?_)
          have := j.isLt; omega
      _ = w e ^ (n - 1) := one_mul _
  have h1 : w e ^ n ≤ w e ^ (n - 1) := by
    rw [← map_pow, he, Valuation.map_neg]; exact hsum
  have h2 : w e ^ (n - 1) < w e ^ n := pow_lt_pow_right₀ hlt (by omega)
  exact absurd h1 (not_le.mpr h2)

theorem w484565 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (n : ℕ)
    (f : Polynomial ℤ) (Φ P : MvPolynomial (Fin 2) F) (x y : F)
    (hW : w112121 n f Φ (fun q => v.valuation F q ≤ 1) P) (hΦ : eval ![x, y] Φ = 0)
    (hx : v.valuation F x ≤ 1) (hy : v.valuation F y ≤ 1) (hfx : Polynomial.aeval x f ≠ 0) :
    v.valuation F (eval ![x, y] P) ≤ v.valuation F (Polynomial.aeval x f ^ (2 * n ^ 2)) := by
  obtain ⟨-, r, w264785, w157548⟩ := hW
  obtain ⟨q, hq⟩ := w157548
  have h0 := congrArg (MvPolynomial.eval ![x, y]) hq
  rw [map_mul, hΦ, zero_mul] at h0
  simp only [map_add, map_sum, map_mul, map_pow, w232708, w237142] at h0
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp at h0
  have hc : ∀ j k, v.valuation F ((r j).coeff k) ≤ 1 := by
    intro j k
    have := (w264785 j).2 (Finsupp.single 0 k)
    rwa [w858969] at this
  have hrj : ∀ j, v.valuation F ((r j).eval x) ≤ 1 := by
    intro j
    rw [Polynomial.eval_eq_sum_range]
    refine (v.valuation F).map_sum_le fun k _ => ?_
    rw [map_mul, map_pow]
    exact mul_le_one' (hc j k) (pow_le_one' hx _)
  set p := MvPolynomial.eval ![x, y] P with hp
  set φ := Polynomial.aeval x f ^ (2 * n ^ 2) with hφ
  have w018247 : φ ≠ 0 := pow_ne_zero _ hfx
  have hpe : p = p / φ * φ := (div_mul_cancel₀ p w018247).symm
  set e := p / φ with he
  have key : φ ^ n * (e ^ n + ∑ j : Fin n, (r j).eval x * e ^ (j : ℕ)) = 0 := by
    rw [← h0, hpe, mul_add, Finset.mul_sum, mul_pow, mul_comm (φ ^ n)]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : (j : ℕ) + (n - j) = n := by have := j.isLt; omega
    rw [show φ ^ n = φ ^ (j : ℕ) * φ ^ (n - j) by rw [← pow_add, hj]]
    ring
  have hee : v.valuation F e ≤ 1 := by
    rcases mul_eq_zero.mp key with h | h
    · exact absurd (pow_eq_zero_iff (by omega) |>.mp h) w018247
    · exact w196998 (v.valuation F) n hn e _ hrj h
  rw [hpe, map_mul]
  exact mul_le_of_le_one_left' hee

theorem w787082 {F : Type} [Field F] (D : ℕ) (P : MvPolynomial (Fin 2) F)
    (hP : P.totalDegree ≤ D) : P.support.card ≤ (D + 1) ^ 2 := by
  have hinj : Set.InjOn (fun m : Fin 2 →₀ ℕ => (m 0, m 1)) (P.support : Set (Fin 2 →₀ ℕ)) := by
    intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    ext i
    fin_cases i
    · exact hab.1
    · exact hab.2
  rw [← Finset.card_image_of_injOn hinj]
  calc _ ≤ (Finset.range (D + 1) ×ˢ Finset.range (D + 1)).card := by
        apply Finset.card_le_card
        intro p hp
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hp
        have w795580 : (m.sum fun _ e => e) ≤ D := (le_totalDegree hm).trans hP
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at w795580
        simp only [Finset.mem_product, Finset.mem_range]
        omega
    _ = (D + 1) ^ 2 := by simp [sq]

theorem w709929 {F : Type} [Field F] (Q' : F → Prop) (h0 : Q' 0)
    (R : MvPolynomial (Fin 2) F) (h : ∀ m ∈ R.support, Q' (R.coeff m)) :
    ∀ m, Q' (R.coeff m) := by
  intro m
  by_cases hm : m ∈ R.support
  · exact h m hm
  · rw [MvPolynomial.notMem_support_iff.mp hm]
    exact h0

theorem w212869 {F : Type} [Field F] (n : ℕ) (f : Polynomial ℤ) (Φ P : MvPolynomial (Fin 2) F)
    (Q : F → Prop) (hW : w112121 n f Φ Q P) :
    ∃ S : Finset F, S.card ≤ (n + 1) * (w354734 n + 1) ^ 2 ∧ (∀ q ∈ S, Q q) ∧
      ∀ Q' : F → Prop, Q' 0 → (∀ q ∈ S, Q' q) → w112121 n f Φ Q' P := by
  unfold w439130.w559789.Field.w112121 w439130.w559789.w451509.v364617 at hW ⊢
  obtain ⟨⟨w513159, hPQ⟩, r, hr, w157548⟩ := hW
  classical
  refine ⟨P.support.image P.coeff ∪ Finset.univ.biUnion (fun j : Fin n =>
    (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) F) (r j)).support.image
      (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) F) (r j)).coeff), ?_, ?_, ?_⟩
  · calc _ ≤ (P.support.image P.coeff).card + (Finset.univ.biUnion (fun j : Fin n =>
          (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) F) (r j)).support.image
            (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) F) (r j)).coeff)).card :=
          Finset.card_union_le _ _
      _ ≤ (w354734 n + 1) ^ 2 + ∑ _j : Fin n, (w354734 n + 1) ^ 2 := by
          refine add_le_add (Finset.card_image_le.trans (w787082 _ _ w513159))
            (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => ?_))
          exact Finset.card_image_le.trans (w787082 _ _ (hr j).1)
      _ = (n + 1) * (w354734 n + 1) ^ 2 := by simp; ring
  · intro q hq
    rcases Finset.mem_union.mp hq with hq | hq
    · obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hq
      exact hPQ m
    · obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hj
      exact (hr j).2 m
  · intro Q' h0 hS
    refine ⟨⟨w513159, w709929 Q' h0 P fun m hm =>
      hS _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hm))⟩, r, fun j => ⟨(hr j).1,
        w709929 Q' h0 _ fun m hm => hS _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_image_of_mem _ hm⟩))⟩, w157548⟩

theorem w505336 (m : Fin 2 →₀ ℕ) : (m.sum fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

theorem w570349 (m : Fin 2 →₀ ℕ) (k : ℕ) (h0 : m 0 = 0) (h1 : m 1 = k) :
    m = Finsupp.single 1 k := by
  ext i; fin_cases i <;> simp [h0, h1]

theorem w969782 (Ψ : MvPolynomial (Fin 2) ℤ)
    (h : Irreducible (map (Int.castRingHom ℚ) Ψ)) : 1 ≤ Ψ.totalDegree := by
  by_contra h0
  have hC : Ψ = C (Ψ.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (by omega)
  rw [hC, map_C] at h
  by_cases hz : (Int.castRingHom ℚ) (Ψ.coeff 0) = 0
  · rw [hz, C_0] at h; exact not_irreducible_zero h
  · exact h.not_isUnit ((IsUnit.mk0 _ hz).map C)

theorem w367043 (Ψ : MvPolynomial (Fin 2) ℤ) :
    (top Ψ).coeff Ψ.totalDegree = (Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) : ℚ) := by
  have key : ∀ (m : Fin 2 →₀ ℕ) (r : ℤ) (j : ℕ),
      (aeval ![(1 : Polynomial ℚ), Polynomial.X] (monomial m r)).coeff j =
        if j = m 1 then (r : ℚ) else 0 := by
    intro m r j
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul, eq_intCast,
      ← Polynomial.C_eq_intCast, Polynomial.coeff_C_mul_X_pow]
  unfold top
  rw [homogeneousComponent_apply, map_sum, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single (Finsupp.single 1 Ψ.totalDegree)]
  · rw [key]; simp
  · intro m hm w713276
    rw [Finset.mem_filter] at hm
    rw [key]
    split_ifs with hj
    · exfalso
      apply w713276
      have h2 := hm.2
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at h2
      exact w570349 m _ (by omega) hj.symm
    · rfl
  · intro hn
    rw [key]
    have hc : Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) = 0 := by
      by_contra hc
      exact hn (Finset.mem_filter.mpr
        ⟨MvPolynomial.mem_support_iff.mpr hc, by simp [Finsupp.degree_single]⟩)
    simp [hc]

theorem w343368 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (m : ℤ) : v.valuation F (m : F) ≤ 1 := by
  have h := v.valuation_le_one (K := F) (m : 𝓞 F)
  simpa using h

theorem w135274 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (Ψ : MvPolynomial (Fin 2) ℤ) (x y : F)
    (w167635 : aeval ![x, y] Ψ = 0) (hx : v.valuation F x ≤ 1)
    (hl : v.valuation F (Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) : F) = 1) :
    v.valuation F y ≤ 1 := by
  by_contra hy
  push Not at hy
  have hmem : Finsupp.single 1 Ψ.totalDegree ∈ Ψ.support := by
    rw [MvPolynomial.mem_support_iff]; intro h; rw [h] at hl; simp at hl
  have hsum : ∑ m ∈ Ψ.support, (Ψ.coeff m : F) * (x ^ m 0 * y ^ m 1) = 0 := by
    rw [← w167635, aeval_def, eval₂_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [Fin.prod_univ_two]
  rw [← Finset.add_sum_erase _ _ hmem] at hsum
  have hy0 : v.valuation F y ≠ 0 := ne_of_gt (lt_trans zero_lt_one hy)
  have hlt : v.valuation F (∑ m ∈ Ψ.support.erase (Finsupp.single 1 Ψ.totalDegree),
      (Ψ.coeff m : F) * (x ^ m 0 * y ^ m 1)) < v.valuation F y ^ Ψ.totalDegree := by
    refine Valuation.map_sum_lt _ (pow_ne_zero _ hy0) fun m hm => ?_
    obtain ⟨w713276, hm⟩ := Finset.mem_erase.mp hm
    have hle := le_totalDegree hm
    rw [w505336] at hle
    have hlt : m 1 < Ψ.totalDegree := by
      by_contra hc
      exact w713276 (w570349 m _ (by omega) (by omega))
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
    calc _ ≤ 1 * (1 * v.valuation F y ^ m 1) := by
          gcongr
          · exact w343368 v _
          · exact pow_le_one' hx _
      _ = v.valuation F y ^ m 1 := by simp
      _ < v.valuation F y ^ Ψ.totalDegree := pow_lt_pow_right₀ hy hlt
  have heq : ∑ m ∈ Ψ.support.erase (Finsupp.single 1 Ψ.totalDegree),
      (Ψ.coeff m : F) * (x ^ m 0 * y ^ m 1) =
      -((Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) : F) *
        (x ^ (Finsupp.single 1 Ψ.totalDegree : Fin 2 →₀ ℕ) 0 *
          y ^ (Finsupp.single 1 Ψ.totalDegree : Fin 2 →₀ ℕ) 1)) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact hsum
  rw [heq, Valuation.map_neg, Valuation.map_mul, hl] at hlt
  simp at hlt

theorem w089960 {F : Type} [Field F] (c : Fin 4 → Fin 3 → ℤ)
    (w018716 : ∀ v : Fin 4 → ℤ, ∑ i, v i = 0 → ∃ z x y, v = v957874 c z x y) (x y : F) :
    ∃ w : Fin 3 → ℤ, ∑ k : Fin 3, (w k : F) * v957874 c 1 x y k.castSucc = 1 := by
  choose Z X' Y' w512847 using fun i : Fin 3 =>
    w018716 (fun k => if k = i.castSucc then 1 else if k = 3 then -1 else 0)
      (by fin_cases i <;> simp [Fin.sum_univ_four])
  have w734784 : (Matrix.of fun k j => c k.castSucc j : Matrix (Fin 3) (Fin 3) ℤ) *
      Matrix.of (fun j i => ![Z i, X' i, Y' i] j) = 1 := by
    ext k i
    have h := congrFun (w512847 i) k.castSucc
    simp only [v957874, Int.cast_id] at h
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases k <;> fin_cases i <;> simp at h ⊢ <;> linarith
  have w506240 := mul_eq_one_comm.mp w734784
  have e0 : Z 0 * c 0 0 + Z 1 * c 1 0 + Z 2 * c 2 0 = 1 := by
    have h := congrFun (congrFun w506240 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using h
  have e1 : Z 0 * c 0 1 + Z 1 * c 1 1 + Z 2 * c 2 1 = 0 := by
    have h := congrFun (congrFun w506240 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using h
  have e2 : Z 0 * c 0 2 + Z 1 * c 1 2 + Z 2 * c 2 2 = 0 := by
    have h := congrFun (congrFun w506240 0) 2
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using h
  have w235375 : ((Z 0 * c 0 0 + Z 1 * c 1 0 + Z 2 * c 2 0 : ℤ) : F) = 1 := by rw [e0]; simp
  have w791086 : ((Z 0 * c 0 1 + Z 1 * c 1 1 + Z 2 * c 2 1 : ℤ) : F) = 0 := by rw [e1]; simp
  have w376330 : ((Z 0 * c 0 2 + Z 1 * c 1 2 + Z 2 * c 2 2 : ℤ) : F) = 0 := by rw [e2]; simp
  push_cast at w235375 w791086 w376330
  refine ⟨Z, ?_⟩
  simp only [Fin.sum_univ_three, v957874]
  have c1 : (Fin.castSucc (1 : Fin 3) : Fin 4) = 1 := rfl
  have c2 : (Fin.castSucc (2 : Fin 3) : Fin 4) = 2 := rfl
  rw [Fin.castSucc_zero, c1, c2]
  linear_combination w235375 + x * w791086 + y * w376330

theorem w798167 {F : Type} [Field F] [NumberField F] (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ)
    (c : Fin 4 → Fin 3 → ℤ) (s : Fin 4 → F) (b x y : F) (hF : Frame n Ψ c s b x y) :
    1 ≤ n ∧ ∃ lam : ℤ, lam ≠ 0 ∧ |lam| ≤ 2 ^ n ∧
      ∀ v : HeightOneSpectrum (𝓞 F), v.valuation F x ≤ 1 → v.valuation F (lam : F) = 1 →
        v.valuation F y ≤ 1 ∧ (∀ i, v.valuation F (v957874 c 1 x y i) ≤ 1) ∧
          ∃ i, v.valuation F (v957874 c 1 x y i) = 1 := by
  obtain ⟨⟨⟨w795580, w639332⟩, -⟩, hirr, ⟨w083233, hsep, -⟩, -, w018716, ⟨-, -, w167635⟩⟩ := hF
  have w892354 : 1 ≤ Ψ.totalDegree := w969782 Ψ hirr
  have w308160 : Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) ≠ 0 := by
    have w713276 : (top Ψ).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hsep.ne_zero
    rw [Polynomial.leadingCoeff, w083233, w367043] at w713276
    exact_mod_cast w713276
  have hmem : Finsupp.single 1 Ψ.totalDegree ∈ Ψ.support := MvPolynomial.mem_support_iff.mpr w308160
  have w118235 : (Ψ.coeff (Finsupp.single 1 Ψ.totalDegree)).natAbs ≤ 2 ^ n :=
    le_trans (Finset.single_le_sum (f := fun m => (Ψ.coeff m).natAbs)
      (fun _ _ => Nat.zero_le _) hmem) w639332
  refine ⟨le_trans w892354 w795580, Ψ.coeff (Finsupp.single 1 Ψ.totalDegree), w308160, ?_, ?_⟩
  · rw [Int.abs_eq_natAbs]; exact_mod_cast w118235
  intro v hx hl
  have hy : v.valuation F y ≤ 1 := w135274 v Ψ x y w167635 hx hl
  have w745081 : ∀ i, v.valuation F (v957874 c 1 x y i) ≤ 1 := by
    intro i
    simp only [v957874]
    refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_
    · rw [Valuation.map_mul]
      exact mul_le_one' (w343368 v _) (by simp)
    · rw [Valuation.map_mul]; exact mul_le_one' (w343368 v _) hx
    · rw [Valuation.map_mul]; exact mul_le_one' (w343368 v _) hy
  refine ⟨hy, w745081, ?_⟩
  obtain ⟨w, hw⟩ := w089960 c w018716 x y
  by_contra hno
  push Not at hno
  have hlt : ∀ i, v.valuation F (v957874 c 1 x y i) < 1 := fun i => lt_of_le_of_ne (w745081 i) (hno i)
  have h1 : v.valuation F (∑ k : Fin 3, (w k : F) * v957874 c 1 x y k.castSucc) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun k _ => ?_
    rw [Valuation.map_mul]
    calc _ ≤ 1 * v.valuation F (v957874 c 1 x y k.castSucc) := by
          gcongr; exact w343368 v _
      _ < 1 := by rw [one_mul]; exact hlt _
  rw [hw, Valuation.map_one] at h1
  exact lt_irrefl _ h1

theorem w553389 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (s l : Fin 4 → F) (b : F) (hs : ∀ i, s i = b * l i) (hs0 : ∀ i, s i ≠ 0)
    (hl : ∀ i, v.valuation F (l i) ≤ 1) (w239942 : ∃ i, v.valuation F (l i) = 1)
    (hw : ¬ ∃ i j, (∀ k, v.valuation F (s k) ≤ v.valuation F (s j)) ∧
      v.valuation F (s i / s j) < 1 ∧ WithZero.exp (-7 : ℤ) < v.valuation F (s i / s j)) :
    ∀ i, v.valuation F (l i) = 1 ∨ v.valuation F (l i) ≤ WithZero.exp (-7 : ℤ) := by
  obtain ⟨j, hj⟩ := w239942
  have hb : b ≠ 0 := by
    intro hb
    exact hs0 0 (by rw [hs 0, hb, zero_mul])
  have hvb : v.valuation F b ≠ 0 := (Valuation.ne_zero_iff _).mpr hb
  have hq : ∀ i, v.valuation F (s i / s j) = v.valuation F (l i) := by
    intro i
    rw [map_div₀, hs i, hs j, map_mul, map_mul, hj, mul_one, mul_div_cancel_left₀ _ hvb]
  intro i
  by_contra hcon
  obtain ⟨h1, h7⟩ := not_or.mp hcon
  apply hw
  refine ⟨i, j, ?_, ?_, ?_⟩
  · intro k
    rw [hs k, hs j, map_mul, map_mul, hj, mul_one]
    exact mul_le_of_le_one_right' (hl k)
  · rw [hq i]
    exact lt_of_le_of_ne (hl i) h1
  · rw [hq i]
    exact not_le.mp h7

theorem w102527 {K : Type} [Field K] (Φ : MvPolynomial (Fin 2) K) (x0 w253539 : K)
    (w167635 : MvPolynomial.eval ![x0, w253539] Φ = 0) (P : MvPolynomial (Fin 2) K) (hP : Φ ∣ P) :
    MvPolynomial.eval ![x0, w253539] P = 0 := by
  obtain ⟨Q, rfl⟩ := hP
  rw [map_mul, w167635, zero_mul]

theorem w965308 {K : Type} [Field K] (f : Polynomial ℤ) (x0 w253539 : K) :
    MvPolynomial.eval ![x0, w253539] (up f K) = Polynomial.aeval x0 f := by
  unfold up
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
  congr 1
  · ext; simp
  · simp

theorem w024288 {K : Type} [Field K] (c : Fin 4 → Fin 3 → ℤ) (x0 w253539 : K) (i : Fin 4) :
    MvPolynomial.eval ![x0, w253539] (v957874 c 1 (X 0) (X 1) i) = v957874 c 1 x0 w253539 i := by
  simp [v957874]

theorem w156871 {K : Type} [Field K] (r : Polynomial K) (x0 w253539 : K) :
    MvPolynomial.eval ![x0, w253539] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) r) =
      r.eval x0 := by
  have := MvPolynomial.eval_toMvPolynomial ![x0, w253539] (0 : Fin 2) r
  simpa [Polynomial.toMvPolynomial] using this

theorem w260071 {F : Type} [Field F] [NumberField F] (a : ℤ) :
    mulHeight₁ ((a : F) / ((1 : ℤ) : F)) = max |(a : ℝ)| |((1 : ℤ) : ℝ)| ^ totalWeight F := by
  have hx : ![(a : F), ((1 : ℤ) : F)] ≠ 0 := by
    intro h
    have := congrFun h 1
    simp at this
  rw [Height.mulHeight₁_div_eq_mulHeight, NumberField.mulHeight_eq hx]
  have hfin : ∀ w : FinitePlace F, ⨆ i, w (![(a : F), ((1 : ℤ) : F)] i) = 1 := by
    intro w
    have w573381 : IsNonarchimedean (w ·) := FinitePlace.add_le w
    have H (n : ℤ) : w n ≤ 1 := w573381.apply_intCast_le_one (map_zero_le w 1) (map_one w)
      (map_neg_eq_map w)
    refine le_antisymm (ciSup_le fun i => ?_) ?_
    · fin_cases i <;> simp [H]
    · exact Finite.le_ciSup_of_le 1 (by simp)
  have w075085 : ∀ v : InfinitePlace F, ⨆ i, v (![(a : F), ((1 : ℤ) : F)] i) =
      max |(a : ℝ)| |((1 : ℤ) : ℝ)| := by
    intro v
    have e (i : Fin 2) : v (![(a : F), ((1 : ℤ) : F)] i) = ![|(a : ℝ)|, |((1 : ℤ) : ℝ)|] i := by
      fin_cases i <;> simp [InfinitePlace.map_intCast, Int.norm_eq_abs]
    simp_rw [e]
    exact eq_of_forall_ge_iff <| by simp [ciSup_le_iff, Fin.forall_fin_two]
  simp_rw [hfin, w075085, finprod_one, mul_one, Finset.prod_pow_eq_pow_sum,
    ← NumberField.totalWeight_eq_sum_mult]

theorem w748805 {F : Type} [Field F] [NumberField F] (n : ℕ) (lam : ℤ) (w605702 : lam ≠ 0)
    (hle : |lam| ≤ 2 ^ n) : ht ((lam : F)⁻¹) ≤ n := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h1 : (1 : ℝ) ≤ |(lam : ℝ)| := by
    have : (1 : ℤ) ≤ |lam| := Int.one_le_abs w605702
    exact_mod_cast this
  have hH : mulHeight₁ (lam : F) = |(lam : ℝ)| ^ finrank ℚ F := by
    have := w260071 (F := F) lam
    simp only [Int.cast_one, div_one, abs_one] at this
    rw [this, max_eq_left h1, NumberField.totalWeight_eq_finrank]
  have h2 : |(lam : ℝ)| ≤ 2 ^ n := by exact_mod_cast hle
  unfold ht
  rw [Height.logHeight₁_inv, Height.logHeight₁_eq_log_mulHeight₁, hH, Real.log_pow,
    div_le_iff₀ hd]
  have h3 : Real.log |(lam : ℝ)| ≤ n := by
    calc Real.log |(lam : ℝ)| ≤ Real.log (2 ^ n) :=
          Real.log_le_log (by linarith) h2
      _ = n * Real.log 2 := by rw [Real.log_pow]
      _ ≤ n * 1 := by
          gcongr
          have := Real.log_two_lt_d9
          linarith
      _ = n := mul_one _
  nlinarith

theorem w488949 {F : Type} [Field F] [NumberField F] (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ)
    (c : Fin 4 → Fin 3 → ℤ) (s : Fin 4 → F) (b x y : F) (w617340 : Frame n Ψ c s b x y) (J : ℕ)
    (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) F) (hΦ : eval ![x, y] Φ = 0)
    (hC : v692232 n c f Φ fun q => ht q ≤ J) (hfx : Polynomial.aeval x f ≠ 0) :
    ∃ (A : MvPolynomial (Fin 2) F) (r : Polynomial F) (S : Finset F),
      v364617 n F (fun q => ht q ≤ J) A ∧ A.totalDegree + 2 * v258725 n < v258725 n * f.natDegree ∧ r.Monic ∧
      v364617 n F (fun q => ht q ≤ J) (Polynomial.aeval (X 0) r) ∧
      (eval ![x, y] A = 0 → Polynomial.aeval x r = 0) ∧
      S.card ≤ 400 * (n + 1) * (w354734 n + 1) ^ 2 ∧ (∀ q ∈ S, ht q ≤ J + n) ∧
      ∀ v : HeightOneSpectrum (𝓞 F), (∀ q ∈ S, v.valuation F q ≤ 1) → v.valuation F x ≤ 1 →
        v.valuation F (Polynomial.aeval x f) < 1 →
        (¬ ∃ i j, (∀ k, v.valuation F (s k) ≤ v.valuation F (s j)) ∧
          v.valuation F (s i / s j) < 1 ∧ WithZero.exp (-7 : ℤ) < v.valuation F (s i / s j)) →
        v.valuation F (eval ![x, y] A) ≤ WithZero.exp (-(v258725 n : ℤ)) := by
  obtain ⟨pp, g, h, A, U, r, E, w785563, w445303, hA, w061485, w795580, hr, w264785, w509380, w081952, hZ2, w222497⟩ := hC
  obtain ⟨_hn, lam, w740422, w622857, hloc⟩ := w798167 n Ψ c s b x y w617340
  choose! T hTcard w082438 w895921 using fun P (hP : w112121 n f Φ (fun q => ht q ≤ J) P) =>
    w212869 n f Φ P _ hP
  have hWp : w112121 n f Φ (fun q => ht q ≤ J) pp := w785563 pp (by simp)
  have w948687 : w112121 n f Φ (fun q => ht q ≤ J) g := w785563 g (by simp)
  have w380926 : w112121 n f Φ (fun q => ht q ≤ J) h := w785563 h (by simp)
  set S : Finset F := ((T pp ∪ T g ∪ T h) ∪ (Finset.univ : Finset (Fin 4 × Fin 7 × Fin 7)).biUnion
    (fun t => T (E t.1 t.2.1 t.2.2))) ∪ {(lam : F)⁻¹} with w677583
  have hsub : ∀ P, (P = pp ∨ P = g ∨ P = h ∨ ∃ i a j, P = E i a j) → ∀ q ∈ T P, q ∈ S := by
    intro P hP q hq
    simp only [w677583, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    rcases hP with rfl | rfl | rfl | ⟨i, a, j, rfl⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl hq)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hq)))
    · exact Or.inl (Or.inl (Or.inr hq))
    · exact Or.inl (Or.inr ⟨(i, a, j), hq⟩)
  have hu := w965308 (K := F) f x y
  have hl' := w024288 (K := F) c x y
  have w512847 := w102527 Φ x y hΦ
  refine ⟨A, r, S, hA, w795580, hr, w264785, ?_, ?_, ?_, ?_⟩
  · intro h0
    have e := w512847 _ w509380
    rw [map_sub, map_mul, h0, mul_zero, zero_sub, neg_eq_zero, w156871] at e
    rw [Polynomial.coe_aeval_eq_eval]
    exact e
  · have hK : 0 < (n + 1) * (w354734 n + 1) ^ 2 := by positivity
    have c1 := Finset.card_union_le ((T pp ∪ T g ∪     T h) ∪
      (Finset.univ : Finset (Fin 4 × Fin 7 × Fin 7)).biUnion (fun t => T (E t.1 t.2.1 t.2.2)))
      {(lam : F)⁻¹}
    have c2 := Finset.card_union_le (T pp ∪ T g ∪      T h)
      ((Finset.univ : Finset (Fin 4 × Fin 7 × Fin      7)).biUnion (fun t => T (E t.1 t.2.1 t.2.2)))
    have w915672 := Finset.card_union_le (T pp ∪ T g) (T h)
    have w905775 := Finset.card_union_le (T pp) (T g)
    have w383179 : ((Finset.univ : Finset (Fin 4 × Fin 7 × Fin 7)).biUnion
        (fun t => T (E t.1 t.2.1 t.2.2))).card ≤ 196   * ((n + 1) * (w354734 n + 1) ^ 2) := by
      refine (Finset.card_biUnion_le).trans ?_
      refine (Finset.sum_le_sum fun t _ => hTcard      _ (w445303 t.1 t.2.1 t.2.2)).trans ?_
      simp
    have w550517 := hTcard _ hWp
    have w548892 := hTcard _ w948687
    have w421463 := hTcard _ w380926
    rw [Finset.card_singleton] at c1
    rw [w677583, show 400 * (n + 1) * (w354734 n + 1) ^ 2 = 400 * ((n + 1) * (w354734 n + 1) ^ 2) by ring]
    omega
  · intro q hq
    simp only [w677583, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hq
    have w513829 : (J : ℝ) ≤ J + n := by simp
    rcases hq with (((hq | hq) | hq) | ⟨t, hq⟩) | rfl
    · exact (w082438 _ hWp q hq).trans w513829
    · exact (w082438 _ w948687 q hq).trans w513829
    · exact (w082438 _ w380926 q hq).trans w513829
    · exact (w082438 _ (w445303 t.1 t.2.1 t.2.2) q hq).trans w513829
    · exact (w748805 n lam w740422 w622857).trans (by simp)
  · intro v hS hx hfv hw
    have hinv : v.valuation F (lam : F)⁻¹ ≤ 1 := hS _ (by simp [w677583])
    have w585435 : v.valuation F (lam : F) = 1 := by
      have e : (lam : F) = algebraMap (𝓞 F) F (lam : 𝓞 F) := by simp
      have h1 : v.valuation F (lam : F) ≤ 1 := by
        rw [e]
        exact v.valuation_le_one _
      have h0 : (lam : F) ≠ 0 := by exact_mod_cast w740422
      have hpos : 0 < v.valuation F (lam : F) := by
        rw [zero_lt_iff]
        exact (Valuation.ne_zero_iff _).mpr h0
      rw [map_inv₀, inv_le_one₀ hpos] at hinv
      exact le_antisymm h1 hinv
    obtain ⟨hy, w745081, hunit⟩ := hloc v hx w585435
    have hl := w553389 v s (v957874 c 1 x y) b w617340.point.2.1 w617340.point.1.2.1 w745081 hunit hw
    have hB : ∀ P, (P = pp ∨ P = g ∨ P = h ∨ ∃ i a j, P = E i a j) →
        w112121 n f Φ (fun q => ht q ≤ J) P →
        v.valuation F (eval ![x, y] P) ≤ v.valuation F (Polynomial.aeval x f ^ (2 * n ^ 2)) := by
      intro P hP w325611
      refine w484565 v n f Φ P x y (w895921 P w325611 _ (by simp) fun q hq => hS q
        (hsub P hP q hq)) hΦ hx hy hfx
    refine w017939 (v.valuation F) n (Polynomial.aeval x f) (eval ![x, y] pp)
      (eval ![x, y] g) (eval ![x, y] h) (eval ![x, y] A) (fun i a j => eval ![x, y] (E i a j))
      (v957874 c 1 x y) hfx hfv (hB pp (Or.inl rfl) hWp) (hB g (Or.inr (Or.inl rfl)) w948687)
      (hB h (Or.inr (Or.inr (Or.inl rfl))) w380926)
      (fun i a j => hB _ (Or.inr (Or.inr (Or.inr ⟨i, a, j, rfl⟩))) (w445303 i a j)) hl ?_ ?_ ?_ ?_ ?_
    · have e := w512847 _ w081952
      simp only [map_sub, map_mul, map_pow, hu] at e
      exact sub_eq_zero.mp e
    · have e := w512847 _ hZ2
      simp only [map_sub, map_mul, map_pow, map_sum, hu] at e
      linear_combination e
    · intro i a ha
      have e := w512847 _ ((w222497 i a).1 ha).1
      simp only [map_sub, map_mul, map_pow, hu, hl'] at e
      linear_combination e
    · intro i a ha
      have e := w512847 _ ((w222497 i a).1 ha).2
      simp only [map_sub, map_add, map_mul, map_pow, hu, hl'] at e
      linear_combination e
    · intro i a
      have e := w512847 _ (w222497 i a).2
      simp only [map_sub, map_mul, map_pow, hu] at e
      linear_combination e

theorem w490368 {K : Type} [Field K] (r : Polynomial K) (hr : r.Monic) (y : K)
    (hy : r.eval y = 0) (hy0 : y ≠ 0) :
    y = -∑ i ∈ Finset.range r.natDegree, r.coeff i * y⁻¹ ^ (r.natDegree - 1 - i) := by
  have hm : r.natDegree ≠ 0 := by
    intro h
    rw [hr.natDegree_eq_zero.mp h] at hy
    simp at hy
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hr.coeff_natDegree, one_mul] at hy
  have key : (∑ i ∈ Finset.range r.natDegree, r.coeff i * y⁻¹ ^ (r.natDegree - 1 - i)) *
      y ^ (r.natDegree - 1) = ∑ i ∈ Finset.range r.natDegree, r.coeff i * y ^ i := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ r.natDegree - 1 := by
      have := Finset.mem_range.mp hi
      omega
    obtain ⟨k, hk⟩ : ∃ k, r.natDegree - 1 = k + i := ⟨r.natDegree - 1 - i, by omega⟩
    rw [hk, Nat.add_sub_cancel, mul_assoc, pow_add, ← mul_assoc (y⁻¹ ^ k), ← mul_pow,
      inv_mul_cancel₀ hy0, one_pow, one_mul]
  have hs : ∑ i ∈ Finset.range r.natDegree, r.coeff i * y ^ i = -y ^ r.natDegree := by
    linear_combination hy
  rw [hs] at key
  have w462571 : y ^ r.natDegree = y * y ^ (r.natDegree - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have w713276 : y ^ (r.natDegree - 1) ≠ 0 := pow_ne_zero _ hy0
  rw [w462571] at key
  have := mul_right_cancel₀ w713276 (key.trans (neg_mul _ _).symm)
  rw [this, neg_neg]

theorem w110267 {K : Type} [Field K] (v : AbsoluteValue K ℝ) (c y : K) (k : ℕ)
    (hy : 1 < v y) : max (v (c * y⁻¹ ^ k)) 1 ≤ max (v c) 1 := by
  have h1 : v (y⁻¹) ≤ 1 := by
    rw [map_inv₀]
    exact inv_le_one_of_one_le₀ hy.le
  refine max_le_max ?_ le_rfl
  rw [map_mul, map_pow]
  exact mul_le_of_le_one_right (v.nonneg c) (pow_le_one₀ (v.nonneg _) h1)

theorem w996224 {K : Type} [Field K] (r : Polynomial K) (hr : r.Monic) (y : K)
    (hy : r.eval y = 0) : 0 < r.natDegree := by
  rcases Nat.eq_zero_or_pos r.natDegree with h | h
  · rw [hr.natDegree_eq_zero.mp h] at hy
    simp at hy
  · exact h

theorem w287467 {K : Type} [Field K] (v : AbsoluteValue K ℝ) (r : Polynomial K)
    (hr : r.Monic) (y : K) (hy : r.eval y = 0) :
    max (v y) 1 ≤ ((Finset.range r.natDegree).card : ℝ) *
      ∏ i ∈ Finset.range r.natDegree, max (v (r.coeff i)) 1 := by
  have hm := w996224 r hr y hy
  have w713276 : (Finset.range r.natDegree).Nonempty := Finset.nonempty_range_iff.mpr hm.ne'
  by_cases h : v y ≤ 1
  · rw [max_eq_right h]
    have h1 : (1 : ℝ) ≤ ((Finset.range r.natDegree).card : ℝ) := by
      rw [Finset.card_range]
      exact_mod_cast hm
    have h2 : (1 : ℝ) ≤ ∏ i ∈ Finset.range r.natDegree, max (v (r.coeff i)) 1 :=
      Finset.one_le_prod₀ fun _ _ => le_max_right _ _
    nlinarith
  · push Not at h
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [map_zero] at h
      linarith
    rw [w490368 r hr y hy hy0, map_neg_eq_map]
    refine (Finset.max_abv_sum_one_le v w713276 _).trans ?_
    gcongr _ * ∏ i ∈ _, ?_ with i hi
    exact w110267 v _ y _ h

theorem w167542 {K : Type} [Field K] (v : AbsoluteValue K ℝ)
    (w573381 : IsNonarchimedean v) (r : Polynomial K) (hr : r.Monic) (y : K) (hy : r.eval y = 0) :
    max (v y) 1 ≤ ∏ i ∈ Finset.range r.natDegree, max (v (r.coeff i)) 1 := by
  by_cases h : v y ≤ 1
  · rw [max_eq_right h]
    exact Finset.one_le_prod₀ fun _ _ => le_max_right _ _
  · push Not at h
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [map_zero] at h
      linarith
    rw [w490368 r hr y hy hy0, map_neg_eq_map]
    refine (Finset.max_abv_sum_one_le_of_isNonarchimedean w573381 _ _).trans ?_
    gcongr ∏ i ∈ _, ?_ with i hi
    exact w110267 v _ y _ h

open AdmissibleAbsValues in
theorem w501703 {K : Type} [Field K] [AdmissibleAbsValues K] (r : Polynomial K)
    (hr : r.Monic) (y : K) (hy : r.eval y = 0) :
    mulHeight₁ y ≤ ((Finset.range r.natDegree).card : ℝ) ^ (totalWeight K) *
      ∏ i ∈ Finset.range r.natDegree, mulHeight₁ (r.coeff i) := by
  simp only [Height.mulHeight₁_eq, totalWeight]
  rw [Finset.prod_mul_distrib, ← Multiset.prod_replicate, ← Multiset.map_const,
    ← finprod_prod_comm _ _ (by fun_prop), ← Multiset.prod_map_prod, ← mul_assoc,
    ← Multiset.prod_map_mul]
  simp only [Function.const_apply]
  gcongr
  · exact finprod_nonneg fun _ ↦ by positivity
  · exact Multiset.prod_map_nonneg fun _ h ↦ by positivity
  · exact Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ by positivity) fun _ _ ↦
      w287467 _ r hr y hy
  · exact finprod_le_finprod₀ (by fun_prop) (fun _ ↦ by grind) (by fun_prop) <|
      fun v ↦ w167542 _ (isNonarchimedean _ v.prop) r hr y hy

theorem w586050 {K : Type} [Field K] (r : Polynomial K) (i : ℕ) :
    (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) r).coeff (Finsupp.single 0 i) =
      r.coeff i := by
  rw [Polynomial.aeval_eq_sum_range, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_smul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial,
    smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    have w713276 : ¬ Finsupp.single (0 : Fin 2) k = Finsupp.single 0 i :=
      fun h => hk (Finsupp.single_injective 0 h)
    simp [w713276]
  · intro hi
    rw [Finset.mem_range] at hi
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

theorem w864616 (d D J : ℕ) (hd : 1 ≤ d) (w811978 : d ≤ D) : d + d * J ≤ (J + D) ^ 3 := by
  have h1 : d + d * J ≤ D * (J + D) := by nlinarith
  have h2 : D * (J + D) ≤ (J + D) * (J + D) := Nat.mul_le_mul_right _ (by omega)
  have h3 : (J + D) * (J + D) ≤ (J + D) ^ 3 := by
    have : 1 ≤ J + D := by omega
    calc (J + D) * (J + D) = (J + D) ^ 2 * 1 := by ring
      _ ≤ (J + D) ^ 2 * (J + D) := Nat.mul_le_mul_left _ this
      _ = (J + D) ^ 3 := by ring
  omega

theorem w625034 {F : Type} [Field F] [NumberField F] (n J : ℕ) (r : Polynomial F) (x : F)
    (hr : r.Monic) (w112801 : v364617 n F (fun q => ht q ≤ J) (Polynomial.aeval (X 0) r))
    (hx : Polynomial.aeval x r = 0) : ht x ≤ (J + w354734 n) ^ 3 := by
  have hy : r.eval x = 0 := by simpa using hx
  have w579870 : 0 < r.natDegree := w996224 r hr x hy
  have w811978 : r.natDegree ≤ w354734 n := by
    have hmem : Finsupp.single (0 : Fin 2) r.natDegree ∈
        (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) F) r).support := by
      rw [MvPolynomial.mem_support_iff, w586050, hr.coeff_natDegree]
      exact one_ne_zero
    have h := MvPolynomial.le_totalDegree hmem
    simp only [Finsupp.sum_single_index] at h
    exact h.trans w112801.1
  have hN : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have w513829 : ∀ i, logHeight₁ (r.coeff i) ≤ J * finrank ℚ F := by
    intro i
    have h := w112801.2 (Finsupp.single 0 i)
    rw [w586050] at h
    unfold ht at h
    rwa [div_le_iff₀ hN] at h
  have hm := w501703 r hr x hy
  rw [Finset.card_range, NumberField.totalWeight_eq_finrank] at hm
  have w463900 : logHeight₁ x ≤ finrank ℚ F * Real.log r.natDegree +
      ∑ i ∈ Finset.range r.natDegree, logHeight₁ (r.coeff i) := by
    have hpd : (0 : ℝ) < r.natDegree := by exact_mod_cast w579870
    rw [Height.logHeight₁_eq_log_mulHeight₁]
    refine (Real.log_le_log (Height.mulHeight₁_pos _) hm).trans (le_of_eq ?_)
    rw [Real.log_mul (by positivity) (Finset.prod_ne_zero_iff.mpr fun i _ =>
      Height.mulHeight₁_ne_zero _), Real.log_pow, Real.log_prod (fun i _ =>
      Height.mulHeight₁_ne_zero _)]
    simp [Height.logHeight₁_eq_log_mulHeight₁]
  have hsum : ∑ i ∈ Finset.range r.natDegree, logHeight₁ (r.coeff i) ≤
      r.natDegree * (J * finrank ℚ F) := by
    refine (Finset.sum_le_sum fun i _ => w513829 i).trans (le_of_eq ?_)
    simp
  have w714531 : Real.log r.natDegree ≤ r.natDegree := Real.log_le_self (by positivity)
  have w083233 := w864616 r.natDegree (w354734 n) J w579870 w811978
  have w688553 : ((r.natDegree : ℕ) : ℝ) + r.natDegree * J ≤ ((J + w354734 n : ℕ) : ℝ) ^ 3 := by
    exact_mod_cast w083233
  unfold ht
  rw [div_le_iff₀ hN]
  push_cast at w688553
  nlinarith

theorem w892215 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (α : F) (hα : α ≠ 0) (k : ℕ) (w573381 : v.valuation F α ≤ WithZero.exp (-(k : ℤ))) :
    (k : ℝ) * Real.log (Ideal.absNorm v.asIdeal) ≤ Real.posLog (FinitePlace.mk v α⁻¹) := by
  have hN := NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v
  have hmono := WithZeroMulInt.toNNReal_strictMono hN
  have h1 : FinitePlace.mk v α ≤ ((Ideal.absNorm v.asIdeal : NNReal) : ℝ) ^ (-(k : ℤ)) := by
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding']
    have h2 := hmono.monotone w573381
    have h3 : WithZeroMulInt.toNNReal hN.ne_zero (WithZero.exp (-(k : ℤ))) =
        (Ideal.absNorm v.asIdeal : NNReal) ^ (-(k : ℤ)) := by
      rw [WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
      rw [WithZero.toAdd_unzero_eq_log, WithZero.log_exp]
    rw [h3] at h2
    exact_mod_cast h2
  have hpos : 0 < FinitePlace.mk v α := (FinitePlace.pos_iff).mpr hα
  have w128625 : (0 : ℝ) < ((Ideal.absNorm v.asIdeal : NNReal) : ℝ) := by
    have : (1 : ℝ) < ((Ideal.absNorm v.asIdeal : NNReal) : ℝ) := by exact_mod_cast hN
    linarith
  have h4 : Real.log (FinitePlace.mk v α) ≤ -((k : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) := by
    have := Real.log_le_log hpos h1
    rw [Real.log_zpow] at this
    push_cast at this ⊢
    linarith
  rw [map_inv₀]
  calc (k : ℝ) * Real.log (Ideal.absNorm v.asIdeal) ≤ Real.log (FinitePlace.mk v α)⁻¹ := by
        rw [Real.log_inv]; linarith
    _ ≤ Real.posLog (FinitePlace.mk v α)⁻¹ := by rw [Real.posLog_apply]; exact le_max_right _ _

theorem w104284 {F : Type} [Field F] [NumberField F] (R : HeightOneSpectrum (𝓞 F) → Prop)
    (α : F) (hα : α ≠ 0) (k : ℕ) :
    k * v655071 (fun v : HeightOneSpectrum (𝓞 F) =>
      R v ∧ v.valuation F α ≤ WithZero.exp (-(k : ℤ))) ≤ logHeight₁ α := by
  set g : HeightOneSpectrum (𝓞 F) → ℝ := fun v => Real.posLog (FinitePlace.mk v α⁻¹) with hg
  have w189015 : ∀ v, 0 ≤ g v := fun v => Real.posLog_nonneg
  have w890107 : (Function.support g).Finite := by
    have hfin : (Function.mulSupport fun w : FinitePlace F => w α⁻¹).Finite :=
      FinitePlace.hasFiniteMulSupport (inv_ne_zero hα)
    refine (hfin.preimage (f := FinitePlace.mk)
      (fun a _ b _ h => FinitePlace.mk_eq_iff.mp h)).subset ?_
    intro v w573381
    simp only [Function.mem_support, Set.mem_preimage, Function.mem_mulSupport] at w573381 ⊢
    intro h1
    apply w573381
    show Real.posLog (FinitePlace.mk v α⁻¹) = 0
    rw [h1, Real.posLog_one]
  have w906767 : ∑ᶠ v, g v ≤ logHeight₁ α := by
    rw [← logHeight₁_inv α, NumberField.logHeight₁_eq]
    have h1 : ∑ᶠ v, g v = ∑ᶠ w : FinitePlace F, Real.posLog (w α⁻¹) :=
      finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
        (f := fun w : FinitePlace F => Real.posLog (w α⁻¹))
    rw [h1]
    exact le_add_of_nonneg_left
      (Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using zero_le_logHeight₁ α
  have hsub : {v | R v ∧ v.valuation F α ≤ WithZero.exp (-(k : ℤ))} ⊆ Function.support g := by
    rintro v ⟨-, w573381⟩
    have h1 := w892215 v α hα k w573381
    have h2 : 0 < (k : ℝ) * Real.log (Ideal.absNorm v.asIdeal) := by
      apply mul_pos (by exact_mod_cast hk)
      apply Real.log_pos
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
    exact (lt_of_lt_of_le h2 h1).ne'
  have hsfin := w890107.subset hsub
  have hsum : ∑ᶠ v, g v = ∑ v ∈ w890107.toFinset, g v :=
    finsum_eq_sum_of_support_subset g (by simp)
  unfold v655071
  rw [show (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : R v ∧ v.valuation F α ≤ WithZero.exp (-(k : ℤ))),
      Real.log (Ideal.absNorm v.asIdeal)) =
      ∑ v ∈ hsfin.toFinset, Real.log (Ideal.absNorm v.asIdeal) from
    finsum_mem_eq_finite_toFinset_sum _ hsfin, Finset.mul_sum]
  calc ∑ v ∈ hsfin.toFinset, (k : ℝ) * Real.log (Ideal.absNorm v.asIdeal)
      ≤ ∑ v ∈ hsfin.toFinset, g v :=
        Finset.sum_le_sum fun v w573381 =>
          w892215 v α hα k ((Set.Finite.mem_toFinset _).mp w573381).2
    _ ≤ ∑ v ∈ w890107.toFinset, g v :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun v w573381 => (Set.Finite.mem_toFinset _).mpr (hsub ((Set.Finite.mem_toFinset _).mp w573381)))
          (fun v _ _ => w189015 v)
    _ ≤ logHeight₁ α := hsum ▸ w906767

theorem w103594 (a : WithZero (Multiplicative ℤ)) (ha : a ≠ 0) :
    a⁻¹ ≤ WithZero.exp (-((1 : ℕ) : ℤ)) ↔ 1 < a := by
  rw [← WithZero.exp_log ha, ← WithZero.exp_neg, ← WithZero.exp_zero (M := ℤ),
    WithZero.exp_le_exp, WithZero.exp_lt_exp]
  omega

theorem w568923 {F : Type} [Field F] [NumberField F]
    (P Q : HeightOneSpectrum (𝓞 F) → Prop) (hQ : {v | Q v}.Finite) (h : ∀ v, P v → Q v) :
    v655071 P ≤ v655071 Q := by
  have hP : {v | P v}.Finite := hQ.subset fun v w573381 => h v w573381
  unfold v655071
  change ∑ᶠ (v) (_ : v ∈ {v | P v}), Real.log (Ideal.absNorm v.asIdeal) ≤
    ∑ᶠ (v) (_ : v ∈ {v | Q v}), Real.log (Ideal.absNorm v.asIdeal)
  rw [finsum_mem_eq_finite_toFinset_sum _ hP, finsum_mem_eq_finite_toFinset_sum _ hQ]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Set.Finite.toFinset_subset_toFinset.mpr fun v w573381 => h v w573381)
    fun v _ _ => Real.log_natCast_nonneg _

theorem w529342 {F : Type} [Field F] [NumberField F]
    (P Q : HeightOneSpectrum (𝓞 F) → Prop) (hP : {v | P v}.Finite) (hQ : {v | Q v}.Finite) :
    v655071 (fun v => P v ∨ Q v) ≤ v655071 P + v655071 Q := by
  have e := finsum_mem_union_inter (f := fun v : HeightOneSpectrum (𝓞 F) =>
    Real.log (Ideal.absNorm v.asIdeal)) hP hQ
  have h0 : 0 ≤ ∑ᶠ (v) (_ : v ∈ {v | P v} ∩ {v | Q v}), Real.log (Ideal.absNorm v.asIdeal) :=
    finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  unfold v655071
  exact (le_add_of_nonneg_right h0).trans e.le

theorem w809368 {F : Type} [Field F] [NumberField F]
    (P : F → HeightOneSpectrum (𝓞 F) → Prop) (S : Finset F)
    (hP : ∀ q ∈ S, {v | P q v}.Finite) :
    v655071 (fun v => ∃ q ∈ S, P q v) ≤ ∑ q ∈ S, v655071 (P q) := by
  induction S using Finset.induction_on with
  | empty => unfold v655071; simp
  | insert a S ha ih =>
    have e : (fun v => ∃ q ∈ insert a S, P q v) = fun v => P a v ∨ ∃ q ∈ S, P q v := by
      funext v; simp only [Finset.exists_mem_insert]
    have hS : {v | ∃ q ∈ S, P q v}.Finite :=
      (Set.Finite.biUnion S.finite_toSet fun q hq => hP q (Finset.mem_insert_of_mem hq)).subset
        fun v ⟨q, hq, w573381⟩ => Set.mem_biUnion (Finset.mem_coe.mpr hq) w573381
    rw [e, Finset.sum_insert ha]
    exact (w529342 _ _ (hP a (Finset.mem_insert_self a S)) hS).trans
      (add_le_add le_rfl (ih fun q hq => hP q (Finset.mem_insert_of_mem hq)))

theorem w056228 {F : Type} [Field F] [NumberField F]
    (R : HeightOneSpectrum (𝓞 F) → Prop) (q : F) :
    v655071 (fun v : HeightOneSpectrum (𝓞 F) => R v ∧ 1 < v.valuation F q) ≤ logHeight₁ q := by
  by_cases hq : q = 0
  · subst hq
    have h0 : v655071 (fun v : HeightOneSpectrum (𝓞 F) => R v ∧ 1 < v.valuation F (0 : F)) = 0 := by
      unfold v655071; simp
    rw [h0, logHeight₁_eq_log_mulHeight₁]
    exact Real.log_nonneg (one_le_mulHeight₁ _)
  · have hH := w104284 R q⁻¹ (inv_ne_zero hq) 1
    rw [logHeight₁_inv] at hH
    have e : (fun v : HeightOneSpectrum (𝓞 F) =>
        R v ∧ v.valuation F q⁻¹ ≤ WithZero.exp (-((1 : ℕ) : ℤ))) =
        fun v => R v ∧ 1 < v.valuation F q := by
      funext v
      rw [map_inv₀, w103594 _ ((Valuation.ne_zero_iff _).mpr hq)]
    rw [e, Nat.cast_one, one_mul] at hH
    exact hH

theorem w118546 {F : Type} [Field F] [NumberField F] (R : HeightOneSpectrum (𝓞 F) → Prop)
    (S : Finset F) (s : Fin 4 → F) :
    v655071 (fun v : HeightOneSpectrum (𝓞 F) => R v ∧ ∃ q ∈ S, 1 < v.valuation F q) ≤
      ∑ q ∈ S, logHeight₁ q ∧
    ((∀ i, s i ≠ 0) → v655071 (fun v : HeightOneSpectrum (𝓞 F) => R v ∧ ∃ i j,
      (∀ k, v.valuation F (s k) ≤ v.valuation F (s j)) ∧ v.valuation F (s i / s j) < 1 ∧
        WithZero.exp (-7 : ℤ) < v.valuation F (s i / s j)) ≤ w611714 s) := by
  refine ⟨?_, fun hs => ?_⟩
  · calc v655071 (fun v : HeightOneSpectrum (𝓞 F) => R v ∧ ∃ q ∈ S, 1 < v.valuation F q)
          = v655071 (fun v : HeightOneSpectrum (𝓞 F) => ∃ q ∈ S, R v ∧ 1 < v.valuation F q) := by
            congr 1; funext v; apply propext; constructor
            · rintro ⟨hR, q, hq, h⟩; exact ⟨q, hq, hR, h⟩
            · rintro ⟨q, hq, hR, h⟩; exact ⟨hR, q, hq, h⟩
      _ ≤ ∑ q ∈ S, v655071 (fun v : HeightOneSpectrum (𝓞 F) => R v ∧ 1 < v.valuation F q) :=
            w809368 (fun q v => R v ∧ 1 < v.valuation F q) S fun q _ =>
              (HeightOneSpectrum.Support.finite (𝓞 F) q).subset fun v h => h.2
      _ ≤ ∑ q ∈ S, logHeight₁ q := Finset.sum_le_sum fun q _ => w056228 R q
  · have hfin : {v : HeightOneSpectrum (𝓞 F) | ∃ i j,
        (∀ k, v.valuation F (s k) ≤ v.valuation F (s j)) ∧ v.valuation F (s i / s j) < 1 ∧
          WithZero.exp (-7 : ℤ) < v.valuation F (s i / s j)}.Finite := by
      refine (Set.finite_iUnion fun i : Fin 4 => Set.finite_iUnion fun j : Fin 4 =>
        HeightOneSpectrum.Support.finite (𝓞 F) (s j / s i)).subset ?_
      rintro v ⟨i, j, -, hlt, -⟩
      refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, ?_⟩⟩
      show 1 < v.valuation F (s j / s i)
      exact ((v.valuation F).one_lt_val_iff (div_ne_zero (hs j) (hs i))).mpr (by rwa [inv_div])
    unfold w611714
    exact w568923 _ _ hfin fun v h => h.2

theorem w382442 {F : Type} [Field F] [NumberField F] (R : HeightOneSpectrum (𝓞 F) → Prop)
    [DecidablePred R] :
    v655071 R = ∑ᶠ v : HeightOneSpectrum (𝓞 F),
      if R v then Real.log (Ideal.absNorm v.asIdeal) else 0 := by
  unfold v655071
  exact finsum_congr fun v => finsum_eq_if

theorem w976128 {F : Type} [Field F] [NumberField F] (x z : F) (hz : z ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | 1 < v.valuation F x ∨ v.valuation F z < 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) x).union
    (HeightOneSpectrum.Support.finite (𝓞 F) z⁻¹)).subset ?_
  intro v w573381
  rcases w573381 with h | h
  · exact Or.inl h
  · right
    show 1 < v.valuation F z⁻¹
    rw [map_inv₀]
    have h0 : v.valuation F z ≠ 0 := (Valuation.ne_zero_iff _).mpr hz
    exact one_lt_inv₀ (zero_lt_iff.mpr h0) |>.mpr h

theorem w955602 {F : Type} [Field F] [NumberField F] (x z : F) (hz : z ≠ 0)
    (Q₁ Q₂ Q₃ Q₄ : HeightOneSpectrum (𝓞 F) → Prop)
    (h : ∀ v, (1 < v.valuation F x ∨ v.valuation F z < 1) → Q₁ v ∨ Q₂ v ∨ Q₃ v ∨ Q₄ v) :
    v655071 (fun v : HeightOneSpectrum (𝓞 F) => 1 < v.valuation F x ∨ v.valuation F z < 1) ≤
      v655071 (fun v : HeightOneSpectrum (𝓞 F) => (1 < v.valuation F x ∨ v.valuation F z < 1) ∧ Q₁ v) +
      v655071 (fun v : HeightOneSpectrum (𝓞 F) => (1 < v.valuation F x ∨ v.valuation F z < 1) ∧ Q₂ v) +
      v655071 (fun v : HeightOneSpectrum (𝓞 F) => (1 < v.valuation F x ∨ v.valuation F z < 1) ∧ Q₃ v) +
      v655071 (fun v : HeightOneSpectrum (𝓞 F) => (1 < v.valuation F x ∨ v.valuation F z < 1) ∧ Q₄ v) := by
  classical
  have hfin := w976128 x z hz
  simp only [w382442]
  have hsupp : ∀ g : HeightOneSpectrum (𝓞 F) → ℝ,
      (∀ v, ¬ (1 < v.valuation F x ∨ v.valuation F z < 1) → g v = 0) →
      (Function.support g).Finite := fun g hg =>
    hfin.subset fun v w573381 => by
      by_contra hn
      exact w573381 (hg v hn)
  have hQ : ∀ Q : HeightOneSpectrum (𝓞 F) → Prop, (Function.support fun v =>
      if (1 < v.valuation F x ∨ v.valuation F z < 1) ∧ Q v then
        Real.log (Ideal.absNorm v.asIdeal) else 0).Finite := fun Q =>
    hsupp _ fun v w573381 => if_neg fun h => w573381 h.1
  have w391383 := ((hQ Q₁).union (hQ Q₂)).subset (Function.support_add _ _)
  have w542626 := (w391383.union (hQ Q₃)).subset (Function.support_add _ _)
  have w690233 := (w542626.union (hQ Q₄)).subset (Function.support_add _ _)
  have e1 := finsum_add_distrib (hQ Q₁) (hQ Q₂)
  have e2 := finsum_add_distrib w391383 (hQ Q₃)
  have w694113 := finsum_add_distrib w542626 (hQ Q₄)
  beta_reduce at e1 e2 w694113
  rw [← e1, ← e2, ← w694113]
  refine finsum_le_finsum (hsupp _ fun v w573381 => if_neg w573381) w690233 ?_
  intro v
  have hL : 0 ≤ Real.log (Ideal.absNorm v.asIdeal) := Real.log_natCast_nonneg _
  by_cases w573381 : 1 < v.valuation F x ∨ v.valuation F z < 1
  · rcases h v w573381 with h1 | h1 | h1 | h1 <;> simp only [w573381, true_and] <;>
      split_ifs <;> first | contradiction | linarith
  · simp only [w573381, false_and, ite_false]
    norm_num

theorem w340095 {K : Type*} [Field K] [Height.AdmissibleAbsValues K] {ι : Type*}
    (t : K) (s : Finset ι) (u : ι → K) (C : ℝ) (hC : 0 ≤ C)
    (w075085 : ∀ v ∈ Height.AdmissibleAbsValues.archAbsVal (K := K),
      max (v t) 1 ≤ C * ∏ i ∈ s, max (v (u i)) 1)
    (hnon : ∀ v ∈ Height.AdmissibleAbsValues.nonarchAbsVal (K := K),
      max (v t) 1 ≤ ∏ i ∈ s, max (v (u i)) 1) :
    Height.mulHeight₁ t ≤ C ^ Height.totalWeight K * ∏ i ∈ s, Height.mulHeight₁ (u i) := by
  simp only [Height.mulHeight₁_eq, Height.totalWeight]
  rw [Finset.prod_mul_distrib, ← Multiset.prod_replicate, ← Multiset.map_const,
    ← finprod_prod_comm _ _ (by fun_prop), ← Multiset.prod_map_prod, ← mul_assoc,
    ← Multiset.prod_map_mul]
  simp only [Function.const_apply]
  gcongr
  · exact finprod_nonneg fun _ ↦ by positivity
  · exact Multiset.prod_map_nonneg fun _ h ↦ by positivity
  · exact Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ by positivity) fun v w573381 ↦ w075085 v w573381
  · exact finprod_le_finprod₀ (by fun_prop) (fun _ ↦ by positivity) (by fun_prop)
      fun v ↦ hnon v.1 v.2

theorem w711791 {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (z : ℤ) :
    v (z : K) ≤ |(z : ℝ)| := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · simpa using v.apply_nat_le_self k
  · simpa using v.apply_nat_le_self k

theorem w661805 {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (w573381 : IsNonarchimedean v) (z : ℤ) : v (z : K) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (by simp) (by simp) (by simp) w573381

theorem w791407 {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (w573381 : IsNonarchimedean v) {ι : Type*} (s : Finset ι) (g : ι → K) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ i ∈ s, v (g i) ≤ B) : v (∑ i ∈ s, g i) ≤ B :=
  (IsNonarchimedean.apply_sum_le w573381).trans (Real.iSup_le (fun i ↦ h i.1 i.2) hB)

theorem w676951 {R : Type*} [CommSemiring R] (A : MvPolynomial (Fin 2) R)
    (m : Fin 2 →₀ ℕ) (hm : m ∈ A.support) : m 0 + m 1 ≤ A.totalDegree := by
  have h := MvPolynomial.le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h

theorem w104382 {R : Type*} [CommSemiring R] (K : ℕ) (A : MvPolynomial (Fin 2) R)
    (w795580 : A.totalDegree ≤ K) : A.support.card ≤ (K + 1) ^ 2 := by
  have hinj : Set.InjOn (fun m : Fin 2 →₀ ℕ ↦ (m 0, m 1)) (A.support : Set (Fin 2 →₀ ℕ)) := by
    intro m _ m' _ h
    have h0 : m 0 = m' 0 := congrArg Prod.fst h
    have h1 : m 1 = m' 1 := congrArg Prod.snd h
    ext i
    fin_cases i
    · exact h0
    · exact h1
  calc A.support.card ≤ (Finset.range (K + 1) ×ˢ Finset.range (K + 1)).card :=
        Finset.card_le_card_of_injOn _ (fun m hm ↦ by
          have h := w676951 A m hm
          simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
          omega) hinj
    _ = (K + 1) ^ 2 := by simp [sq]

theorem w574170 {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (x y : K) (M : ℝ)
    (D a b : ℕ) (hM : 1 ≤ M) (hx : v x ≤ M) (hy : M < v y) (w795580 : a + b ≤ D)
    (h1 : b + 1 ≤ D) : v (x ^ a * y ^ b) ≤ M * v y ^ (D - 1) := by
  rw [map_mul, map_pow, map_pow]
  have hy1 : 1 ≤ v y := hM.trans hy.le
  rcases Nat.eq_zero_or_pos a with h0 | h0
  · rw [h0, pow_zero, one_mul]
    calc v y ^ b ≤ v y ^ (D - 1) := pow_le_pow_right₀ hy1 (by omega)
      _ ≤ M * v y ^ (D - 1) := le_mul_of_one_le_left (by positivity) hM
  · calc v x ^ a * v y ^ b ≤ M ^ a * v y ^ b := by gcongr
      _ = M * (M ^ (a - 1) * v y ^ b) := by
          rw [← mul_assoc, ← pow_succ']
          congr 2
          omega
      _ ≤ M * (v y ^ (a - 1) * v y ^ b) := by gcongr
      _ = M * v y ^ (a - 1 + b) := by rw [pow_add]
      _ ≤ M * v y ^ (D - 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy1 (by omega)) (by positivity)

theorem w202590 {K : Type*} [Field K] (Ψ : MvPolynomial (Fin 2) ℤ) (x y : K) :
    aeval ![x, y] Ψ = ∑ m ∈ Ψ.support, (Ψ.coeff m : K) * (x ^ m 0 * y ^ m 1) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [Fin.prod_univ_two]

theorem w721704 (Ψ : MvPolynomial (Fin 2) ℤ) :
    (top Ψ).coeff Ψ.totalDegree = (Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) : ℚ) := by
  rw [top, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Polynomial.finsetSum_coeff]
  set D := Ψ.totalDegree
  have w220495 : ∀ d : Fin 2 →₀ ℕ, (algebraMap ℤ (Polynomial ℚ)
      ((homogeneousComponent D Ψ).coeff d) *
        ∏ i, (![1, Polynomial.X] : Fin 2 → Polynomial ℚ) i ^ d i).coeff D =
      if d 1 = D then ((homogeneousComponent D Ψ).coeff d : ℚ) else 0 := by
    intro d
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul]
    rw [show algebraMap ℤ (Polynomial ℚ) ((homogeneousComponent D Ψ).coeff d) =
      Polynomial.C (((homogeneousComponent D Ψ).coeff d : ℤ) : ℚ) by simp,
      Polynomial.coeff_C_mul_X_pow]
    split_ifs with h1 h2 h2 <;> first | rfl | omega
  simp only [w220495]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hs : ∀ d ∈ (homogeneousComponent D Ψ).support, d 1 = D → d = Finsupp.single 1 D := by
    intro d hd h1
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent] at hd
    split_ifs at hd with w795580
    · rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at w795580
      ext i
      fin_cases i <;> simp <;> omega
    · exact absurd rfl hd
  rw [Finset.sum_eq_single (Finsupp.single 1 D)]
  · rw [MvPolynomial.coeff_homogeneousComponent]
    simp [Finsupp.degree_eq_sum]
  · intro d hd w713276
    rw [Finset.mem_filter] at hd
    exact absurd (hs d hd.1 hd.2) w713276
  · intro h
    rw [Finset.mem_filter, not_and] at h
    by_cases hm : Finsupp.single 1 D ∈ (homogeneousComponent D Ψ).support
    · exact absurd (by simp) (h hm)
    · rw [MvPolynomial.notMem_support_iff] at hm
      rw [hm]
      simp

theorem w454066 {K : Type} [Field K] (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ)
    (c : Fin 4 → Fin 3 → ℤ) (s : Fin 4 → K) (b x y : K) (hF : Frame n Ψ c s b x y) :
    Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) ≠ 0 := by
  intro h0
  have htop := w721704 Ψ
  rw [h0, Int.cast_zero] at htop
  have w083233 := hF.inf.1
  by_cases ht : top Ψ = 0
  · rw [ht, Polynomial.natDegree_zero] at w083233
    have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp w083233.symm
    have w783849 : Ψ.coeff 0 = 0 := by
      rw [← w083233, Finsupp.single_zero] at h0
      exact h0
    rw [w783849, map_zero] at hC
    have hirr := hF.w403806
    rw [hC, map_zero] at hirr
    exact not_irreducible_zero hirr
  · have hl := Polynomial.leadingCoeff_ne_zero.mpr ht
    rw [Polynomial.leadingCoeff, w083233, htop] at hl
    exact hl rfl

theorem w154756 {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (e n : ℕ)
    (w573381 : ∀ (s : Finset (Fin 2 →₀ ℕ)) (g : (Fin 2 →₀ ℕ) → K) (B : ℝ), 0 ≤ B →
      (∀ i ∈ s, v (g i) ≤ B) → v (∑ i ∈ s, g i) ≤ (s.card : ℝ) ^ e * B)
    (Ψ : MvPolynomial (Fin 2) ℤ) (hc : ∀ m, v (Ψ.coeff m : K) ≤ (2 ^ n : ℝ) ^ e)
    (w307015 : Ψ.totalDegree ≤ n) (x y : K)
    (w605702 : (Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) : K) ≠ 0) (hΨ : aeval ![x, y] Ψ = 0) :
    max (v y) 1 ≤ (((n : ℝ) + 1) ^ 2 * 2 ^ n) ^ e * max (v x) 1 *
      max (v (Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) : K)⁻¹) 1 := by
  set D := Ψ.totalDegree with hD
  set M := max (v x) 1 with w357003
  set S : ℝ := (((n : ℝ) + 1) ^ 2 * 2 ^ n) ^ e with w677583
  have hM1 : 1 ≤ M := le_max_right _ _
  have w143865 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hS1 : 1 ≤ S := one_le_pow₀ (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith)) (one_le_pow₀ (by norm_num)))
  have w831488 : 1 ≤ max (v (Ψ.coeff (Finsupp.single 1 D) : K)⁻¹) 1 := le_max_right _ _
  have w118738 : M ≤ S * M * max (v (Ψ.coeff (Finsupp.single 1 D) : K)⁻¹) 1 := by
    calc M = 1 * M * 1 := by ring
      _ ≤ _ := by gcongr
  by_cases w167360 : v y ≤ M
  · exact max_le (w167360.trans w118738) (hM1.trans w118738)
  push Not at w167360
  have hy1 : 1 ≤ v y := hM1.trans w167360.le
  have hmem : Finsupp.single (1 : Fin 2) D ∈ Ψ.support := by
    rw [MvPolynomial.mem_support_iff]
    intro h
    apply w605702
    rw [h, Int.cast_zero]
  rw [w202590, ← Finset.add_sum_erase _ _ hmem] at hΨ
  simp only [Finsupp.single_apply, Fin.isValue, one_ne_zero, ↓reduceIte,
    pow_zero, one_mul] at hΨ
  have hT : ∀ m ∈ Ψ.support.erase (Finsupp.single 1 D), m 0 + m 1 ≤ D ∧ m 1 + 1 ≤ D := by
    intro m hm
    have w713276 := Finset.ne_of_mem_erase hm
    have w795580 := w676951 Ψ m (Finset.mem_of_mem_erase hm)
    refine ⟨w795580, ?_⟩
    by_contra hlt
    apply w713276
    ext i
    fin_cases i <;> simp <;> omega
  have hD1 : 1 ≤ D := by
    by_contra h0
    have hR : ∑ m ∈ Ψ.support.erase (Finsupp.single 1 D),
        (Ψ.coeff m : K) * (x ^ m 0 * y ^ m 1) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ absurd (hT m hm).2 (by omega)
    rw [hR, add_zero, show D = 0 by omega, pow_zero, mul_one] at hΨ
    exact w605702 (by rw [show D = 0 by omega]; exact hΨ)
  have hcard : ((Ψ.support.erase (Finsupp.single 1 D)).card : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
    have h1 := Finset.card_erase_le (s := Ψ.support) (a := Finsupp.single 1 D)
    have h2 := w104382 n Ψ w307015
    exact_mod_cast h1.trans h2
  have hR : v (∑ m ∈ Ψ.support.erase (Finsupp.single 1 D), (Ψ.coeff m : K) * (x ^ m 0 * y ^ m 1))
      ≤ S * (M * v y ^ (D - 1)) := by
    have hB : 0 ≤ (2 ^ n : ℝ) ^ e * (M * v y ^ (D - 1)) := by positivity
    refine (w573381 _ _ _ hB fun m hm ↦ ?_).trans ?_
    · rw [map_mul]
      exact mul_le_mul (hc m) (w574170 v x y M D _ _ hM1 (le_max_left _ _) w167360
        (hT m hm).1 (hT m hm).2) (by positivity) (by positivity)
    · rw [w677583, mul_pow, ← mul_assoc]
      gcongr
  have w740422 : 0 < v (Ψ.coeff (Finsupp.single 1 D) : K) := v.pos w605702
  have heq : v (Ψ.coeff (Finsupp.single 1 D) : K) * v y ^ D =
      v (∑ m ∈ Ψ.support.erase (Finsupp.single 1 D), (Ψ.coeff m : K) * (x ^ m 0 * y ^ m 1)) := by
    rw [← map_pow, ← map_mul, eq_neg_of_add_eq_zero_left hΨ, AbsoluteValue.map_neg]
  have w492350 : v y ^ D = v y * v y ^ (D - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hpos : 0 < v y ^ (D - 1) := by positivity
  have key : v (Ψ.coeff (Finsupp.single 1 D) : K) * v y ≤ S * M := by
    have h := heq ▸ hR
    rw [w492350] at h
    nlinarith
  have hinv : v (Ψ.coeff (Finsupp.single 1 D) : K)⁻¹ = (v (Ψ.coeff (Finsupp.single 1 D) : K))⁻¹ :=
    map_inv₀ v _
  rw [max_eq_left hy1]
  calc v y = (v (Ψ.coeff (Finsupp.single 1 D) : K) * v y) *
        (v (Ψ.coeff (Finsupp.single 1 D) : K))⁻¹ := by field_simp
    _ ≤ S * M * (v (Ψ.coeff (Finsupp.single 1 D) : K))⁻¹ := by gcongr
    _ ≤ S * M * max (v (Ψ.coeff (Finsupp.single 1 D) : K)⁻¹) 1 := by
        rw [hinv]
        gcongr
        exact le_max_left _ _

theorem w811767 {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (e : ℕ)
    (w573381 : ∀ (s : Finset (Fin 2 →₀ ℕ)) (g : (Fin 2 →₀ ℕ) → K) (B : ℝ), 0 ≤ B →
      (∀ i ∈ s, v (g i) ≤ B) → v (∑ i ∈ s, g i) ≤ (s.card : ℝ) ^ e * B)
    (A : MvPolynomial (Fin 2) K) (x y : K) :
    max (v (eval ![x, y] A)) 1 ≤ ((A.support.card : ℝ) + 1) ^ e *
      (∏ m ∈ A.support, max (v (A.coeff m)) 1) * max (max (v x) (v y)) 1 ^ A.totalDegree := by
  set N := max (max (v x) (v y)) 1 with w902749
  set P := ∏ m ∈ A.support, max (v (A.coeff m)) 1 with w799076
  have hN1 : 1 ≤ N := le_max_right _ _
  have hP1 : 1 ≤ P := Finset.one_le_prod₀ fun _ _ ↦ le_max_right _ _
  have hc0 : (0 : ℝ) ≤ A.support.card := Nat.cast_nonneg _
  have hc1 : 1 ≤ ((A.support.card : ℝ) + 1) ^ e := one_le_pow₀ (by linarith)
  have hB : 0 ≤ P * N ^ A.totalDegree := by positivity
  have hsum : v (eval ![x, y] A) ≤ (A.support.card : ℝ) ^ e * (P * N ^ A.totalDegree) := by
    rw [MvPolynomial.eval_eq']
    refine w573381 _ _ _ hB fun m hm ↦ ?_
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [map_mul, map_mul, map_pow, map_pow]
    have w795580 := w676951 A m hm
    have w254376 : v x ≤ N := (le_max_left _ _).trans (le_max_left _ _)
    have w328037 : v y ≤ N := (le_max_right _ _).trans (le_max_left _ _)
    calc v (A.coeff m) * (v x ^ m 0 * v y ^ m 1) ≤ P * (N ^ m 0 * N ^ m 1) := by
          gcongr
          exact Finset.le_prod_max_one hm fun m ↦ v (A.coeff m)
      _ = P * N ^ (m 0 + m 1) := by rw [pow_add]
      _ ≤ P * N ^ A.totalDegree :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN1 w795580) (by positivity)
  refine max_le ?_ ?_
  · calc v (eval ![x, y] A) ≤ (A.support.card : ℝ) ^ e * (P * N ^ A.totalDegree) := hsum
      _ ≤ ((A.support.card : ℝ) + 1) ^ e * (P * N ^ A.totalDegree) := by
          gcongr
          linarith
      _ = _ := by ring
  · calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ _ := by
          gcongr
          exact one_le_pow₀ hN1

theorem w563591 (a : ℝ) (ha : 0 ≤ a) (k : ℕ) : max a 1 ^ k = max (a ^ k) 1 := by
  rcases le_total a 1 with h | h
  · rw [max_eq_right h, one_pow, max_eq_right (pow_le_one₀ ha h)]
  · rw [max_eq_left h, max_eq_left (one_le_pow₀ h)]

theorem w980271 {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (e n : ℕ)
    (w573381 : ∀ (s : Finset (Fin 2 →₀ ℕ)) (g : (Fin 2 →₀ ℕ) → K) (B : ℝ), 0 ≤ B →
      (∀ i ∈ s, v (g i) ≤ B) → v (∑ i ∈ s, g i) ≤ (s.card : ℝ) ^ e * B)
    (Ψ : MvPolynomial (Fin 2) ℤ) (hc : ∀ m, v (Ψ.coeff m : K) ≤ (2 ^ n : ℝ) ^ e)
    (w307015 : Ψ.totalDegree ≤ n) (x y : K)
    (w605702 : (Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) : K) ≠ 0) (hΨ : aeval ![x, y] Ψ = 0)
    (A : MvPolynomial (Fin 2) K) :
    max (v (eval ![x, y] A)) 1 ≤ (((A.support.card : ℝ) + 1) *
        (((n : ℝ) + 1) ^ 2 * 2 ^ n) ^ A.totalDegree) ^ e *
      (max (v (x ^ A.totalDegree)) 1 *
        (max (v ((Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) : K)⁻¹ ^ A.totalDegree)) 1 *
          ∏ m ∈ A.support, max (v (A.coeff m)) 1)) := by
  set k := A.totalDegree
  set w : K := (Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) : K)⁻¹
  set T : ℝ := ((n : ℝ) + 1) ^ 2 * 2 ^ n
  set P := ∏ m ∈ A.support, max (v (A.coeff m)) 1
  have w143865 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have w857782 : 1 ≤ T ^ e := one_le_pow₀ (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith)) (one_le_pow₀ (by norm_num)))
  have hy := w154756 v e n w573381 Ψ hc w307015 x y w605702 hΨ
  have hN : max (max (v x) (v y)) 1 ≤ T ^ e * max (v x) 1 * max (v w) 1 := by
    have hM1 : 1 ≤ max (v x) 1 := le_max_right _ _
    have w831488 : 1 ≤ max (v w) 1 := le_max_right _ _
    have w118738 : max (v x) 1 ≤ T ^ e * max (v x) 1 * max (v w) 1 := by
      calc max (v x) 1 = 1 * max (v x) 1 * 1 := by ring
        _ ≤ _ := by gcongr
    refine max_le (max_le ((le_max_left _ _).trans w118738) ((le_max_left _ _).trans hy)) ?_
    exact hM1.trans w118738
  have hloc := w811767 v e w573381 A x y
  have hP1 : 0 ≤ P := by positivity
  calc max (v (eval ![x, y] A)) 1 ≤ ((A.support.card : ℝ) + 1) ^ e * P *
        max (max (v x) (v y)) 1 ^ k := hloc
    _ ≤ ((A.support.card : ℝ) + 1) ^ e * P * (T ^ e * max (v x) 1 * max (v w) 1) ^ k := by
        gcongr
    _ = (((A.support.card : ℝ) + 1) * T ^ k) ^ e *
        (max (v x) 1 ^ k * (max (v w) 1 ^ k * P)) := by
        have h1 : (((A.support.card : ℝ) + 1) * T ^ k) ^ e =
            ((A.support.card : ℝ) + 1) ^ e * T ^ (e * k) := by
          rw [mul_pow, ← pow_mul, mul_comm k e]
        have h2 : (T ^ e * max (v x) 1 * max (v w) 1) ^ k =
            T ^ (e * k) * max (v x) 1 ^ k * max (v w) 1 ^ k := by
          rw [mul_pow, mul_pow, ← pow_mul]
        rw [h1, h2]
        ring
    _ = _ := by
        rw [w563591 _ (v.nonneg x), w563591 _ (v.nonneg w), ← map_pow,
          ← map_pow]

theorem w038165 {K : Type*} [Field K] [Height.AdmissibleAbsValues K] (z : ℤ)
    (hz : z ≠ 0) : Height.mulHeight₁ (z : K) ≤ |(z : ℝ)| ^ Height.totalWeight K := by
  have w922698 : (1 : ℝ) ≤ |(z : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hz
  have h := w340095 (z : K) (∅ : Finset Unit) (fun _ ↦ 0) |(z : ℝ)| (abs_nonneg _)
    (fun v _ ↦ by
      rw [Finset.prod_empty, mul_one]
      exact max_le (w711791 v z) w922698)
    (fun v w573381 ↦ by
      rw [Finset.prod_empty]
      exact max_le (w661805 v (Height.AdmissibleAbsValues.isNonarchimedean v w573381) z)
        le_rfl)
  simpa using h

theorem w100838 {F : Type} [Field F] [NumberField F] (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ)
    (c : Fin 4 → Fin 3 → ℤ) (s : Fin 4 → F) (b x y : F) (hF : Frame n Ψ c s b x y) (J : ℕ)
    (A : MvPolynomial (Fin 2) F) (hA : v364617 n F (fun q => ht q ≤ J) A) :
    logHeight₁ (eval ![x, y] A) ≤
      A.totalDegree * logHeight₁ x + finrank ℚ F * ((w354734 n + 1) ^ 2 * (J + 2 * n + 2)) := by
  classical
  set k := A.totalDegree with hk
  set d := finrank ℚ F with hd
  have w579870 : (0 : ℝ) < d := by exact_mod_cast Module.finrank_pos
  have w895881 : Height.totalWeight F = d := NumberField.totalWeight_eq_finrank F
  have w159236 := w454066 n Ψ c s b x y hF
  set w323161 := Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) with w549541
  have w605702 : (w323161 : F) ≠ 0 := Int.cast_ne_zero.mpr w159236
  have hΨ := hF.point.2.2
  have w307015 := hF.size.1.1
  have w639332 : ∀ m, |(Ψ.coeff m : ℝ)| ≤ 2 ^ n := by
    intro m
    by_cases hm : m ∈ Ψ.support
    · have h1 : (Ψ.coeff m).natAbs ≤ 2 ^ n :=
        (Finset.single_le_sum (f := fun a ↦ (Ψ.coeff a).natAbs) (fun _ _ ↦ Nat.zero_le _)
          hm).trans hF.size.1.2
      have h2 : ((Ψ.coeff m).natAbs : ℝ) = |(Ψ.coeff m : ℝ)| := by simp
      rw [← h2]
      exact_mod_cast h1
    · rw [MvPolynomial.notMem_support_iff.mp hm]
      simp
  set T : ℝ := ((n : ℝ) + 1) ^ 2 * 2 ^ n with hT
  set C : ℝ := ((A.support.card : ℝ) + 1) * T ^ k with hC
  have w819175 : 0 ≤ C := by positivity
  let u : Option (Option (Fin 2 →₀ ℕ)) → F := fun o ↦
    Option.elim o (x ^ k) fun o' ↦ Option.elim o' ((w323161 : F)⁻¹ ^ k) A.coeff
  have w728137 : ∀ f : F → ℝ, ∏ i ∈ Finset.insertNone (Finset.insertNone A.support), f (u i) =
      f (x ^ k) * (f ((w323161 : F)⁻¹ ^ k) * ∏ m ∈ A.support, f (A.coeff m)) := by
    intro f
    simp [Finset.prod_insertNone, u]
  have w137697 := w340095 (eval ![x, y] A) (Finset.insertNone (Finset.insertNone A.support))
    u C w819175
    (fun v _ ↦ by
      rw [w728137 (fun t ↦ max (v t) 1)]
      have h := w980271 v 1 n
        (fun s g B hB h ↦ by
          rw [pow_one]
          calc v (∑ i ∈ s, g i) ≤ ∑ i ∈ s, v (g i) := v.sum_le _ _
            _ ≤ ∑ _i ∈ s, B := Finset.sum_le_sum h
            _ = s.card * B := by rw [Finset.sum_const, nsmul_eq_mul])
        Ψ (fun m ↦ by rw [pow_one]; exact (w711791 v _).trans (w639332 m))
        w307015 x y w605702 hΨ A
      rwa [pow_one] at h)
    (fun v w573381 ↦ by
      rw [w728137 (fun t ↦ max (v t) 1)]
      have hna := Height.AdmissibleAbsValues.isNonarchimedean v w573381
      have h := w980271 v 0 n
        (fun s g B hB h ↦ by
          rw [pow_zero, one_mul]
          exact w791407 v hna s g B hB h)
        Ψ (fun m ↦ by rw [pow_zero]; exact w661805 v hna _)
        w307015 x y w605702 hΨ A
      rwa [pow_zero, one_mul] at h)
  rw [w728137 Height.mulHeight₁, w895881, Height.mulHeight₁_pow, Height.mulHeight₁_pow,
    Height.mulHeight₁_inv] at w137697
  have w119380 : Height.mulHeight₁ (w323161 : F) ≤ |(w323161 : ℝ)| ^ d := by
    have h := w038165 (K := F) w323161 w159236
    rwa [w895881] at h
  have hpos : ∀ t : F, 0 < Height.mulHeight₁ t := Height.mulHeight₁_pos
  have w463900 : logHeight₁ (eval ![x, y] A) ≤ d * Real.log C + (k * logHeight₁ x +
      (k * Real.log (Height.mulHeight₁ (w323161 : F)) +
        ∑ m ∈ A.support, logHeight₁ (A.coeff m))) := by
    have w163632 : 0 < C := by positivity
    rw [Height.logHeight₁_eq_log_mulHeight₁]
    refine (Real.log_le_log (hpos _) w137697).trans (le_of_eq ?_)
    have hp : 0 < ∏ m ∈ A.support, Height.mulHeight₁ (A.coeff m) :=
      Finset.prod_pos fun m _ ↦ hpos _
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
      (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_pow, Real.log_pow, Real.log_prod (fun m _ ↦ (hpos _).ne'),
      Height.logHeight₁_eq_log_mulHeight₁]
    simp only [Height.logHeight₁_eq_log_mulHeight₁]
  have w143865 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hcard : (A.support.card : ℝ) ≤ ((w354734 n : ℝ) + 1) ^ 2 := by
    exact_mod_cast w104382 (w354734 n) A hA.1
  have w352744 : (k : ℝ) ≤ w354734 n := by exact_mod_cast hA.1
  have w203211 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have w555781 : Real.log ((n : ℝ) + 1) ≤ n := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n + 1 by linarith)
    linarith
  have w154330 : Real.log T ≤ 3 * n := by
    rw [hT, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    nlinarith
  have w980973 : Real.log C ≤ A.support.card + 3 * n * k := by
    rw [hC, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < A.support.card + 1 by positivity)
    nlinarith
  have w341834 : Real.log (Height.mulHeight₁ (w323161 : F)) ≤ d * n := by
    have w239942 : (1 : ℝ) ≤ |(w323161 : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs w159236
    have w667311 : |(w323161 : ℝ)| ≤ 2 ^ n := w639332 _
    calc Real.log (Height.mulHeight₁ (w323161 : F)) ≤ Real.log (|(w323161 : ℝ)| ^ d) :=
          Real.log_le_log (hpos _) w119380
      _ = d * Real.log |(w323161 : ℝ)| := Real.log_pow _ _
      _ ≤ d * Real.log (2 ^ n) := by
          gcongr
      _ = d * (n * Real.log 2) := by rw [Real.log_pow]
      _ ≤ d * n :=
          mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _)
  have w959942 : ∑ m ∈ A.support, logHeight₁ (A.coeff m) ≤ A.support.card * (d * J) := by
    have hq : ∀ m ∈ A.support, logHeight₁ (A.coeff m) ≤ d * J := by
      intro m _
      have h : logHeight₁ (A.coeff m) / d ≤ J := hA.2 m
      rw [div_le_iff₀ w579870] at h
      linarith
    calc ∑ m ∈ A.support, logHeight₁ (A.coeff m) ≤ ∑ _m ∈ A.support, (d : ℝ) * J :=
          Finset.sum_le_sum hq
      _ = A.support.card * (d * J) := by rw [Finset.sum_const, nsmul_eq_mul]
  have w632629 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have hX : (A.support.card : ℝ) * (J + 1) + 4 * n * k ≤
      ((w354734 n : ℝ) + 1) ^ 2 * (J + 2 * n + 2) := by
    have hD0 : (0 : ℝ) ≤ w354734 n := Nat.cast_nonneg _
    have e1 := mul_le_mul_of_nonneg_right hcard (by linarith : (0 : ℝ) ≤ J + 1)
    have e2 := mul_le_mul_of_nonneg_left w352744 (by linarith : (0 : ℝ) ≤ 4 * n)
    have w694113 : 4 * (w354734 n : ℝ) ≤ ((w354734 n : ℝ) + 1) ^ 2 := by nlinarith [sq_nonneg ((w354734 n : ℝ) - 1)]
    have w033666 := mul_le_mul_of_nonneg_left w694113 w143865
    nlinarith
  have f1 := mul_le_mul_of_nonneg_left w980973 w579870.le
  have f2 := mul_le_mul_of_nonneg_left w341834 w532320
  have w207706 := mul_le_mul_of_nonneg_left hX w579870.le
  nlinarith

theorem w899807 (n J : ℕ) (hn : 1 ≤ n) :
    v258725 n * (400 * (n + 1) * (w354734 n + 1) ^ 2) * (J + n) + (w354734 n + 1) ^ 2 * (J + 2 * n + 2) ≤
      (J + w354734 n) ^ 6 := by
  have hN : v258725 n ≤ 252 * n ^ 2 := by
    unfold v258725
    nlinarith
  have w547519 : 52 * n ≤ w354734 n := by
    unfold w354734
    rw [mul_pow]
    exact Nat.mul_le_mul (by norm_num) (Nat.le_self_pow (by norm_num) n)
  generalize v258725 n = N at *
  generalize w354734 n = D at *
  have hD1 : 1 ≤ D := by omega
  have h1 : (D + 1) ^ 2 ≤ 4 * D ^ 2 := by nlinarith
  have h3 : 806400 * n ^ 3 + 4 ≤ 6 * D ^ 3 := by
    have hc : (52 * n) ^ 3 ≤ D ^ 3 := Nat.pow_le_pow_left w547519 3
    have hn3 : 1 ≤ n ^ 3 := Nat.one_le_pow _ _ hn
    rw [mul_pow] at hc
    norm_num at hc
    omega
  have h4 : 806400 * n ^ 4 + 8 * n + 8 ≤ D ^ 4 := by
    have hc : (52 * n) ^ 4 ≤ D ^ 4 := Nat.pow_le_pow_left w547519 4
    have w520164 : n ≤ n ^ 4 := Nat.le_self_pow (by norm_num) n
    rw [mul_pow] at hc
    norm_num at hc
    omega
  have hA : N * (400 * (n + 1) * (D + 1) ^ 2) ≤ 806400 * n ^ 3 * D ^ 2 := by
    calc N * (400 * (n + 1) * (D + 1) ^ 2) ≤ (252 * n ^ 2) * (800 * n * (4 * D ^ 2)) :=
          Nat.mul_le_mul hN (Nat.mul_le_mul (by omega) h1)
      _ = 806400 * n ^ 3 * D ^ 2 := by ring
  have w354342 : (J + D) ^ 6 = D ^ 6 + 6 * J * D ^ 5 +
      J ^ 2 * (15 * D ^ 4 + 20 * J * D ^ 3 + 15 * J ^ 2 * D ^ 2 + 6 * J ^ 3 * D + J ^ 4) := by
    ring
  calc N * (400 * (n + 1) * (D + 1) ^ 2) * (J + n) + (D + 1) ^ 2 * (J + 2 * n + 2)
      ≤ 806400 * n ^ 3 * D ^ 2 * (J + n) + 4 * D ^ 2 * (J + 2 * n + 2) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hA) (Nat.mul_le_mul_right _ h1)
    _ = J * D ^ 2 * (806400 * n ^ 3 + 4) + D ^ 2 * (806400 * n ^ 4 + 8 * n + 8) := by ring
    _ ≤ J * D ^ 2 * (6 * D ^ 3) + D ^ 2 * D ^ 4 :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h3) (Nat.mul_le_mul_left _ h4)
    _ = 6 * J * D ^ 5 + D ^ 6 := by ring
    _ ≤ (J + D) ^ 6 := by
        rw [w354342]
        omega

end w258714

theorem w390814 : w777685 := by
  intro F _ _ n Ψ c s b x y w617340 J f Φ _hf hΦ hC hfx
  obtain ⟨A, r, S, w073707, w526915, hr, w264785, hr0, w279961, w618511, hloc⟩ :=
    w258714.w488949 n Ψ c s b x y w617340 J f Φ hΦ hC hfx
  by_cases hα : eval ![x, y] A = 0
  · exact Or.inl (w258714.w625034 n J r x hr w264785 (hr0 hα))
  right
  have hn : 1 ≤ n := (w258714.w798167 n Ψ c s b x y w617340).1
  have hU := w258714.w955602 x (Polynomial.aeval x f) hfx
    (fun v => ∃ q ∈ ({x} : Finset F), 1 < v.valuation F q) (fun v => ∃ q ∈ S, 1 < v.valuation F q)
    (fun v => ∃ i j, (∀ k, v.valuation F (s k) ≤ v.valuation F (s j)) ∧
      v.valuation F (s i / s j) < 1 ∧ WithZero.exp (-7 : ℤ) < v.valuation F (s i / s j))
    (fun v => v.valuation F (eval ![x, y] A) ≤ WithZero.exp (-((v258725 n : ℕ) : ℤ))) (by
      intro v w573381
      by_cases h1 : 1 < v.valuation F x
      · exact Or.inl ⟨x, Finset.mem_singleton_self x, h1⟩
      by_cases h2 : ∃ q ∈ S, 1 < v.valuation F q
      · exact Or.inr (Or.inl h2)
      by_cases h3 : ∃ i j, (∀ k, v.valuation F (s k) ≤ v.valuation F (s j)) ∧
          v.valuation F (s i / s j) < 1 ∧ WithZero.exp (-7 : ℤ) < v.valuation F (s i / s j)
      · exact Or.inr (Or.inr (Or.inl h3))
      refine Or.inr (Or.inr (Or.inr ?_))
      push Not at h2
      exact hloc v h2 (not_lt.mp h1) (w573381.resolve_left h1) h3)
  have h1 := (w258714.w118546
    (fun v => 1 < v.valuation F x ∨ v.valuation F (Polynomial.aeval x f) < 1) {x} s).1
  have h2 := (w258714.w118546
    (fun v => 1 < v.valuation F x ∨ v.valuation F (Polynomial.aeval x f) < 1) S s).1
  have h3 := (w258714.w118546
    (fun v => 1 < v.valuation F x ∨ v.valuation F (Polynomial.aeval x f) < 1) S s).2 w617340.point.1.2.1
  have h4 := w258714.w104284
    (fun v => 1 < v.valuation F x ∨ v.valuation F (Polynomial.aeval x f) < 1) _ hα (v258725 n)
  have h5 := w258714.w100838 n Ψ c s b x y w617340 J A w073707
  have hL := w258714.w899807 n J hn
  rw [Finset.sum_singleton] at h1
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have w911673 : ∑ q ∈ S, logHeight₁ q ≤ S.card * (finrank ℚ F * (J + n)) := by
    have hq : ∀ q ∈ S, logHeight₁ q ≤ finrank ℚ F * (J + n) := by
      intro q hq
      have := w618511 q hq
      unfold ht at this
      rw [div_le_iff₀ hd] at this
      linarith
    calc ∑ q ∈ S, logHeight₁ q ≤ ∑ _q ∈ S, ((finrank ℚ F : ℝ) * (J + n)) := Finset.sum_le_sum hq
      _ = S.card * (finrank ℚ F * (J + n)) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hH : 0 ≤ logHeight₁ x := by
    unfold logHeight₁
    exact Real.log_nonneg (one_le_mulHeight₁ x)
  have hN : (0 : ℝ) ≤ v258725 n := Nat.cast_nonneg _
  have hK : (S.card : ℝ) ≤ 400 * (n + 1) * (w354734 n + 1) ^ 2 := by exact_mod_cast w279961
  have w795580 : ((A.totalDegree : ℕ) : ℝ) + 2 * v258725 n + 1 ≤ v258725 n * f.natDegree := by
    exact_mod_cast w526915
  have hL' : ((v258725 n : ℕ) : ℝ) * (400 * (n + 1) * (w354734 n + 1) ^ 2) * (J + n) +
      (w354734 n + 1) ^ 2 * (J + 2 * n + 2) ≤ (J + w354734 n) ^ 6 := by exact_mod_cast hL
  have w108903 : (0 : ℝ) ≤ J + n := by positivity
  have m1 := mul_le_mul_of_nonneg_left hU hN
  have w066881 := mul_le_mul_of_nonneg_left h1 hN
  have w894543 := mul_le_mul_of_nonneg_left (h2.trans w911673) hN
  have w258653 := mul_le_mul_of_nonneg_left h3 hN
  have w743280 := mul_le_mul_of_nonneg_right w795580 hH
  have w399601 := mul_le_mul_of_nonneg_left hL' hd.le
  have w605206 : (v258725 n : ℝ) * (S.card * (finrank ℚ F * (J + n))) ≤
      finrank ℚ F * ((v258725 n : ℝ) * (400 * (n + 1) * (w354734 n + 1) ^ 2) * (J + n)) := by
    have := mul_le_mul_of_nonneg_left hK (mul_nonneg hN (mul_nonneg hd.le w108903))
    nlinarith
  have key : (v258725 n : ℝ) * v655071 (fun v : HeightOneSpectrum (𝓞 F) =>
      1 < v.valuation F x ∨ v.valuation F (Polynomial.aeval x f) < 1) + (v258725 n + 1) * logHeight₁ x ≤
      v258725 n * w611714 s + v258725 n * f.natDegree * logHeight₁ x +
        finrank ℚ F * ((J + w354734 n) ^ 6) := by
    beta_reduce at m1 w066881 w894543 w258653 h4 ⊢
    linarith
  unfold ht
  apply le_of_mul_le_mul_right _ hd
  have e1 : ∀ t : ℝ, t / (finrank ℚ F : ℝ) * finrank ℚ F = t := fun t => div_mul_cancel₀ t hd.ne'
  have e2 : ((v258725 n : ℝ) * v655071 (fun v : HeightOneSpectrum (𝓞 F) =>
      1 < v.valuation F x ∨ v.valuation F (Polynomial.aeval x f) < 1) / finrank ℚ F +
      (v258725 n + 1) * (logHeight₁ x / finrank ℚ F)) * finrank ℚ F =
      v258725 n * v655071 (fun v : HeightOneSpectrum (𝓞 F) =>
      1 < v.valuation F x ∨ v.valuation F (Polynomial.aeval x f) < 1) + (v258725 n + 1) * logHeight₁ x := by
    field_simp
  have w694113 : ((v258725 n : ℝ) * w611714 s / finrank ℚ F + (J + w354734 n) ^ 6 +
      v258725 n * f.natDegree * (logHeight₁ x / finrank ℚ F)) * finrank ℚ F =
      v258725 n * w611714 s + v258725 n * f.natDegree * logHeight₁ x + finrank ℚ F * ((J + w354734 n) ^ 6) := by
    field_simp
    ring
  rw [e2, w694113]
  exact key

end w439130.w559789.Field
