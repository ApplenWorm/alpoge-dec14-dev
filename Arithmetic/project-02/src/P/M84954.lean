import P.M69287

noncomputable section

namespace w439130.w705092.w113691

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open w439130.w705092.Field w439130.w705092.w541206

namespace w305969

variable {κ : Type} [Field κ]

theorem w245212 {E : Type} [Field E] [Algebra κ E] (R : Subalgebra κ E) {z : E} (h : z ∈ R) :
    IsIntegral R z :=
  isIntegral_algebraMap (R := R) (A := E) (x := ⟨z, h⟩)

theorem w676484 {E : Type} [Field E] [Algebra κ E] (R : Subalgebra κ E) {z : E}
    (hz : IsIntegral R z) (hi : z⁻¹ ∈ R) : z ∈ R := by
  by_cases h0 : z = 0
  · rw [h0]; exact R.zero_mem
  obtain ⟨p, hm, hp⟩ := hz
  rw [hm.as_sum, eval₂_add, eval₂_finsetSum, eval₂_X_pow] at hp
  have hn : p.natDegree ≠ 0 := by
    intro h
    rw [h] at hp
    simp at hp
  have e1 : z ^ p.natDegree * z⁻¹ ^ (p.natDegree - 1) = z := by
    have : z ^ p.natDegree = z ^ (p.natDegree - 1) * z := by rw [← pow_succ]; congr 1; omega
    rw [this, mul_comm (z ^ (p.natDegree - 1)) z, mul_assoc, ← mul_pow, mul_inv_cancel₀ h0,
      one_pow, mul_one]
  have hS : ∀ i ∈ Finset.range p.natDegree,
      eval₂ (algebraMap R E) z (C (p.coeff i) * X ^ i) * z⁻¹ ^ (p.natDegree - 1) =
        algebraMap R E (p.coeff i) * z⁻¹ ^ (p.natDegree - 1 - i) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have e2 : z⁻¹ ^ (p.natDegree - 1) = z⁻¹ ^ i * z⁻¹ ^ (p.natDegree - 1 - i) := by
      rw [← pow_add]; congr 1; omega
    rw [eval₂_mul, eval₂_C, eval₂_X_pow, e2, mul_assoc, ← mul_assoc (z ^ i), ← mul_pow,
      mul_inv_cancel₀ h0, one_pow, one_mul]
  have key : z = -∑ i ∈ Finset.range p.natDegree,
      algebraMap R E (p.coeff i) * z⁻¹ ^ (p.natDegree - 1 - i) := by
    calc z = z ^ p.natDegree * z⁻¹ ^ (p.natDegree - 1) := e1.symm
      _ = _ := by
        rw [eq_neg_of_add_eq_zero_left hp, neg_mul, Finset.sum_mul, Finset.sum_congr rfl hS]
  rw [key]
  exact R.neg_mem (R.sum_mem fun i _ => R.mul_mem (p.coeff i).2 (R.pow_mem hi _))

theorem v165881 {E : Type} [Field E] [Algebra κ E] {t : E} (ht : t ≠ 0) (A : κ[X]) (N : ℕ)
    (hA : A.natDegree ≤ N) : aeval t A / t ^ N ∈ Algebra.adjoin κ {t⁻¹} := by
  have key : ∀ i ∈ Finset.range (N + 1),
      aeval t (monomial i (A.coeff i)) / t ^ N ∈ Algebra.adjoin κ {t⁻¹} := by
    intro i hi
    rw [Finset.mem_range] at hi
    have e : aeval t (monomial i (A.coeff i)) / t ^ N =
        algebraMap κ E (A.coeff i) * t⁻¹ ^ (N - i) := by
      have e2 : t ^ N = t ^ i * t ^ (N - i) := by rw [← pow_add]; congr 1; omega
      rw [aeval_monomial, e2, inv_pow, mul_div_assoc, div_mul_eq_div_div,
        div_self (pow_ne_zero _ ht), one_div]
    rw [e]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
      (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) _)
  have hs := A.as_sum_range' (N + 1) (by omega)
  rw [hs, map_sum, Finset.sum_div]
  exact Subalgebra.sum_mem _ key

theorem w652611 {E : Type} [Field E] [Algebra κ E] {t : E} (ht : Transcendental κ t) :
    t ∉ Algebra.adjoin κ {t⁻¹} := by
  intro h
  have h0 : t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h
  obtain ⟨C', hC⟩ := h
  let _ := invertibleOfNonzero (inv_ne_zero h0)
  have e := eval₂_reflect_mul_pow (algebraMap κ E) t⁻¹ C'.natDegree C' le_rfl
  rw [invOf_eq_inv, inv_inv] at e
  change aeval t⁻¹ C' = t at hC
  rw [← aeval_def, ← aeval_def, hC] at e
  apply ht
  refine ⟨X ^ (C'.natDegree + 1) - reflect C'.natDegree C', fun h => ?_, ?_⟩
  · have := congrArg (fun q => q.coeff (C'.natDegree + 1)) h
    simp only [coeff_sub, coeff_X_pow, ite_true, coeff_reflect, coeff_zero] at this
    rw [revAt_eq_self_of_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)] at this
    simp at this
  · rw [map_sub, map_pow, aeval_X]
    have e' : aeval t (reflect C'.natDegree C') = t ^ (C'.natDegree + 1) := by
      have := congrArg (fun s => s * t ^ C'.natDegree) e
      rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ h0, one_pow, mul_one] at this
      rw [this, pow_succ]; ring
    rw [e', sub_self]

theorem w920920 {E : Type} [Field E] [Algebra κ E] {t : E} (ht : Transcendental κ t) (A : κ[X])
    (N : ℕ) : IsIntegral (Algebra.adjoin κ {t⁻¹}) (aeval t A / t ^ N) ↔ A.natDegree ≤ N := by
  have h0 : t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  refine ⟨fun hI => ?_, fun hA => w245212 _ (v165881 h0 A N hA)⟩
  by_contra hlt
  rw [not_le] at hlt
  have w671926 : A ≠ 0 := by
    rintro rfl
    rw [natDegree_zero] at hlt
    omega
  have hl : A.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr w671926
  have w462571 : t⁻¹ ^ (A.natDegree - 1 - N) ∈ Algebra.adjoin κ {t⁻¹} :=
    Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) _
  have hI2 := hI.mul (w245212 _ w462571)
  have e : aeval t A / t ^ N * t⁻¹ ^ (A.natDegree - 1 - N) =
      aeval t A.eraseLead / t ^ (A.natDegree - 1) + algebraMap κ E A.leadingCoeff * t := by
    have e1 : t ^ A.natDegree = t ^ (A.natDegree - 1) * t := by
      rw [← pow_succ]; congr 1; omega
    have e2 : t ^ (A.natDegree - 1) = t ^ N * t ^ (A.natDegree - 1 - N) := by
      rw [← pow_add]; congr 1; omega
    have w694113 : aeval t A =
        aeval t A.eraseLead + algebraMap κ E A.leadingCoeff * t ^ A.natDegree := by
      conv_lhs => rw [← A.eraseLead_add_C_mul_X_pow]
      rw [map_add, map_mul, aeval_C, map_pow, aeval_X]
    rw [w694113, e1, e2, inv_pow]
    have h1 : t ^ N ≠ 0 := pow_ne_zero _ h0
    have h2 : t ^ (A.natDegree - 1 - N) ≠ 0 := pow_ne_zero _ h0
    field_simp
  rw [e] at hI2
  have hm := v165881 h0 A.eraseLead (A.natDegree - 1) (A.eraseLead_natDegree_le)
  have w568827 : IsIntegral (Algebra.adjoin κ {t⁻¹}) (algebraMap κ E A.leadingCoeff * t) := by
    have := hI2.sub (w245212 _ hm)
    rwa [add_sub_cancel_left] at this
  have w381255 : IsIntegral (Algebra.adjoin κ {t⁻¹}) t := by
    have w033666 : t = algebraMap κ E (A.leadingCoeff⁻¹) * (algebraMap κ E A.leadingCoeff * t) := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hl, map_one, one_mul]
    have := (w245212 _ (Subalgebra.algebraMap_mem _ (A.leadingCoeff⁻¹))).mul w568827
    rwa [← w033666] at this
  exact w652611 ht (w676484 _ w381255 (Algebra.subset_adjoin (Set.mem_singleton _)))

theorem w546601 {K L : Type} [Field K] [Field L] [Algebra K L] {w : L} {h0 : K}
    (hw : w ^ 2 = algebraMap K L h0) (htop : K⟮w⟯ = ⊤) (f : L) :
    ∃ c d : K, f = algebraMap K L c + algebraMap K L d * w := by
  have halg : IsAlgebraic K w := ⟨X ^ 2 - C h0, X_pow_sub_C_ne_zero two_pos h0, by simp [hw]⟩
  have hf : f ∈ Algebra.adjoin K {w} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg, htop]
    trivial
  induction hf using Algebra.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.mp hx]; exact ⟨0, 1, by simp⟩
  | algebraMap r => exact ⟨r, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨c, d, rfl⟩ := hy
    exact ⟨a + c, b + d, by simp only [map_add]; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨c, d, rfl⟩ := hy
    exact ⟨a * c + b * d * h0, a * d + b * c, by
      simp only [map_add, map_mul]
      linear_combination (algebraMap K L b * algebraMap K L d) * hw⟩

theorem v255836 {K L : Type} [Field K] [Field L] [Algebra K L] {w : L}
    (hrank : finrank K L = 2) (htop : K⟮w⟯ = ⊤) {c d : K}
    (h : algebraMap K L c + algebraMap K L d * w = 0) : c = 0 ∧ d = 0 := by
  by_cases hd : d = 0
  · subst hd
    simp only [map_zero, zero_mul, add_zero, map_eq_zero] at h
    exact ⟨h, rfl⟩
  · exfalso
    have hd' : algebraMap K L d ≠ 0 := by simpa using hd
    have hw : w = algebraMap K L (-c / d) := by
      rw [map_div₀, map_neg]
      field_simp
      linear_combination h
    have hb : K⟮w⟯ = ⊥ := IntermediateField.adjoin_simple_eq_bot_iff.mpr
      (hw ▸ IntermediateField.algebraMap_mem _ _)
    rw [htop] at hb
    rw [← IntermediateField.finrank_top', hb, IntermediateField.finrank_bot] at hrank
    omega

section w482450
variable {K : Type} [Field K] [Algebra κ K] {G : κ[X]} {x y : K}

theorem w499261
    (w880662 : ∀ f : K, IsIntegral (Algebra.adjoin κ {x}) f ↔
      ∃ p q : κ[X], f = aeval x p + aeval x q * y)
    {c : K} (h : IsIntegral (Algebra.adjoin κ {x}) (c ^ 2)) :
    ∃ p q : κ[X], c = aeval x p + aeval x q * y :=
  (w880662 c).mp (IsIntegral.of_pow two_pos h)

theorem w948119 (hx : Transcendental κ x) (hy : y ^ 2 = aeval x G)
    (hN2 : ∀ p q : κ[X], aeval x p + aeval x q * y = 0 → p = 0 ∧ q = 0)
    (w880662 : ∀ f : K, IsIntegral (Algebra.adjoin κ {x}) f ↔
      ∃ p q : κ[X], f = aeval x p + aeval x q * y)
    {H : κ[X]} (hH : Squarefree H) (hcop : IsCoprime H G) (h2 : (2 : κ) ≠ 0) {d : K}
    (h : IsIntegral (Algebra.adjoin κ {x}) (d ^ 2 * aeval x H)) :
    ∃ p q : κ[X], d = aeval x p + aeval x q * y := by
  have w152520 : H ≠ 0 := by rintro rfl; exact not_squarefree_zero hH
  have w708344 : aeval x H ≠ 0 := fun h0 => hx ⟨H, w152520, h0⟩
  have w916062 : IsIntegral (Algebra.adjoin κ {x}) (aeval x H) := (w880662 _).mpr ⟨H, 0, by simp⟩
  have h1 : IsIntegral (Algebra.adjoin κ {x}) ((d * aeval x H) ^ 2) := by
    rw [show (d * aeval x H) ^ 2 = d ^ 2 * aeval x H * aeval x H by ring]
    exact h.mul w916062
  obtain ⟨p, q, hpq⟩ := (w880662 _).mp (IsIntegral.of_pow two_pos h1)
  obtain ⟨P, Q, hPQ⟩ := (w880662 _).mp h
  have key : aeval x (p ^ 2 + q ^ 2 * G - H * P) + aeval x (2 * p * q - H * Q) * y = 0 := by
    have e : (d * aeval x H) ^ 2 = aeval x H * (d ^ 2 * aeval x H) := by ring
    rw [hpq, hPQ] at e
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
    linear_combination e - (aeval x q) ^ 2 * hy
  obtain ⟨hA, hB⟩ := hN2 _ _ key
  have hB' : H ∣ p * q := by
    have h3 : H ∣ 2 * (p * q) := ⟨Q, by linear_combination hB⟩
    have hu : IsUnit (2 : κ[X]) := by
      rw [show (2 : κ[X]) = C 2 from (map_ofNat C 2).symm]
      exact isUnit_C.mpr h2.isUnit
    exact hu.dvd_mul_left.mp h3
  have hA' : H ∣ p ^ 2 + q ^ 2 * G := ⟨P, by linear_combination hA⟩
  have w431311 : H ∣ p ^ 4 := by
    have e : p ^ 4 = p ^ 2 * (p ^ 2 + q ^ 2 * G) - (p * q) * (p * q * G) := by ring
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_right hA' _) (dvd_mul_of_dvd_left hB' _)
  have hq4 : H ∣ (q * G) ^ 4 := by
    have e : (q * G) ^ 4 =
        G ^ 2 * (q ^ 2 * G * (p ^ 2 + q ^ 2 * G) - (p * q) * (p * q * G)) := by ring
    rw [e]
    exact dvd_mul_of_dvd_right
      (dvd_sub (dvd_mul_of_dvd_right hA' _) (dvd_mul_of_dvd_left hB' _)) _
  have hp : H ∣ p := (hH.dvd_pow_iff_dvd (by norm_num)).mp w431311
  have hq : H ∣ q := hcop.dvd_of_dvd_mul_right ((hH.dvd_pow_iff_dvd (by norm_num)).mp hq4)
  obtain ⟨p', rfl⟩ := hp
  obtain ⟨q', rfl⟩ := hq
  refine ⟨p', q', mul_right_cancel₀ w708344 ?_⟩
  rw [hpq]
  simp only [map_mul]
  ring

theorem w191613 (hy : y ^ 2 = aeval x G)
    (hN2 : ∀ p q : κ[X], aeval x p + aeval x q * y = 0 → p = 0 ∧ q = 0)
    (w880662 : ∀ f : K, IsIntegral (Algebra.adjoin κ {x}) f ↔
      ∃ p q : κ[X], f = aeval x p + aeval x q * y)
    {H : κ[X]} (hsep : (G * H).Separable) (w626430 : G.natDegree = 3) (w152520 : 0 < H.natDegree)
    (h2 : (2 : κ) ≠ 0) : w703637 2 (aeval x H) := by
  intro n h w143865 hn2 heq
  obtain rfl : n = 1 := by omega
  have hsq : (h ^ 2) ^ 2 = (aeval x H) ^ 2 := by rw [← pow_mul]; simpa using heq
  have key : ∀ e : κ, e ≠ 0 → h ^ 2 = aeval x (C e * H) → False := by
    intro e he hh
    obtain ⟨p, q, rfl⟩ :=
      (w880662 h).mp (IsIntegral.of_pow two_pos ((w880662 _).mpr ⟨C e * H, 0, by simp [hh]⟩))
    have w475049 : aeval x (p ^ 2 + q ^ 2 * G - C e * H) + aeval x (2 * p * q) * y = 0 := by
      rw [← sub_eq_zero] at hh
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat] at hh ⊢
      linear_combination hh - (aeval x q) ^ 2 * hy
    obtain ⟨w303567, w824431⟩ := hN2 _ _ w475049
    have hpq : p * q = 0 := by
      have h5 : (2 : κ[X]) * (p * q) = 0 := by rw [← w824431]; ring
      rcases mul_eq_zero.mp h5 with w911673 | w911673
      · exact absurd w911673 (by
          rw [show (2 : κ[X]) = C 2 from (map_ofNat C 2).symm]
          exact C_ne_zero.mpr h2)
      · exact w911673
    rcases mul_eq_zero.mp hpq with hp | hq
    · subst hp
      have w837062 : H = C e⁻¹ * (q ^ 2 * G) := by
        have h' : q ^ 2 * G = C e * H := by linear_combination w303567
        rw [h', ← mul_assoc, ← C_mul, inv_mul_cancel₀ he, C_1, one_mul]
      have hu : IsUnit G := hsep.squarefree G (mul_dvd_mul_left G ⟨C e⁻¹ * q ^ 2, by
        rw [w837062]; ring⟩)
      rw [natDegree_eq_zero_of_isUnit hu] at w626430
      omega
    · subst hq
      have w837062 : H = C e⁻¹ * p ^ 2 := by
        have h' : p ^ 2 = C e * H := by linear_combination w303567
        rw [h', ← mul_assoc, ← C_mul, inv_mul_cancel₀ he, C_1, one_mul]
      have hu : IsUnit p := (Separable.of_mul_right hsep).squarefree p ⟨C e⁻¹, by rw [w837062]; ring⟩
      rw [w837062, natDegree_C_mul (inv_ne_zero he), natDegree_pow,
        natDegree_eq_zero_of_isUnit hu] at w152520
      omega
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h1
  · exact key 1 one_ne_zero (by simp [h1])
  · exact key (-1) (by norm_num) (by simp [h1])

theorem w194972 {H p q : κ[X]} (hG : G.natDegree = 3) (hH : H ≠ 0) {M : ℕ}
    (h : ((p ^ 2 + q ^ 2 * G) * H).natDegree ≤ M) :
    (p ≠ 0 → 2 * p.natDegree + H.natDegree ≤ M) ∧
      (q ≠ 0 → 2 * q.natDegree + 3 + H.natDegree ≤ M) := by
  have w736210 : G ≠ 0 := by rintro rfl; simp at hG
  have w237790 : ∀ p : κ[X], (p ^ 2).natDegree = 2 * p.natDegree := fun p => by
    rw [natDegree_pow]
  have w926911 : ∀ q : κ[X], q ≠ 0 → (q ^ 2 * G).natDegree = 2 * q.natDegree + 3 := fun q hq => by
    rw [natDegree_mul (pow_ne_zero _ hq) w736210, natDegree_pow, hG]
  by_cases hp : p = 0
  · subst hp
    refine ⟨fun h' => absurd rfl h', fun hq => ?_⟩
    have w423175 : q ^ 2 * G ≠ 0 := mul_ne_zero (pow_ne_zero _ hq) w736210
    rw [zero_pow two_ne_zero, zero_add, natDegree_mul w423175 hH, w926911 q hq] at h
    exact h
  by_cases hq : q = 0
  · subst hq
    refine ⟨fun _ => ?_, fun h' => absurd rfl h'⟩
    rw [zero_pow two_ne_zero, zero_mul, add_zero, natDegree_mul (pow_ne_zero _ hp) hH, w237790] at h
    exact h
  have w713276 : (p ^ 2).natDegree ≠ (q ^ 2 * G).natDegree := by rw [w237790, w926911 q hq]; omega
  have hS : (p ^ 2 + q ^ 2 * G).natDegree = max (2 * p.natDegree) (2 * q.natDegree + 3) ∧
      p ^ 2 + q ^ 2 * G ≠ 0 := by
    rcases lt_or_gt_of_ne w713276 with hl | hl
    · have e := natDegree_add_eq_right_of_natDegree_lt hl
      rw [w237790, w926911 q hq] at hl
      rw [w926911 q hq] at e
      refine ⟨by rw [e]; omega, fun h0 => ?_⟩
      rw [h0, natDegree_zero] at e
      omega
    · have e := natDegree_add_eq_left_of_natDegree_lt hl
      rw [w237790, w926911 q hq] at hl
      rw [w237790] at e
      refine ⟨by rw [e]; omega, fun h0 => ?_⟩
      rw [h0, natDegree_zero] at e
      have : p.natDegree ≠ 0 := by omega
      omega
  rw [natDegree_mul hS.2 hH, hS.1] at h
  exact ⟨fun _ => by omega, fun _ => by omega⟩

theorem w021977 (q S : κ[X]) {M : ℕ} (h : q ≠ 0 → 2 * q.natDegree + S.natDegree ≤ M) :
    (q ^ 2 * S).natDegree ≤ M := by
  by_cases hq : q = 0
  · simp [hq]
  · refine (natDegree_mul_le).trans ?_
    have := natDegree_pow_le (p := q) (n := 2)
    have := h hq
    omega

theorem w138550 (par : w710782) (w635002 : w160444 G x y) (hrank : finrank κ⟮x⟯ K = 2)
    (h2 : (2 : κ) ≠ 0) (P Q : κ[X]) (N : ℕ)
    (h : IsIntegral (Algebra.adjoin κ {x⁻¹}) ((aeval x P + aeval x Q * y) / x ^ N)) :
    (P ^ 2).natDegree ≤ 2 * N ∧ (Q ^ 2 * G).natDegree ≤ 2 * N := by
  set x' := IntermediateField.AdjoinSimple.gen κ x
  have w528709 : algebraMap κ⟮x⟯ K x' = x := IntermediateField.AdjoinSimple.algebraMap_gen κ x
  have hx' : Transcendental κ x' := by
    intro ha
    apply w635002.1
    rw [← w528709]
    exact ha.algHom (IsScalarTower.toAlgHom κ κ⟮x⟯ K)
  have w432456 : v691215 2 (aeval x' G) y := by
    refine ⟨?_, ?_, hrank⟩
    · rw [← aeval_algebraMap_apply, w528709, w635002.2.1]
    · rw [eq_top_iff]
      intro z _
      have hle : κ⟮x, y⟯ ≤ (κ⟮x⟯⟮y⟯).restrictScalars κ := by
        rw [IntermediateField.adjoin_le_iff]
        intro v w573381
        rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars]
        rcases w573381 with rfl | w573381
        · rw [← w528709]; exact IntermediateField.algebraMap_mem _ x'
        · rw [Set.mem_singleton_iff.mp w573381]; exact IntermediateField.mem_adjoin_simple_self _ _
      have hz : z ∈ κ⟮x, y⟯ := by rw [w635002.2.2]; trivial
      exact (IntermediateField.mem_restrictScalars _).mp (hle hz)
  have hP := par κ κ⟮x⟯ K 2 (aeval x' G) x'⁻¹ y ![aeval x' P / x' ^ N, aeval x' Q / x' ^ N]
    (by exact_mod_cast h2) w432456
  have hsum : (∑ i : Fin 2, ![aeval x' P / x' ^ N, aeval x' Q / x' ^ N] i • y ^ (i : ℕ)) =
      (aeval x P + aeval x Q * y) / x ^ N := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.val_zero, Fin.val_one, pow_zero, pow_one, Algebra.smul_def, mul_one, map_div₀, map_pow,
      ← aeval_algebraMap_apply, w528709]
    ring
  have hinv : algebraMap κ⟮x⟯ K x'⁻¹ = x⁻¹ := by rw [map_inv₀, w528709]
  rw [hinv, hsum] at hP
  have h' := hP.mp h
  have i0 := h' 0
  have w674330 := h' 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero,
    Fin.val_one, pow_zero, pow_one, mul_one] at i0 w674330
  have e0 : (aeval x' P / x' ^ N) ^ 2 = aeval x' (P ^ 2) / x' ^ (2 * N) := by
    rw [map_pow, div_pow, ← pow_mul, mul_comm N 2]
  have e1 : (aeval x' Q / x' ^ N) ^ 2 * aeval x' G = aeval x' (Q ^ 2 * G) / x' ^ (2 * N) := by
    rw [map_mul, map_pow, div_pow, ← pow_mul, mul_comm N 2]
    ring
  rw [e0] at i0
  rw [e1] at w674330
  exact ⟨(w920920 hx' _ _).mp i0, (w920920 hx' _ _).mp w674330⟩

end w482450

section w719260
variable {K L : Type} [Field K] [Field L] [Algebra κ K] [Algebra K L] [Algebra κ L]
  [IsScalarTower κ K L] {G H : κ[X]} {x y : K} {w : L}

theorem w015874 [PerfectField κ] (B : w625153) (par : w710782) (h2 : (2 : κ) ≠ 0)
    (hsep : (G * H).Separable) (w626430 : G.natDegree = 3) (w635002 : w160444 G x y)
    (w432456 : v691215 2 (aeval x H) w) (w592256 : Transcendental κ (algebraMap K L x))
    (hfd : FiniteDimensional κ⟮algebraMap K L x⟯ L) (m : ℕ) (f : L) :
    f ∈ w146028 κ (algebraMap K L x) m ↔ ∃ p1 w087246 p2 w105579 : κ[X], p1.natDegree ≤ m ∧
      (w087246 ≠ 0 → 2 * w087246.natDegree + 3 ≤ 2 * m) ∧ (p2 ≠ 0 → 2 * p2.natDegree + H.natDegree ≤ 2 * m) ∧
      (w105579 ≠ 0 → 2 * w105579.natDegree + 3 + H.natDegree ≤ 2 * m) ∧
      f = algebraMap K L (aeval x p1 + aeval x w087246 * y) +
        algebraMap K L (aeval x p2 + aeval x w105579 * y) * w := by
  obtain ⟨-, -, -, w937357, -⟩ := B.closure κ L (algebraMap K L x) w592256 hfd
  rw [w937357]
  obtain ⟨hN1, hN2, hN⟩ := B.normal κ K G x y h2 (Separable.of_mul_left hsep) (by omega) w635002
  have w880662 : ∀ f : K, IsIntegral (Algebra.adjoin κ {x}) f ↔
      ∃ p q : κ[X], f = aeval x p + aeval x q * y := fun f => (hN f).2
  have hx := w635002.1
  have hx0 : x ≠ 0 := fun h => hx (h ▸ isAlgebraic_zero)
  have hy := w635002.2.1
  have hH : Squarefree H := (Separable.of_mul_right hsep).squarefree
  have w152520 : H ≠ 0 := by rintro rfl; exact not_squarefree_zero hH
  have w736210 : G ≠ 0 := by rintro rfl; simp at w626430
  have hcop : IsCoprime H G := (Separable.isCoprime hsep).symm
  have hn2 : ((2 : ℕ) : κ) ≠ 0 := by exact_mod_cast h2
  have parts : ∀ φ c d : K, IsIntegral (Algebra.adjoin κ {algebraMap K L φ})
      (algebraMap K L c + algebraMap K L d * w) ↔ IsIntegral (Algebra.adjoin κ {φ}) (c ^ 2) ∧
        IsIntegral (Algebra.adjoin κ {φ}) (d ^ 2 * aeval x H) := by
    intro φ c d
    have := par κ K L 2 (aeval x H) φ w ![c, d] hn2 w432456
    simp only [Fin.sum_univ_two, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one, Algebra.smul_def] at this
    exact this
  have w235128 : algebraMap K L x⁻¹ = (algebraMap K L x)⁻¹ := map_inv₀ _ _
  have ediv : ∀ c d : K, (algebraMap K L c + algebraMap K L d * w) / (algebraMap K L x) ^ m =
      algebraMap K L (c / x ^ m) + algebraMap K L (d / x ^ m) * w := by
    intro c d
    simp only [map_div₀, map_pow]
    ring
  have e2 : ∀ p2 w105579 : κ[X], ((aeval x p2 + aeval x w105579 * y) / x ^ m) ^ 2 * aeval x H =
      (aeval x ((p2 ^ 2 + w105579 ^ 2 * G) * H) + aeval x (2 * p2 * w105579 * H) * y) / x ^ (2 * m) := by
    intro p2 w105579
    rw [div_pow, ← pow_mul, mul_comm m 2, div_mul_eq_mul_div]
    congr 1
    simp only [map_add, map_mul, map_pow, map_ofNat]
    linear_combination (aeval x w105579 ^ 2 * aeval x H) * hy
  constructor
  · rintro ⟨hI, w513829⟩
    obtain ⟨c, d, rfl⟩ := w546601 w432456.1 w432456.2.1 f
    obtain ⟨hc, hd⟩ := (parts x c d).mp hI
    obtain ⟨p1, w087246, rfl⟩ := w499261 w880662 hc
    obtain ⟨p2, w105579, rfl⟩ := w948119 hx hy hN2 w880662 hH hcop h2 hd
    rw [ediv, ← w235128, parts] at w513829
    obtain ⟨hJ1, hJ2⟩ := w513829
    have hc' := w138550 par w635002 hN1 h2 p1 w087246 m (IsIntegral.of_pow two_pos hJ1)
    rw [e2] at hJ2
    have hd' := (w138550 par w635002 hN1 h2 _ _ (2 * m) hJ2).1
    rw [natDegree_pow] at hd'
    have w484628 := w194972 (M := 2 * m) w626430 w152520 (p := p2) (q := w105579) (by omega)
    refine ⟨p1, w087246, p2, w105579, ?_, ?_, w484628.1, w484628.2, rfl⟩
    · have := hc'.1
      rw [natDegree_pow] at this
      omega
    · intro hq
      have := hc'.2
      rw [natDegree_mul (pow_ne_zero _ hq) w736210, natDegree_pow, w626430] at this
      omega
  · rintro ⟨p1, w087246, p2, w105579, h1, h2', h3, h4, rfl⟩
    refine ⟨(parts x _ _).mpr ⟨((w880662 _).mpr ⟨p1, w087246, rfl⟩).pow 2, (w880662 _).mpr
      ⟨(p2 ^ 2 + w105579 ^ 2 * G) * H, 2 * p2 * w105579 * H, ?_⟩⟩, ?_⟩
    · simp only [map_add, map_mul, map_pow, map_ofNat]
      linear_combination (aeval x w105579 ^ 2 * aeval x H) * hy
    rw [ediv, ← w235128, parts]
    refine ⟨IsIntegral.pow ?_ 2, ?_⟩
    · have s1 := w245212 _ (v165881 hx0 p1 m h1)
      have s2 : IsIntegral (Algebra.adjoin κ {x⁻¹}) (aeval x w087246 / x ^ m * y) := by
        refine IsIntegral.of_pow two_pos ?_
        have w694113 : (aeval x w087246 / x ^ m * y) ^ 2 = aeval x (w087246 ^ 2 * G) / x ^ (2 * m) := by
          rw [mul_pow, div_pow, hy, ← pow_mul, mul_comm m 2, map_mul, map_pow]
          ring
        rw [w694113]
        exact w245212 _ (v165881 hx0 _ _ (w021977 w087246 G (by rw [w626430]; exact h2')))
      have w033666 : (aeval x p1 + aeval x w087246 * y) / x ^ m =
          aeval x p1 / x ^ m + aeval x w087246 / x ^ m * y := by
        ring
      rw [w033666]
      exact s1.add s2
    · rw [e2]
      have w747348 : (p2 ^ 2 * H).natDegree ≤ 2 * m := w021977 p2 H h3
      have w583709 : (w105579 ^ 2 * (G * H)).natDegree ≤ 2 * m :=
        w021977 w105579 (G * H) (by
          intro hq
          have := h4 hq
          have := natDegree_mul_le (p := G) (q := H)
          omega)
      have s1 := w245212 _ (v165881 hx0 _ _ w747348)
      have s2 := w245212 _ (v165881 hx0 _ _ w583709)
      have w624511 : IsIntegral (Algebra.adjoin κ {x⁻¹}) (aeval x (p2 * w105579 * H) / x ^ (2 * m) * y) := by
        refine IsIntegral.of_pow two_pos ?_
        have w574061 : (aeval x (p2 * w105579 * H) / x ^ (2 * m) * y) ^ 2 =
            aeval x (p2 ^ 2 * H) / x ^ (2 * m) * (aeval x (w105579 ^ 2 * (G * H)) / x ^ (2 * m)) := by
          simp only [map_mul, map_pow]
          rw [mul_pow, div_pow, hy]
          ring
        rw [w574061]
        exact s1.mul s2
      have w727708 : (aeval x ((p2 ^ 2 + w105579 ^ 2 * G) * H) + aeval x (2 * p2 * w105579 * H) * y) /
          x ^ (2 * m) =
          aeval x (p2 ^ 2 * H) / x ^ (2 * m) + aeval x (w105579 ^ 2 * (G * H)) / x ^ (2 * m) +
            algebraMap κ K 2 * (aeval x (p2 * w105579 * H) / x ^ (2 * m) * y) := by
        simp only [map_add, map_mul, map_pow, map_ofNat]
        ring
      rw [w727708]
      exact (s1.add s2).add ((w245212 _ (Subalgebra.algebraMap_mem _ _)).mul w624511)

theorem w602033 {p : κ[X]} {n : ℕ} (h : p ≠ 0 → p.natDegree < n) : p ∈ degreeLT κ n := by
  by_cases h0 : p = 0
  · rw [h0]; exact Submodule.zero_mem _
  · exact mem_degreeLT.mpr ((natDegree_lt_iff_degree_lt h0).mp (h h0))

theorem w617943 {p : κ[X]} {n : ℕ} (h : p ∈ degreeLT κ n) (h0 : p ≠ 0) : p.natDegree < n :=
  (natDegree_lt_iff_degree_lt h0).mpr (mem_degreeLT.mp h)

theorem v896824 (d m : ℕ) (hm : d + 3 ≤ 2 * m)
    (hN2 : ∀ p q : κ[X], aeval x p + aeval x q * y = 0 → p = 0 ∧ q = 0)
    (hrank : finrank K L = 2) (htop : K⟮w⟯ = ⊤) (S : Submodule κ L)
    (hS : ∀ f, f ∈ S ↔ ∃ p1 w087246 p2 w105579 : κ[X], p1.natDegree ≤ m ∧
      (w087246 ≠ 0 → 2 * w087246.natDegree + 3 ≤ 2 * m) ∧ (p2 ≠ 0 → 2 * p2.natDegree + d ≤ 2 * m) ∧
      (w105579 ≠ 0 → 2 * w105579.natDegree + 3 + d ≤ 2 * m) ∧
      f = algebraMap K L (aeval x p1 + aeval x w087246 * y) +
        algebraMap K L (aeval x p2 + aeval x w105579 * y) * w) :
    finrank κ S = 4 * m - d := by
  let ev : ∀ (b : L) (n : ℕ), degreeLT κ n →ₗ[κ] L := fun b n =>
    (LinearMap.mulRight κ b) ∘ₗ ((aeval (algebraMap K L x)).toLinearMap ∘ₗ (degreeLT κ n).subtype)
  let Ψ := (ev 1 (m + 1)).coprod ((ev (algebraMap K L y) (m - 1)).coprod
    ((ev w ((2 * m + 2 - d) / 2)).coprod (ev (algebraMap K L y * w) ((2 * m - 1 - d) / 2))))
  have hΨ : ∀ a, Ψ a = algebraMap K L (aeval x (a.1 : κ[X]) + aeval x (a.2.1 : κ[X]) * y) +
      algebraMap K L (aeval x (a.2.2.1 : κ[X]) + aeval x (a.2.2.2 : κ[X]) * y) * w := by
    intro a
    simp only [Ψ, ev, LinearMap.coprod_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
      AlgHom.toLinearMap_apply, Submodule.coe_subtype, map_add, map_mul, aeval_algebraMap_apply]
    ring
  have hinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    rw [hΨ] at ha
    obtain ⟨h1, h2⟩ := v255836 hrank htop ha
    obtain ⟨a1, a2⟩ := hN2 _ _ h1
    obtain ⟨a3, w560602⟩ := hN2 _ _ h2
    exact Prod.ext (Subtype.ext a1) (Prod.ext (Subtype.ext a2)
      (Prod.ext (Subtype.ext a3) (Subtype.ext w560602)))
  have hrange : LinearMap.range Ψ = S := by
    ext f
    rw [LinearMap.mem_range, hS]
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨a.1, a.2.1, a.2.2.1, a.2.2.2, ?_, fun h0 => ?_, fun h0 => ?_, fun h0 => ?_, hΨ a⟩
      · by_cases h0 : (a.1 : κ[X]) = 0
        · rw [h0, natDegree_zero]; omega
        · have := w617943 a.1.2 h0; omega
      · have := w617943 a.2.1.2 h0; omega
      · have := w617943 a.2.2.1.2 h0; omega
      · have := w617943 a.2.2.2.2 h0; omega
    · rintro ⟨p1, w087246, p2, w105579, h1, h2, h3, h4, rfl⟩
      refine ⟨(⟨p1, w602033 fun _ => by omega⟩, ⟨w087246, w602033 fun h0 => ?_⟩,
        ⟨p2, w602033 fun h0 => ?_⟩, ⟨w105579, w602033 fun h0 => ?_⟩), hΨ _⟩
      · have := h2 h0; omega
      · have := h3 h0; omega
      · have := h4 h0; omega
  have hfin : ∀ n, Module.Finite κ (degreeLT κ n) := fun n =>
    Module.Finite.equiv (degreeLTEquiv κ n).symm
  have hfr : ∀ n, finrank κ (degreeLT κ n) = n := fun n =>
    (degreeLTEquiv κ n).finrank_eq.trans (Module.finrank_fin_fun κ)
  rw [← hrange, LinearMap.finrank_range_of_inj hinj]
  simp only [Module.finrank_prod, hfr]
  omega

end w719260

end w305969

theorem w317702 : w229707 := by
  intro B par κ K L _ _ _ _ _ _ _ G H x y w560020 h2 hsep w626430 w152520 w635002
  obtain ⟨hN1, hN2, hN⟩ := B.normal κ K G x y h2 (Separable.of_mul_left hsep) (by omega) w635002
  have w880662 : ∀ f : K, IsIntegral (Algebra.adjoin κ {x}) f ↔
      ∃ p q : κ[X], f = aeval x p + aeval x q * y := fun f => (hN f).2
  refine ⟨w305969.w191613 w635002.2.1 hN2 w880662 hsep w626430 w152520 h2, fun w g w432456 hgen => ?_⟩
  have hX' : algebraMap K L x ∉ (algebraMap κ L).range := by
    rintro ⟨c, hc⟩
    rw [IsScalarTower.algebraMap_apply κ K L] at hc
    apply w635002.1
    rw [← (algebraMap K L).injective hc]
    exact isAlgebraic_algebraMap c
  obtain ⟨w592256, hfd, w000881⟩ := hgen.2 _ hX'
  have hdim : ∀ m, H.natDegree + 3 ≤ 2 * m →
      finrank κ (w146028 κ (algebraMap K L x) m) = 4 * m - H.natDegree := fun m hm =>
    w305969.v896824 H.natDegree m hm hN2 w432456.2.2 w432456.2.1 _
      (fun f => w305969.w015874 B par h2 hsep w626430 w635002 w432456 w592256 hfd m f)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp w000881
  set N := finrank κ⟮algebraMap K L x⟯ L
  have e1 := hM (M + H.natDegree + 3) (by omega)
  have e2 := hM (M + H.natDegree + 3 + 1) (by omega)
  rw [hdim _ (by omega)] at e1
  rw [hdim _ (by omega)] at e2
  have w694113 : (M + H.natDegree + 3 + 1) * N = (M + H.natDegree + 3) * N + N := by ring
  rw [w694113] at e2
  have w215828 : N = 4 := by
    generalize (M + H.natDegree + 3) * N = P at e1 e2
    omega
  rw [w215828] at e1
  omega

end w439130.w705092.w113691
