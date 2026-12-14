module
public import P.M88718

@[expose] public section

noncomputable section
namespace w439130.v648205.w626428
open Polynomial

namespace w644706

theorem w182281 {f : w260135} {lam μ : ℚ} {j : ℕ} (hj : j ∈ (v859438 f lam μ).support) :
    ∃ m₁ : ℕ, (j : ℚ) * lam + m₁ = μ := by
  classical
  rw [Polynomial.mem_support_iff, v859438, Polynomial.finsetSum_coeff] at hj
  obtain ⟨m, hm, w713276⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  rw [Polynomial.coeff_monomial] at w713276
  rw [Finset.mem_filter] at hm
  have h0 : m 0 = j := by
    by_contra h
    exact w713276 (by simp [h])
  exact ⟨m 1, by rw [← hm.2, wt, h0]⟩

theorem w444465 {lam : ℚ} (h : 0 < lam) :
    ∃ P : ℕ, lam * lam.den = P ∧ Nat.Coprime lam.den P ∧ lam.num = P := by
  obtain ⟨P, hP⟩ := Int.eq_ofNat_of_zero_le (Rat.num_pos.mpr h).le
  refine ⟨P, ?_, ?_, hP⟩
  · rw [Rat.mul_den_eq_num, hP]
    rfl
  · have := lam.reduced
    rw [hP] at this
    simpa using this.symm

theorem v745907 {f : w260135} {lam μ : ℚ} {P : ℕ} (hP : lam * lam.den = P)
    (hcop : Nat.Coprime lam.den P) {i s : ℕ} (hi : i ∈ (v859438 f lam μ).support)
    (hj : i + s ∈ (v859438 f lam μ).support) : lam.den ∣ s := by
  obtain ⟨a, ha⟩ := w182281 hi
  obtain ⟨b, hb⟩ := w182281 hj
  have hq : ((s * P + b * lam.den : ℕ) : ℚ) = ((a * lam.den : ℕ) : ℚ) := by
    push_cast at hb ⊢
    linear_combination (lam.den : ℚ) * (hb - ha) - (s : ℚ) * hP
  have hq' : s * P + b * lam.den = a * lam.den := by exact_mod_cast hq
  have hdvd : lam.den ∣ s * P + b * lam.den := ⟨a, by rw [hq', mul_comm]⟩
  exact hcop.dvd_of_dvd_mul_right ((Nat.dvd_add_left (dvd_mul_left _ _)).mp hdvd)

theorem w173283 {E : ℚ[X]} {q t : ℕ} (hq : 0 < q) (w800715 : ∀ d < t, E.coeff d = 0)
    (w217862 : ∀ j, E.coeff (j + t) ≠ 0 → q ∣ j) : ∃ G : ℚ[X], E = X ^ t * expand ℚ q G := by
  obtain ⟨E₁, w371426⟩ : X ^ t ∣ E := Polynomial.X_pow_dvd_iff.mpr w800715
  refine ⟨contract q E₁, ?_⟩
  rw [w371426]
  congr 1
  ext n
  rw [coeff_expand hq, coeff_contract hq.ne']
  split_ifs with h
  · rw [Nat.div_mul_cancel h]
  · by_contra w713276
    apply h
    apply w217862
    rw [w371426, coeff_X_pow_mul]
    exact w713276

theorem w011366 {a : ℝ} (ha : a ≠ 0) {q : ℕ} (hq : 0 < q) :
    (X ^ q - C (a ^ q) : ℝ[X]).rootMultiplicity a ≤ 1 := by
  by_contra h
  rw [not_le, one_lt_rootMultiplicity_iff_isRoot (X_pow_sub_C_ne_zero hq _)] at h
  have h2 := h.2
  simp only [IsRoot, derivative_sub, derivative_C, sub_zero, derivative_X_pow] at h2
  simp [ha, hq.ne'] at h2

theorem w494763 {F : ℝ[X]} (hF : F ≠ 0) {a : ℝ} (h1 : F.rootMultiplicity a ≤ 1) :
    ∀ m : ℕ, (F ^ m).rootMultiplicity a ≤ m
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hF) hF)]
    have := w494763 hF h1 m
    omega

theorem w240937 {H : ℝ[X]} (hH : H ≠ 0) {a : ℝ} (ha : a ≠ 0) {q : ℕ}
    (hq : 0 < q) : (expand ℝ q H).rootMultiplicity a ≤ H.rootMultiplicity (a ^ q) := by
  have hH₁ := eval_divByMonic_pow_rootMultiplicity_ne_zero (a ^ q) hH
  have hfac := pow_mul_divByMonic_rootMultiplicity_eq H (a ^ q)
  have w354342 : expand ℝ q H = (X ^ q - C (a ^ q)) ^ H.rootMultiplicity (a ^ q) *
      expand ℝ q (H /ₘ (X - C (a ^ q)) ^ H.rootMultiplicity (a ^ q)) := by
    conv_lhs => rw [← hfac]
    rw [map_mul, map_pow, map_sub, expand_X, expand_C]
  have w713276 : expand ℝ q H ≠ 0 := (expand_ne_zero hq).mpr hH
  rw [w354342] at w713276 ⊢
  rw [rootMultiplicity_mul w713276, rootMultiplicity_eq_zero (p := expand ℝ q _), add_zero]
  · exact w494763 (X_pow_sub_C_ne_zero hq _) (w011366 ha hq) _
  · simpa [IsRoot] using hH₁

theorem w834320 {b : ℝ} (hb : IsIntegral ℚ b) :
    ∀ (k : ℕ) (G : ℚ[X]), G ≠ 0 → k ≤ (G.map (algebraMap ℚ ℝ)).rootMultiplicity b →
      minpoly ℚ b ^ k ∣ G
  | 0, _, _, _ => by simp
  | k + 1, G, hG, hk => by
    have w723505 : G.map (algebraMap ℚ ℝ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap ℚ ℝ).injective).mpr hG
    have w432456 : aeval b G = 0 := by
      have h0 : 0 < (G.map (algebraMap ℚ ℝ)).rootMultiplicity b := by omega
      rw [rootMultiplicity_pos w723505] at h0
      rwa [aeval_def, eval₂_eq_eval_map]
    obtain ⟨G₁, rfl⟩ := minpoly.dvd ℚ b w432456
    have hG₁ : G₁ ≠ 0 := right_ne_zero_of_mul hG
    have hsep : (minpoly ℚ b).Separable :=
      PerfectField.separable_of_irreducible (minpoly.irreducible hb)
    have h1 := rootMultiplicity_le_one_of_separable (hsep.map (f := algebraMap ℚ ℝ)) b
    rw [Polynomial.map_mul, rootMultiplicity_mul (by rwa [← Polynomial.map_mul])] at hk
    rw [pow_succ']
    exact mul_dvd_mul_left _ (w834320 hb k G₁ hG₁ (by omega))

theorem w777657 {lam μ : ℚ} {P q t D k d M₁ M₂ : ℕ} (w740422 : 0 < lam) (w585435 : lam ≤ 1)
    (hP : lam * q = P) (hq : 0 < q) (hcop : Nat.Coprime q P) (hk : 1 ≤ k) (hd : 1 ≤ d)
    (w469865 : P = 1 → 2 ≤ d)
    (w453312 : k * d ≤ D) (h₁ : (t : ℚ) * lam + M₁ = μ) (h₂ : ((t + D * q : ℕ) : ℚ) * lam + M₂ = μ) :
    lam + k * (1 + lam) < μ ∨ (lam = 2 / 3 ∧ μ = 4 ∧ k = 2) ∨
      (lam = 1 ∧ μ = 2 * k + 1 ∧ (d = 2 ∨ d = 3)) ∨ (lam = 1 ∧ μ = 2 * k ∧ 2 ≤ k ∧ d = 2) ∨
      (μ = 2 ∧ k = 1 ∧ t = 0) := by
  have hM : ((M₁ : ℕ) : ℚ) = ((D * P + M₂ : ℕ) : ℚ) := by
    push_cast at h₂ ⊢
    linear_combination (h₁ - h₂) + (D : ℚ) * hP
  have w509288 : M₁ = D * P + M₂ := by exact_mod_cast hM
  have w513159 : P * k * d ≤ M₁ := by
    have : k * d * P ≤ D * P := Nat.mul_le_mul_right _ w453312
    rw [w509288]
    calc P * k * d = k * d * P := by ring
      _ ≤ D * P + M₂ := by omega
  have w071167 : (0 : ℚ) < q := by exact_mod_cast hq
  have hP1 : 1 ≤ P := by
    have : (0 : ℚ) < P := by rw [← hP]; positivity
    have : 0 < P := by exact_mod_cast this
    omega
  have w158248 : P ≤ q := by
    have : (P : ℚ) ≤ q := by rw [← hP]; nlinarith
    exact_mod_cast this
  have w313712 : lam = 1 → P = 1 ∧ q = 1 := by
    intro h
    rw [h, one_mul] at hP
    have w681560 : q = P := by exact_mod_cast hP
    rw [w681560] at hcop ⊢
    have h1 : P = 1 := by simpa [Nat.Coprime] using hcop
    exact ⟨h1, h1⟩
  have w925812 : 2 ≤ P * d := by
    rcases Nat.lt_or_ge P 2 with h | h
    · have w934190 : P = 1 := by omega
      have := w469865 w934190
      rw [w934190]
      omega
    · nlinarith
  have w699658 : (1 : ℚ) ≤ k := by exact_mod_cast hk
  rcases Nat.eq_zero_or_pos t with ht | ht
  · subst ht
    have hμ : μ = M₁ := by rw [← h₁]; push_cast; ring
    rcases (show 2 * k + 2 ≤ M₁ ∨ M₁ = 2 * k + 1 ∨ M₁ ≤ 2 * k by omega) with h | h | h
    · left
      have : ((2 * k + 2 : ℕ) : ℚ) ≤ M₁ := by exact_mod_cast h
      push_cast at this
      rw [hμ]
      nlinarith
    · rcases w585435.lt_or_eq with hlt | heq
      · left
        have : ((M₁ : ℕ) : ℚ) = ((2 * k + 1 : ℕ) : ℚ) := by rw [h]
        push_cast at this
        rw [hμ, this]
        nlinarith
      · obtain ⟨hP', -⟩ := w313712 heq
        have hd' := w469865 hP'
        rw [hP', one_mul] at w513159
        have w999239 : d ≤ 3 := by
          by_contra h4
          have : k * 4 ≤ k * d := Nat.mul_le_mul_left _ (by omega)
          omega
        right; right; left
        refine ⟨heq, ?_, by omega⟩
        rw [hμ, h]
        push_cast
        ring
    · have w771971 : P * d ≤ 2 := by
        have : P * d * k ≤ 2 * k := by
          calc P * d * k = P * k * d := by ring
            _ ≤ 2 * k := w513159.trans h
        exact Nat.le_of_mul_le_mul_right this hk
      have w844901 : P * d = 2 := by omega
      have hM2 : M₁ = 2 * k := by
        have : P * k * d = 2 * k := by
          calc P * k * d = P * d * k := by ring
            _ = 2 * k := by rw [w844901]
        omega
      have w989617 : μ = 2 * k := by rw [hμ, hM2]; push_cast; ring
      rcases Nat.lt_or_ge k 2 with w053627 | w053627
      · have w578897 : k = 1 := by omega
        right; right; right; right
        refine ⟨?_, w578897, rfl⟩
        rw [w989617, w578897]
        norm_num
      · have w449526 : (2 : ℚ) ≤ k := by exact_mod_cast w053627
        have hcases : (P = 1 ∧ d = 2) ∨   (P = 2 ∧ d = 1) := by
          rcases Nat.lt_or_ge P 2 with    h | h
          · left
            have hP' : P = 1 := by omega
            rw [hP'] at w844901
            omega
          · right
            have w110546 : d ≤ 1 := by nlinarith
            have w579870 : d ≠ 0 := by rintro rfl; simp at w844901
            have w223204 : d = 1 := by omega
            rw [w223204] at w844901
            omega
        rcases hcases with ⟨hP', hd'⟩ |   ⟨hP', hd'⟩
        · rcases w585435.lt_or_eq with hlt | heq
          · left
            have w423175 : 2 ≤ q := by
              by_contra h2
              have w094685 : q = 1 := by omega
              rw [w094685, hP'] at hP
              push_cast at hP
              linarith
            have w937475 : (2 : ℚ) ≤ q := by exact_mod_cast w423175
            rw [hP'] at hP
            push_cast at hP
            have w354342 : (lam + k * (1 + lam)) * q = 1 + k * q + k := by
              linear_combination (1 + (k  : ℚ)) * hP
            refine lt_of_mul_lt_mul_right ?_ w071167.le
            rw [w354342, w989617]
            nlinarith
          · right; right; right; left
            exact ⟨heq, w989617, w053627, hd'⟩
        · have hq3 : 3 ≤ q := by
            have w423175 : q ≠ 2 := by
              rintro rfl
              rw [hP'] at hcop
              norm_num at hcop
            omega
          rw [hP'] at hP
          push_cast at hP
          by_cases hc : q = 3 ∧ k = 2
          · obtain ⟨w620425, w396551⟩ := hc
            right; left
            refine ⟨?_, ?_, w396551⟩
            · rw [w620425] at hP
              push_cast at hP
              linarith
            · rw [w989617, w396551]
              norm_num
          · left
            have w649193 : 2 * k + 3 ≤ k * q := by
              rcases (show q = 3 ∨ 4 ≤    q by omega) with h3 | h4
              · have : k ≠ 2 := fun hk'   => hc ⟨h3, hk'⟩
                rw [h3]
                omega
              · nlinarith
            have w531967 : ((2 * k + 3 : ℕ) : ℚ) ≤ ((k * q : ℕ) : ℚ) := by exact_mod_cast w649193
            push_cast at w531967
            have w354342 : (lam + k * (1 + lam)) * q = 2 + k * q + 2 * k := by
              linear_combination (1 + (k  : ℚ)) * hP
            refine lt_of_mul_lt_mul_right ?_ w071167.le
            rw [w354342, w989617]
            nlinarith
  · have w351318 : (1 : ℚ) ≤ t := by exact_mod_cast ht
    have hμ : lam + M₁ ≤ μ := by rw   [← h₁]; nlinarith
    rcases w585435.lt_or_eq with hlt  | heq
    · left
      have w186242 : 2 * k ≤ M₁ := by
        have : 2 * k ≤ P * k * d :=   by
          calc 2 * k ≤ P * d * k :=   Nat.mul_le_mul_right _ w925812
            _ = P * k * d := by ring
        omega
      have : ((2 * k : ℕ) : ℚ) ≤ M₁   := by exact_mod_cast w186242
      push_cast at this
      nlinarith
    · obtain ⟨hP', -⟩ := w313712 heq
      have hd' := w469865 hP'
      rw [hP', one_mul] at w513159
      rw [heq] at hμ
      rcases (show d = 2 ∨ 3 ≤ d by   omega) with w973044 | w999239
      · rw [w973044] at w513159
        have : ((k * 2 : ℕ) : ℚ) ≤    M₁ := by exact_mod_cast w513159
        push_cast at this
        rcases (show 1 + (2 * k :     ℚ) < μ ∨ μ = 1 + 2 * k by
            rcases lt_or_eq_of_le     (show 1 + (2 * k : ℚ) ≤ μ by linarith) with h | h
            · exact Or.inl h
            · exact Or.inr h.symm)    with h | h
        · left
          rw [heq]
          linarith
        · right; right; left
          exact ⟨heq, by rw [h]; ring, Or.inl w973044⟩
      · left
        have w055344 : 3 * k ≤ M₁ := by
          have : k * 3 ≤ k * d :=     Nat.mul_le_mul_left _ w999239
          omega
        have : ((3 * k : ℕ) : ℚ) ≤    M₁ := by exact_mod_cast w055344
        push_cast at this
        rw [heq]
        linarith

end w644706

open w644706 in
theorem w576438 : w558872 := by
  intro f lam μ a _ w740422 w585435 ha0 hk hnot
  have w435225 : (v859438 f lam μ).map (algebraMap ℚ ℝ) ≠ 0 := by
    intro h
    simp [v490912, h] at hk
  have hE : v859438 f lam μ ≠ 0 := fun h => w435225 (by simp [h])
  obtain ⟨P, hP, hcop, hnum⟩ := w444465 w740422
  have hq : 0 < lam.den := lam.den_pos
  obtain ⟨G, hG⟩ := w173283 (E := v859438 f lam μ) (t := (v859438 f lam μ).natTrailingDegree)
    hq (fun _ hd => coeff_eq_zero_of_lt_natTrailingDegree hd)
    (fun j hj => v745907 hP hcop (natTrailingDegree_mem_support_of_nonzero hE)
      (by rw [add_comm]; exact Polynomial.mem_support_iff.mpr hj))
  have w736210 : G ≠ 0 := by
    rintro rfl
    simp only [map_zero, mul_zero] at hG
    exact hE hG
  have w118692 : G.map (algebraMap ℚ ℝ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ ℝ).injective).mpr w736210
  have w009056 : v490912 f lam μ a ≤ (G.map (algebraMap ℚ ℝ)).rootMultiplicity (a ^ lam.den) := by
    have w728137 : (X ^ (v859438 f lam μ).natTrailingDegree * expand ℝ lam.den (G.map (algebraMap ℚ ℝ)) :
        ℝ[X]) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) ((expand_ne_zero hq).mpr w118692)
    have w098827 : v490912 f lam μ a = ((v859438 f lam μ).map (algebraMap ℚ ℝ)).rootMultiplicity a := rfl
    rw [w098827]
    conv_lhs => rw [hG]
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, map_expand,
      rootMultiplicity_mul w728137, rootMultiplicity_eq_zero (p := X ^ _) (by simp [IsRoot, ha0.ne']),
      zero_add]
    exact w240937 w118692 ha0.ne' hq
  have w432456 : aeval (a ^ lam.den) G = 0 := by
    have h0 : 0 < (G.map (algebraMap ℚ ℝ)).rootMultiplicity (a ^ lam.den) := by omega
    rw [rootMultiplicity_pos w118692] at h0
    rwa [aeval_def, eval₂_eq_eval_map]
  have hint : IsIntegral ℚ (a ^ lam.den) := IsAlgebraic.isIntegral ⟨G, w736210, w432456⟩
  have w110546 : 1 ≤ (minpoly ℚ (a ^ lam.den)).natDegree := minpoly.natDegree_pos hint
  have w453312 : v490912 f lam μ a * (minpoly ℚ (a ^ lam.den)).natDegree ≤ G.natDegree := by
    have hdvd := w834320 hint _ G w736210 w009056
    have := natDegree_le_of_dvd hdvd w736210
    rwa [natDegree_pow] at this
  have w469865 : P = 1 → 2 ≤ (minpoly ℚ (a ^ lam.den)).natDegree := by
    intro hP1
    by_contra hlt
    have hd : (minpoly ℚ (a ^ lam.den)).natDegree = 1 := by omega
    obtain ⟨r, hr⟩ := minpoly.natDegree_eq_one_iff.mp hd
    exact hnot ⟨by rw [hnum, hP1]; rfl, r, hr.symm⟩
  have hn : (v859438 f lam μ).natDegree =
      (v859438 f lam μ).natTrailingDegree + G.natDegree * lam.den := by
    conv_lhs => rw [hG]
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) ((expand_ne_zero hq).mpr w736210), natDegree_X_pow,
      natDegree_expand]
  obtain ⟨M₁, hM₁⟩ := w182281 (natTrailingDegree_mem_support_of_nonzero hE)
  obtain ⟨M₂, hM₂⟩ := w182281 (natDegree_mem_support_of_nonzero hE)
  rw [hn] at hM₂
  rcases w777657 w740422 w585435 hP hq hcop hk w110546 w469865 w453312 hM₁ hM₂ with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · obtain ⟨h1, h2, h3⟩ := h
    have hden : lam.den = 1 := by rw [h1]; rfl
    rw [hden, pow_one] at h3
    exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))
  · obtain ⟨h1, h2, h3, h4⟩ := h
    have hden : lam.den = 1 := by rw [h1]; rfl
    rw [hden, pow_one] at h4
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

end w439130.v648205.w626428
