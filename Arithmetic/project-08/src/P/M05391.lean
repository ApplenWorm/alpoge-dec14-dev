module
public import P.M05031

@[expose] public section

namespace w387988

open w351061 PowerSeries WeierstrassCurve

private lemma w530831 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (j₀ : ℤ)
    (t : R) : (w362772 j₀ t).map f = w362772 j₀ (f t) := by
  unfold w362772
  split_ifs <;> ext <;> simp [WeierstrassCurve.map, map_ofNat]

private lemma w009617 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (W : WeierstrassCurve R) (x : R) : w526547 (W.map f) (f x) = f (w526547 W x) := by
  simp [w526547, map_b₂, map_b₄, map_b₆, map_ofNat]

open Classical in
private lemma w938840 {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ)
    (P : W.toAffine.Point) (xs : ℕ → F) (hxs : ∀ k ∈ Finset.Ico 1 p, (k • P).xRep 0 = xs k)
    (hΔ : W.Δ ≠ 0) (hp : 0 < p) :
    w213862 W p P * W.Δ ^ p =
      (W.c₄ + 120 * ∑ k ∈ Finset.Ico 1 p, (6 * xs k ^ 2 + W.b₂ * xs k + W.b₄)) ^ 3 *
        (∏ k ∈ Finset.Ico 1 p, w526547 W (xs k)) ^ 2 := by
  unfold w213862 w546650
  rw [Finset.sum_congr rfl fun k hk => by rw [hxs k hk],
    Finset.prod_congr rfl fun k hk => by rw [hxs k hk]]
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  field_simp
  ring

private lemma w162593 (K : Type) [Field K] [CharZero K] (j₀ : ℤ) :
    (w362772 j₀ (0 : K)).Δ ≠ 0 := by
  unfold w362772
  split_ifs <;> simp [WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]

open Classical in
private lemma w348370 {K : Type} [Field K] [CharZero K] (j₀ : ℤ) (p : ℕ)
    (hp : 0 < p) (T : (w529820 K j₀).toAffine.Point)
    (T₀ : (w362772 j₀ (0 : K)).toAffine.Point) (xs : ℕ → K⟦X⟧)
    (hxs : ∀ k ∈ Finset.Ico 1 p, (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K (xs k))
    (w160204 : ∀ k ∈ Finset.Ico 1 p, constantCoeff (xs k) = (k • T₀).xRep 0) (J : K⟦X⟧)
    (w513829 : w213862 (w529820 K j₀) p T = HahnSeries.ofPowerSeries ℤ K J) :
    constantCoeff J = w213862 (w362772 j₀ (0 : K)) p T₀ := by
  set ψ := HahnSeries.ofPowerSeries ℤ K
  set W₀ : WeierstrassCurve K⟦X⟧ := w362772 j₀ (X : K⟦X⟧)
  have hE : w529820 K j₀ = W₀.map ψ := by
    rw [w530831, HahnSeries.ofPowerSeries_X]
  have w636585 : w362772 j₀ (0 : K) = W₀.map constantCoeff := by
    rw [w530831, constantCoeff_X]
  have w826227 : constantCoeff W₀.Δ ≠ 0 := by
    rw [← map_Δ, ← w636585]; exact w162593 K j₀
  have w517226 : W₀.Δ ≠ 0 := fun h => w826227 (by rw [h, map_zero])
  have hc₄ : (w529820 K j₀).c₄ = ψ W₀.c₄ := by rw [hE, map_c₄]
  have hb₂ : (w529820 K j₀).b₂ = ψ W₀.b₂ := by rw [hE, map_b₂]
  have w207071 : (w529820 K j₀).b₄ = ψ W₀.b₄ := by rw [hE, map_b₄]
  have hΔ : (w529820 K j₀).Δ = ψ W₀.Δ := by rw [hE, map_Δ]
  have htc : ∀ x, w526547 (w529820 K j₀) (ψ x) = ψ (w526547 W₀ x) := by
    intro x; rw [hE, w009617]
  have w941967 : ψ W₀.Δ ≠ 0 := by
    rw [ne_eq, ← map_zero ψ]
    exact fun h => w517226 (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K) h)
  have hL := w938840 (w529820 K j₀) p T (fun k => ψ (xs k)) hxs
    (by rw [hΔ]; exact w941967) hp
  rw [w513829, hc₄, hb₂, w207071, hΔ, Finset.prod_congr rfl fun k _ => htc (xs k)] at hL
  have hN : J * W₀.Δ ^ p = (W₀.c₄ + 120 * ∑ k ∈ Finset.Ico 1 p,
      (6 * xs k ^ 2 + W₀.b₂ * xs k + W₀.b₄)) ^ 3 *
        (∏ k ∈ Finset.Ico 1 p, w526547 W₀ (xs k)) ^ 2 := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    simpa [map_mul, map_pow, map_add, map_sum, map_prod, map_ofNat] using hL
  have hc := congrArg constantCoeff hN
  simp only [map_mul, map_pow, map_add, map_sum, map_prod, map_ofNat] at hc
  have hR := w938840 (w362772 j₀ (0 : K)) p T₀ (fun k => constantCoeff (xs k))
    (fun k hk => (w160204 k hk).symm) (w162593 K j₀) hp
  have w222918 : (w362772 j₀ (0 : K)).c₄ = constantCoeff W₀.c₄ := by rw [w636585, map_c₄]
  have w252442 : (w362772 j₀ (0 : K)).b₂ = constantCoeff W₀.b₂ := by rw [w636585, map_b₂]
  have w112332 : (w362772 j₀ (0 : K)).b₄ = constantCoeff W₀.b₄ := by rw [w636585, map_b₄]
  have w509699 : (w362772 j₀ (0 : K)).Δ = constantCoeff W₀.Δ := by rw [w636585, map_Δ]
  have w414237 : ∀ x, w526547 (w362772 j₀ (0 : K)) (constantCoeff x) =
      constantCoeff (w526547 W₀ x) := by
    intro x; rw [w636585, w009617]
  rw [w222918, w252442, w112332, w509699, Finset.prod_congr rfl fun k _ => w414237 (xs k)] at hR
  exact mul_right_cancel₀ (pow_ne_zero p w826227) (hc.trans hR.symm)

private lemma w891211 (K : Type) [Field K] [CharZero K] (j₀ : ℤ) :
    (w362772 j₀ (X : K⟦X⟧)).Δ ≠ 0 := by
  intro h
  apply w162593 K j₀
  have e : w362772 j₀ (0 : K) = (w362772 j₀ (X : K⟦X⟧)).map constantCoeff := by
    rw [w530831, constantCoeff_X]
  rw [e, map_Δ, h, map_zero]

private lemma w797168 (K : Type) [Field K] (j₀ : ℤ) :
    w529820 K j₀ = (w362772 j₀ (X : K⟦X⟧)).map (HahnSeries.ofPowerSeries ℤ K) := by
  rw [w530831, HahnSeries.ofPowerSeries_X]

private lemma w563855 {K : Type} [Field K] [CharZero K] (j₀ : ℤ) (S : K⟦X⟧)
    (h : (w362772 j₀ (X : K⟦X⟧)).c₄ ^ 3 = (S + (j₀ : K⟦X⟧)) * (w362772 j₀ (X : K⟦X⟧)).Δ) :
    w420111 (w529820 K j₀) - (j₀ : LaurentSeries K) = HahnSeries.ofPowerSeries ℤ K S := by
  have hΔ : HahnSeries.ofPowerSeries ℤ K (w362772 j₀ (X : K⟦X⟧)).Δ ≠ 0 := by
    rw [ne_eq, ← map_zero (HahnSeries.ofPowerSeries ℤ K)]
    exact fun h' => w891211 K j₀
      (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K) h')
  unfold w420111
  rw [w797168, map_c₄, map_Δ, sub_eq_iff_eq_add, div_eq_iff hΔ, ← map_pow, h,
    map_mul, map_add, map_intCast]

private lemma w757340 (K : Type) [Field K] [CharZero K] :
    w420111 (w529820 K 1728) - ((1728 : ℤ) : LaurentSeries K) =
      HahnSeries.ofPowerSeries ℤ K ((1728 : K) • (X ^ 2 * (1 - X ^ 2)⁻¹)) := by
  apply w563855
  have w573381 : (1 - X ^ 2 : K⟦X⟧) * (1 - X ^ 2)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  simp only [w362772, ite_true, WeierstrassCurve.c₄, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈,
    smul_eq_C_mul, map_ofNat]
  push_cast
  linear_combination (-(2176782336 : K⟦X⟧) * X ^ 2) * w573381

private lemma w711134 (K : Type) [Field K] [CharZero K] :
    w420111 (w529820 K 0) - ((0 : ℤ) : LaurentSeries K) =
      HahnSeries.ofPowerSeries ℤ K ((-1728 : K) • (X ^ 3 * (1 - X ^ 3)⁻¹)) := by
  apply w563855
  have w573381 : (1 - X ^ 3 : K⟦X⟧) * (1 - X ^ 3)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  simp only [w362772, show ((0 : ℤ) = 1728) = False by decide, ite_false,
    WeierstrassCurve.c₄, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈, smul_eq_C_mul, map_neg, map_ofNat]
  push_cast
  linear_combination (-(2176782336 : K⟦X⟧) * X ^ 3) * w573381

private lemma w686785 {K : Type} [Field K] (J : K⟦X⟧) (ζ : K) (e : ℕ) (he : e ≠ 0)
    (j : K) (w513829 : rescale ζ J = J) (hζ : ∀ n, ¬ e ∣ n → ζ ^ n ≠ 1) (h0 : constantCoeff J = j) :
    J - C j =
      (PowerSeries.mk fun m => if m = 0 then 0 else coeff (e * m) J).subst ((X : K⟦X⟧) ^ e) := by
  ext n
  rw [coeff_subst_X_pow he, map_sub, coeff_C]
  by_cases hn : e ∣ n
  · obtain ⟨m, rfl⟩ := hn
    rw [ite_eq_left_of_eq_true _ _ (eq_true (dvd_mul_right e m)), coeff_mk,
      Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero he)]
    by_cases hm : m = 0
    · subst hm; simp [h0]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hm),
        ite_eq_right_of_eq_false _ _ (eq_false (mul_ne_zero he hm)), sub_zero]
      rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hn),
      ite_eq_right_of_eq_false _ _ (eq_false (fun h : n = 0 => hn (h ▸ dvd_zero e))), sub_zero]
    have h1 := congrArg (coeff n) w513829
    rw [coeff_rescale] at h1
    have h2 : (ζ ^ n - 1) * coeff n J = 0 := by rw [sub_mul, h1]; ring
    exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr (hζ n hn))

private lemma w562233 {K : Type} [Field K] (φ : K⟦X⟧) (μ : ℕ) :
    φ = (trunc μ φ : K⟦X⟧) + X ^ μ * PowerSeries.mk fun n => coeff (n + μ) φ := by
  ext n
  rw [map_add, Polynomial.coeff_coe, coeff_trunc, coeff_X_pow_mul', coeff_mk]
  by_cases h : n < μ
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h),
      ite_eq_right_of_eq_false _ _ (eq_false (by omega)), add_zero]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
      ite_eq_left_of_eq_true _ _ (eq_true (by omega)), zero_add, Nat.sub_add_cancel (by omega)]

private lemma w030102 {K : Type} [Field K] (φ S : K⟦X⟧) (hS : HasSubst S)
    (μ : ℕ) : φ.subst S - Polynomial.aeval S (trunc μ φ) =
      S ^ μ * (PowerSeries.mk fun n => coeff (n + μ) φ).subst S := by
  nth_rw 1 [w562233 φ μ]
  rw [subst_add hS, subst_mul hS, subst_pow hS, subst_X hS, subst_coe hS]
  ring

private lemma w101783 {K : Type} [Field K] (J : K⟦X⟧) (j c ζ : K) (e : ℕ)
    (he : e ≠ 0) (hc : c ≠ 0) (w513829 : rescale ζ J = J) (hζ : ∀ n, ¬ e ∣ n → ζ ^ n ≠ 1)
    (h0 : constantCoeff J = j) :
    ∃ φ : K⟦X⟧, constantCoeff φ = 0 ∧ HasSubst (c • (X ^ e * (1 - X ^ e)⁻¹) : K⟦X⟧) ∧
      φ.subst (c • (X ^ e * (1 - X ^ e)⁻¹) : K⟦X⟧) = J - C j := by
  have w573381 : (1 - X : K⟦X⟧) * (1 - X)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp)
  set σ : K⟦X⟧ := c • (X * (1 - X)⁻¹) with w978826
  have w732630 : constantCoeff σ = 0 := by simp [σ]
  have w463771 : coeff 1 σ = c := by
    simp [σ, coeff_succ_X_mul]
  have hσ1 : IsUnit (coeff 1 σ) := by rw [w463771]; exact hc.isUnit
  have hXe : HasSubst ((X : K⟦X⟧) ^ e) := HasSubst.X_pow he
  have hw : (1 - X ^ e : K⟦X⟧) * (1 - X ^ e)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [zero_pow he])
  have w693242 : σ.subst ((X : K⟦X⟧) ^ e) = c • (X ^ e * (1 - X ^ e)⁻¹) := by
    have h1 : σ * (1 - X) = c • X := by
      rw [w978826, smul_mul_assoc, mul_assoc, mul_comm _ (1 - X), w573381, mul_one]
    clear_value σ
    have h2 := congrArg (substAlgHom hXe) h1
    simp only [map_mul, map_sub, map_one, map_smul, substAlgHom_X, coe_substAlgHom] at h2
    calc σ.subst ((X : K⟦X⟧) ^ e)
        = σ.subst ((X : K⟦X⟧) ^ e) * (1 - X ^ e) * (1 - X ^ e)⁻¹ := by rw [mul_assoc, hw, mul_one]
      _ = c • (X ^ e * (1 - X ^ e)⁻¹) := by rw [h2, smul_mul_assoc]
  have w760918 : HasSubst (c • (X ^ e * (1 - X ^ e)⁻¹) : K⟦X⟧) :=
    HasSubst.of_constantCoeff_zero' (by simp [zero_pow he])
  set H : K⟦X⟧ := PowerSeries.mk fun m => if m = 0 then 0 else coeff (e * m) J
  have hH := w686785 J ζ e he j w513829 hζ h0
  refine ⟨H.subst (σ.substInvOfIsUnit hσ1), ?_, w760918, ?_⟩
  · exact constantCoeff_subst_eq_zero (constantCoeff_substInvOfIsUnit _ _) H (by simp [H])
  · rw [← w693242, ← subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' w732630) hXe,
      subst_comp_subst_apply (HasSubst.substInvOfIsUnit σ hσ1)
        (HasSubst.of_constantCoeff_zero' w732630),
      subst_substInvOfIsUnit_left σ w732630 hσ1, X_subst, hH]

private lemma w094988 {K : Type} [Field K] (S : K⟦X⟧) (P : Polynomial K) :
    Polynomial.aeval (HahnSeries.ofPowerSeries ℤ K S) P =
      HahnSeries.ofPowerSeries ℤ K (Polynomial.aeval S P) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | monomial n r =>
    simp only [Polynomial.aeval_monomial, map_mul, map_pow]
    congr 1

private lemma w339290 {K : Type} [Field K] [CharZero K] (θ : K)
    (hθ : θ ^ 2 + θ + 1 = 0) : ∀ n, ¬ 3 ∣ n → θ ^ n ≠ 1 := by
  have h3 : θ ^ 3 = 1 := by linear_combination (θ - 1) * hθ
  intro n hn h
  have w245098 : θ ^ n = θ ^ (n % 3) := by
    conv_lhs => rw [← Nat.mod_add_div n 3]
    rw [pow_add, pow_mul, h3, one_pow, mul_one]
  have w324516 : (3 : K) ≠ 0 := by norm_num
  rcases (by omega : n % 3 = 1 ∨ n % 3 = 2) with hr | hr
  · rw [w245098, hr, pow_one] at h
    exact w324516 (by linear_combination hθ - (θ + 2) * h)
  · rw [w245098, hr] at h
    exact w324516 (by linear_combination (θ - 1) * h - (θ - 2) * hθ)

private lemma w531933 {K : Type} [Field K] [CharZero K] :
    ∀ n, ¬ 2 ∣ n → (-1 : K) ^ n ≠ 1 := by
  intro n hn
  rw [Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))]
  norm_num

open Classical in
theorem w992589 : w044842 := by
  intro w505907 w350212 w471497 K _ _ p j₀ a b l θ T x₁ w777010 hp w729210 hπ hT h₁ hₗ w836948
  obtain ⟨T₀, hT₀, hk⟩ := w505907 K j₀ p T x₁ hp w729210 hT h₁
  choose! xs hxs w160204 using hk
  obtain ⟨J, w513829, w271282⟩ := w350212 K p j₀ a b l θ T x₁ w777010 hp w729210 hπ hT h₁ hₗ w836948
    fun k hk hkp => ⟨xs k, (hxs k hk hkp)⟩
  have hinj := HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
  have w159769 : 0 < l % p := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have hdl : (p : ℤ) ∣ l := by exact_mod_cast Nat.dvd_of_mod_eq_zero h0
    have h1 : (p : ℤ) ∣ 1 := by
      rcases hπ.1 with ⟨-, -, -, hd⟩ | ⟨-, -, -, hd⟩
      · exact (Int.dvd_add_right (dvd_pow hdl two_ne_zero)).mp hd
      · exact (Int.dvd_add_right (dvd_add (dvd_pow hdl two_ne_zero) hdl)).mp hd
    have : p ∣ 1 := by exact_mod_cast h1
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  have w941918 : xs 1 = x₁ := by
    apply hinj
    rw [← hxs 1 one_pos hp.one_lt, one_smul, h₁]
  have w409996 : xs (l % p) = w777010 := by
    apply hinj
    rw [← hxs (l % p) w159769 (Nat.mod_lt _ hp.pos), ← hT, mod_addOrderOf_nsmul, hₗ]
  have w737795 : (l • T₀).xRep 0 = w551388 j₀ θ (T₀.xRep 0) := by
    have e1 := w160204 1 one_pos hp.one_lt
    have el := w160204 (l % p) w159769 (Nat.mod_lt _ hp.pos)
    rw [w941918, one_smul] at e1
    rw [w409996, ← hT₀, mod_addOrderOf_nsmul] at el
    rw [← el, ← e1]
    exact w836948
  have w632629 : constantCoeff J = j₀ := by
    rw [w348370 j₀ p hp.pos T T₀ xs (fun k hk => hxs k (by
        simp at hk; omega) (by simp at hk; omega)) (fun k hk => w160204 k (by
        simp at hk; omega) (by simp at hk; omega)) J w513829]
    exact w471497 K p j₀ a b l θ T₀ hp w729210 hπ hT₀ w737795
  obtain ⟨c, ζ, e, he, hc, w964087, hζ, w513976⟩ : ∃ (c ζ : K) (e : ℕ), e ≠ 0 ∧ c ≠ 0 ∧
      rescale ζ J = J ∧ (∀ n, ¬ e ∣ n → ζ ^ n ≠ 1) ∧
      w420111 (w529820 K j₀) - (j₀ : LaurentSeries K) =
        HahnSeries.ofPowerSeries ℤ K (c • (X ^ e * (1 - X ^ e)⁻¹)) := by
    rcases hπ.1 with ⟨rfl, -, -, -⟩ | ⟨rfl, hθ, -, -⟩
    · exact ⟨1728, -1, 2, two_ne_zero, by norm_num, by simpa using w271282,
        w531933, w757340 K⟩
    · exact ⟨-1728, θ, 3, three_ne_zero, by norm_num, by simpa using w271282,
        w339290 θ hθ, w711134 K⟩
  obtain ⟨φ, w018247, hS, w511682⟩ := w101783 J (j₀ : K) c ζ e he hc w964087 hζ w632629
  refine ⟨φ, w018247, fun μ => ⟨(PowerSeries.mk fun n => coeff (n + μ) φ).subst
    (c • (X ^ e * (1 - X ^ e)⁻¹) : K⟦X⟧), ?_⟩⟩
  have key := w030102 φ _ hS μ
  rw [w511682] at key
  simp only [map_intCast] at key
  rw [w513829, w513976, w094988, ← map_pow, ← map_mul, ← key, map_sub, map_sub, map_intCast]

end w387988
