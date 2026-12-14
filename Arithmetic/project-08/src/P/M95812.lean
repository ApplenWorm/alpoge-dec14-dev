module
public import P.M26579
public import P.M41892
public import P.M73729
public import P.M66338
public import P.M53705

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical

open w660059

section Main

variable {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)}

private lemma w920214 {a b : L} {r : WithZero (Multiplicative ℤ)} (ha : w.valuation L a < r)
    (hb : w.valuation L b < r) : w.valuation L (a + b) < r :=
  Valuation.map_add_lt _ ha hb

private lemma w479434 {a b : L} {r : WithZero (Multiplicative ℤ)} (ha : w.valuation L a ≤ 1)
    (hb : w.valuation L b < r) : w.valuation L (a * b) < r := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' ha) hb

private lemma v571768 {a b : L} {r : WithZero (Multiplicative ℤ)} (ha : w.valuation L a < 1)
    (hb : w.valuation L b ≤ r) (hr : r ≠ 0) : w.valuation L (a * b) < r := by
  rw [map_mul]
  calc w.valuation L a * w.valuation L b ≤ w.valuation L a * r := by gcongr
    _ < 1 * r := mul_lt_mul_of_pos_right ha (zero_lt_iff.2 hr)
    _ = r := one_mul r

private lemma w586269 {a c : L} (h : w.valuation L (a - c) < 1) (hc : w.valuation L c ≤ 1) :
    w.valuation L a ≤ 1 := by
  have e : a = (a - c) + c := by ring
  rw [e]
  exact le_trans (Valuation.map_add _ _ _) (max_le h.le hc)

omit [NumberField L] in
private lemma w392996 {E : WeierstrassCurve L} {P Q : E.toAffine.Point} (hP : P ≠ 0)
    (hQ : Q ≠ 0) (h : P.xRep 0 = Q.xRep 0) : P.xRep = Q.xRep := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h₁ =>
    cases Q with
    | zero => exact absurd rfl hQ
    | some x' y' h₂ =>
      simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at h ⊢
      rw [h]

end Main

section Final

private lemma w158506 {F L : Type} [Field F] [Field L] [Algebra F L] (W : WeierstrassCurve F)
    (σ : L ≃ₐ[F] L) (P : (W.baseChange L).toAffine.Point) :
    (w063193 W σ P).xRep 0 = σ (P.xRep 0) := by
  cases P with
  | zero =>
    change (w063193 W σ 0).xRep 0 = σ ((0 : (W.baseChange L).toAffine.Point).xRep 0)
    rw [map_zero, Affine.Point.xRep_zero]; simp
  | some x y h => rfl

private lemma w157766 {L : Type} [Field L] {ξ : L} (hξ : IsPrimitiveRoot ξ 12) :
    (ξ ^ 3) ^ 2 + 1 = 0 := by
  have h12 : ξ ^ 12 = 1 := hξ.pow_eq_one
  have w911673 : ξ ^ 6 ≠ 1 := hξ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have : (ξ ^ 6 - 1) * (ξ ^ 6 + 1) = 0 := by linear_combination h12
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (sub_eq_zero.1 h) w911673
  · linear_combination h

private lemma w200992 {p : ℕ} (w729210 : 5 ≤ p) {c : ℤ} (hc0 : 0 < c) (hc : c ≤ 3)
    (h : (p : ℤ) ∣ c) : False := by
  have := Int.le_of_dvd hc0 h
  omega

theorem w457312 : w478278 := by
  intro hI w513829 F L _ _ _ _ W p T w ξ hΔ hp w729210 hT hξ w691869
  obtain ⟨w911673, hc', σ, hσ, w940100, S, hS, w268958⟩ := w691869
  have w701094 : (W.baseChange L).Δ ≠ 0 := by
    simp only [WeierstrassCurve.baseChange, map_Δ]
    exact (map_ne_zero_iff _ (algebraMap F L).injective).2 hΔ
  have w647932 : w.valuation L (W.baseChange L).Δ ≠ 0 := by simpa using w701094
  have hc : w.valuation L ((W.baseChange L).c₄ ^ 3) ≤ w.valuation L (W.baseChange L).Δ := by
    have e1 : algebraMap F L (W.c₄ ^ 3 / W.Δ) =
        (W.baseChange L).c₄ ^ 3 / (W.baseChange L).Δ := by
      simp [WeierstrassCurve.baseChange]
    rw [e1, map_div₀] at hc'
    calc w.valuation L ((W.baseChange L).c₄ ^ 3)
        = w.valuation L ((W.baseChange L).c₄ ^ 3) / w.valuation L (W.baseChange L).Δ *
          w.valuation L (W.baseChange L).Δ := (div_mul_cancel₀ _ w647932).symm
      _ ≤ 1 * w.valuation L (W.baseChange L).Δ := by gcongr
      _ = _ := one_mul _
  have hG : w652785 w (W.baseChange L) p := ⟨w701094, hp, w729210, w911673, hc⟩
  obtain ⟨v2, v3, -⟩ := w419376 w p w911673
  have h12 : w.valuation L 12 = 1 := by
    rw [show (12 : L) = 2 * 2 * 3 by norm_num, map_mul, map_mul, v2, v3]; simp
  have w597373 : w063193 W σ T ∈ AddSubgroup.zmultiples T := w940100
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 w597373
  have hpT : p • T = 0 := by rw [← hT]; exact addOrderOf_nsmul_eq_zero T
  have w404670 : T ≠ 0 := by
    intro h; rw [h, addOrderOf_zero] at hT; exact hp.one_lt.ne hT
  obtain ⟨k, hk, w640087⟩ := w626863 hI w513829 hG T hT
  set P₀ := k • T with w249805
  have hcop : Nat.Coprime p k := by
    rcases hk with rfl | rfl
    · exact Nat.coprime_one_right p
    · exact (Nat.coprime_primes hp Nat.prime_two).2 (by omega)
  have w618359 : addOrderOf P₀ = p := by
    have w009678 : (addOrderOf T).Coprime k := by rw [hT]; exact hcop
    rw [w249805, w009678.addOrderOf_nsmul, hT]
  have w537724 : ∀ m : ℤ, p • (m • P₀) = 0 := by
    intro m; rw [smul_comm, w249805, smul_comm p k T, hpT, smul_zero, smul_zero]
  have hdvd : ∀ m : ℤ, m • P₀ = 0 → (p : ℤ) ∣ m := by
    intro m hm; rw [← w618359]; exact addOrderOf_dvd_iff_zsmul_eq_zero.2 hm
  have hP₀ : p • P₀ = 0 := by simpa using w537724 1
  have w634209 : P₀ ≠ 0 := by
    intro h; rw [h, addOrderOf_zero] at w618359; exact hp.one_lt.ne w618359
  have w727723 : w063193 W σ P₀ = n • P₀ := by
    rw [w249805, map_nsmul, ← hn, smul_comm]
  have w418495 : ∀ m : ℤ, w063193 W σ (m • P₀) = (m * n) • P₀ := by
    intro m; rw [map_zsmul, w727723, smul_smul]
  have w896554 := w838017 hI w513829 hG P₀ hP₀ w634209
  have w218222 : w.valuation L (w987397 _ P₀) ≠ 0 := by
    intro h; rw [h, zero_pow (by norm_num)] at w640087; exact w647932 w640087.symm
  have w458178 : w.valuation L (w284548 _ P₀) ≠ 0 := by
    intro h; rw [h, zero_pow (by norm_num)] at w896554; exact w647932 w896554.symm
  have w713555 : w987397 _ P₀ ≠ 0 := by simpa using w218222
  have w798900 : w284548 _ P₀ ≠ 0 := by simpa using w458178
  have w948457 : ∀ P : (W.baseChange L).toAffine.Point, p • P = 0 →
      w.valuation L (w987397 _ P) ≤ w.valuation L (w987397 _ P₀) := by
    intro P hP
    refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) zero_le ?_
    rw [w640087]; exact (w388860 hI hG P hP).1
  have w469037 : ∀ P Q : (W.baseChange L).toAffine.Point, p • P = 0 → p • Q = 0 → P ≠ 0 → Q ≠ 0 →
      w.valuation L (w987397 _ P - w987397 _ Q) < w.valuation L (w987397 _ P₀) →
      w.valuation L (w284548 _ P - w284548 _ Q) < w.valuation L (w284548 _ P₀) → P = Q := by
    intro P Q hP hQ hP0 w307765 hx hy
    refine w058163 w513829 hG P Q hP hQ hP0 w307765 ?_ ?_
    · rw [← w640087]; exact pow_lt_pow_left₀ hx zero_le (by norm_num)
    · rw [← w896554]; exact pow_lt_pow_left₀ hy zero_le (by norm_num)
  obtain ⟨α, w788820⟩ : ∃ α, α = w987397 _ (w063193 W σ P₀) / w987397 _ P₀ := ⟨_, rfl⟩
  obtain ⟨χ, w815635⟩ : ∃ χ, χ = w284548 _ (w063193 W σ P₀) / w284548 _ P₀ := ⟨_, rfl⟩
  have w926895 : ∀ P, p • P = 0 →
      w.valuation L (w987397 _ (w063193 W σ P) - α * w987397 _ P) <
        w.valuation L (w987397 _ P₀) := by
    intro P hP; rw [w788820]; exact w486083 hI hG hσ P₀ w640087 P hP
  have E2 : ∀ P, p • P = 0 →
      w.valuation L (w284548 _ (w063193 W σ P) - χ * w284548 _ P) <
        w.valuation L (w284548 _ P₀) := by
    intro P hP; rw [w815635]; exact w899252 hI w513829 hG hσ P₀ hP₀ w634209 P hP
  have hX1 : w987397 _ (w063193 W σ P₀) = α * w987397 _ P₀ := by rw [w788820, div_mul_cancel₀ _ w713555]
  have w722820 : w284548 _ (w063193 W σ P₀) = χ * w284548 _ P₀ := by rw [w815635, div_mul_cancel₀ _ w798900]
  have hP1 : w063193 W σ P₀ = n • P₀ := w727723
  have hP2 : w063193 W σ (w063193 W σ P₀) = (n * n) • P₀ := by rw [hP1, w418495]
  have w169846 : w063193 W σ (w063193 W σ (w063193 W σ P₀)) = (n * n * n) • P₀ := by rw [hP2, w418495]
  have t1 : p • w063193 W σ P₀ = 0 := by rw [hP1]; exact w537724 n
  have t2 : p • w063193 W σ (w063193 W σ P₀) = 0 := by rw [hP2]; exact w537724 _
  have w994094 := w926895 T hpT
  have w254762 : T.xRep 0 = 1 → (p : ℤ) ∣ n - 1 ∨ (p : ℤ) ∣ n + 1 := by
    intro h1
    have hx : (w063193 W σ T).xRep = T.xRep := by
      refine w392996 (w416823 W σ w404670) w404670 ?_
      rw [w158506, h1, map_one]
    have hd : ∀ c : ℤ, c • T = 0 → (p : ℤ) ∣ c := by
      intro c hc; rw [← hT]; exact addOrderOf_dvd_iff_zsmul_eq_zero.2 hc
    rcases Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep hx with h | h
    · left; apply hd; rw [sub_smul, hn, h, one_smul, sub_self]
    · right; apply hd; rw [add_smul, hn, h, one_smul, neg_add_cancel]
  have w632323 : ∀ c : L, w.valuation L c < 1 → ∀ P, p • P = 0 →
      w.valuation L (c * w987397 _ P) < w.valuation L (w987397 _ P₀) :=
    fun c hc P hP => v571768 hc (w948457 P hP) w218222
  have hv1 : ∀ c : L, w.valuation L c ≤ 1 → w.valuation L (c - 1) ≤ 1 := fun c hc =>
    le_trans (Valuation.map_sub _ _ _) (max_le hc (by simp))
  rcases w791451 hI w513829 hG hσ P₀ hP₀ w634209 w640087 S hS w268958 ξ hξ with
    ⟨hα, hχ, w148024, hj⟩ | ⟨θ, hθ, hα, hχ, w833170, hj⟩
  ·
    rw [← w788820] at hα
    rw [← w815635] at hχ
    have hα1 : w.valuation L α ≤ 1 :=
      w586269 (c := -1) (by rwa [sub_neg_eq_add]) (by simp)
    have h2 : w063193 W σ (w063193 W σ P₀) = -P₀ := by
      refine w469037 _ _ t2 (by rw [smul_neg, hP₀, neg_zero])
        (w416823 W σ (w416823 W σ w634209))
        (neg_ne_zero.2 w634209) ?_ ?_
      · rw [(w684420 _ P₀).1]
        have e : w987397 _ (w063193 W σ (w063193 W σ P₀)) - w987397 _ P₀ =
            (w987397 _ (w063193 W σ (w063193 W σ P₀)) - α * w987397 _ (w063193 W σ P₀)) +
              (α + 1) * ((α - 1) * w987397 _ P₀) := by rw [hX1]; ring
        rw [e]
        refine w920214 (w926895 _ t1) (v571768 hα ?_ w218222)
        rw [map_mul]; exact mul_le_of_le_one_left' (hv1 α hα1)
      · rw [(w684420 _ P₀).2]
        have e : w284548 _ (w063193 W σ (w063193 W σ P₀)) - -w284548 _ P₀ =
            (w284548 _ (w063193 W σ (w063193 W σ P₀)) - χ * w284548 _ (w063193 W σ P₀)) +
              (χ ^ 2 + 1) * w284548 _ P₀ := by rw [w722820]; ring
        rw [e]
        exact w920214 (E2 _ t1) (v571768 hχ le_rfl w458178)
    have hdn : (p : ℤ) ∣ n * n + 1 := by
      apply hdvd; rw [add_smul, ← hP2, h2, one_smul, neg_add_cancel]
    obtain ⟨l, hl⟩ : ∃ l : ℕ, (l : ℤ) = n % p :=
      ⟨(n % p).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp.ne_zero))⟩
    have w180663 : l • T = w063193 W σ T := by
      rw [← natCast_zsmul, hl, ← hn]
      have := mod_addOrderOf_zsmul T n
      rwa [hT] at this
    have w126065 : (l : ℤ) ≡ n [ZMOD p] := by rw [hl]; exact Int.mod_modEq n p
    have hdl : (p : ℤ) ∣ (l : ℤ) ^ 2 + 1 := by
      refine Int.modEq_zero_iff_dvd.1 (((w126065.pow 2).add_right 1).trans ?_)
      refine Int.modEq_zero_iff_dvd.2 ?_
      rw [sq]; exact hdn
    obtain ⟨a, b, hab, w941842⟩ := w255789 p hp l hdl
    have w662980 : l • T ≠ 0 := by rw [w180663]; exact w416823 W σ w404670
    have w587866 : T.xRep 0 ≠ 1 := by
      intro h1
      rcases w254762 h1 with h | h
      · have := dvd_sub hdn (dvd_mul_of_dvd_left h (n + 1))
        rw [show n * n + 1 - (n - 1) * (n + 1) = 2 by ring] at this
        exact w200992 w729210 (by norm_num) (by norm_num) this
      · have := dvd_sub hdn (dvd_mul_of_dvd_left h (n - 1))
        rw [show n * n + 1 - (n + 1) * (n - 1) = 2 by ring] at this
        exact w200992 w729210 (by norm_num) (by norm_num) this
    have w512847 : w.valuation L (12 * ((l • T).xRep 0 - (-1) * T.xRep 0) +
        (1 - (-1)) * (W.baseChange L).b₂) ^ 6 < w.valuation L (W.baseChange L).Δ := by
      have e : 12 * ((l • T).xRep 0 - (-1) * T.xRep 0) + (1 - (-1)) * (W.baseChange L).b₂ =
          (w987397 _ (w063193 W σ T) - α * w987397 _ T) + (α + 1) * w987397 _ T := by
        rw [← w180663, w139180 _ _ w662980, w139180 _ _ w404670]; ring
      rw [e, ← w640087]
      exact pow_lt_pow_left₀ (w920214 w994094 (w632323 _ hα T hpT)) zero_le (by norm_num)
    refine ⟨1728, a, b, l, ξ ^ 3, ⟨Or.inl ⟨rfl, w157766 hξ, hab, hdl⟩, w941842⟩,
      by push_cast; exact hj, ?_⟩
    intro L' _ _ _ w' e t₀ C ε T' he w573381 _
    exact w337148 (W.baseChange L) w T l 1728 (ξ ^ 3) (-1)
      (Or.inl ⟨rfl, rfl, w148024⟩) h12 w404670 w587866 w662980 w512847 L' w' e t₀ C ε T' he w573381
  ·
    rw [← w788820] at hα
    rw [← w815635] at hχ
    have w311785 : θ ^ 3 = 1 := by linear_combination (θ - 1) * hθ
    have w402597 : w.valuation L θ = 1 := by
      refine (pow_left_inj₀ zero_le zero_le (n := 3) (by norm_num)).1 ?_
      rw [← map_pow, w311785, map_one, one_pow]
    have hα1 : w.valuation L α ≤ 1 := w586269 hα w402597.le
    obtain ⟨s, hs, hχs⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ w.valuation L (χ - s) < 1 := by
      rcases hχ with h | h
      · exact ⟨1, Or.inl rfl, by simpa using h⟩
      · exact ⟨-1, Or.inr rfl, by simpa [sub_neg_eq_add] using h⟩
    have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hvs : w.valuation L (s : L) ≤ 1 := by rcases hs with rfl | rfl <;> simp
    have w366450 : w.valuation L χ ≤ 1 := w586269 hχs hvs
    have hsP : ∀ P : (W.baseChange L).toAffine.Point,
        w987397 _ (s • P) = w987397 _ P ∧ w284548 _ (s • P) = s * w284548 _ P := by
      intro P
      rcases hs with rfl | rfl
      · simp
      · refine ⟨by rw [neg_smul, one_smul, (w684420 _ P).1], ?_⟩
        rw [neg_smul, one_smul, (w684420 _ P).2]; push_cast; ring
    have hα3 : w.valuation L (α ^ 3 - 1) < 1 := by
      have e : α ^ 3 - 1 = (α ^ 2 + α * θ + θ ^ 2) * (α - θ) := by linear_combination w311785
      rw [e]
      refine w479434 ?_ hα
      refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
        (max_le ?_ ?_)) ?_)
      · rw [map_pow]; exact pow_le_one₀ zero_le hα1
      · rw [map_mul, w402597, mul_one]; exact hα1
      · rw [map_pow, w402597, one_pow]
    have w454892 : w.valuation L (χ ^ 3 - s) < 1 := by
      have e : χ ^ 3 - s = (χ ^ 2 + s * χ + s * s) * (χ - s) := by
        linear_combination (s : L) * (by exact_mod_cast hss : ((s : L) * s = 1))
      rw [e]
      refine w479434 ?_ hχs
      refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
        (max_le ?_ ?_)) ?_)
      · rw [map_pow]; exact pow_le_one₀ zero_le w366450
      · rw [map_mul]; exact mul_le_one' hvs w366450
      · rw [map_mul]; exact mul_le_one' hvs hvs
    have h3 : w063193 W σ (w063193 W σ (w063193 W σ P₀)) = s • P₀ := by
      refine w469037 _ _ (by rw [w169846]; exact w537724 _) (by rw [smul_comm, hP₀, smul_zero])
        (w416823 W σ (w416823 W σ (w416823 W σ w634209))) ?_ ?_ ?_
      · intro h0
        have := congrArg (w987397 _) h0
        rw [(hsP P₀).1] at this
        exact w713555 this
      · rw [(hsP P₀).1]
        have e : w987397 _ (w063193 W σ (w063193 W σ (w063193 W σ P₀))) - w987397 _ P₀ =
            (w987397 _ (w063193 W σ (w063193 W σ (w063193 W σ P₀))) -
              α * w987397 _ (w063193 W σ (w063193 W σ P₀))) +
              α * (w987397 _ (w063193 W σ (w063193 W σ P₀)) - α * w987397 _ (w063193 W σ P₀)) +
              (α ^ 3 - 1) * w987397 _ P₀ := by rw [hX1]; ring
        rw [e]
        exact w920214 (w920214 (w926895 _ t2) (w479434 hα1 (w926895 _ t1))) (v571768 hα3 le_rfl w218222)
      · rw [(hsP P₀).2]
        have e : w284548 _ (w063193 W σ (w063193 W σ (w063193 W σ P₀))) - s * w284548 _ P₀ =
            (w284548 _ (w063193 W σ (w063193 W σ (w063193 W σ P₀))) -
              χ * w284548 _ (w063193 W σ (w063193 W σ P₀))) +
              χ * (w284548 _ (w063193 W σ (w063193 W σ P₀)) - χ * w284548 _ (w063193 W σ P₀)) +
              (χ ^ 3 - s) * w284548 _ P₀ := by rw [w722820]; ring
        rw [e]
        exact w920214 (w920214 (E2 _ t2) (w479434 w366450 (E2 _ t1))) (v571768 w454892 le_rfl w458178)
    have w818748 : (p : ℤ) ∣ n * n * n - s := by
      apply hdvd; rw [sub_smul, ← w169846, h3, sub_self]
    have hns : ¬ (p : ℤ) ∣ n - s := by
      intro h
      have h0 : (n - s) • P₀ = 0 := addOrderOf_dvd_iff_zsmul_eq_zero.1 (by rw [w618359]; exact h)
      rw [sub_smul, sub_eq_zero, ← hP1] at h0
      have hx := congrArg (w987397 _) h0
      rw [(hsP P₀).1, hX1] at hx
      have hα' : α = 1 := by
        have := mul_right_cancel₀ w713555 (hx.trans (one_mul _).symm); exact this
      rw [hα'] at hα
      have e : (3 : L) = (2 + θ) * (1 - θ) := by linear_combination hθ
      have : w.valuation L (3 : L) < 1 := by
        rw [e]; refine w479434 ?_ hα
        refine le_trans (Valuation.map_add _ _ _) (max_le ?_ w402597.le)
        have := v2; simp [this]
      rw [v3] at this; exact lt_irrefl _ this
    have w540136 : (p : ℤ) ∣ n * n + s * n + 1 := by
      have e : n * n * n - s = (n - s) * (n * n + s * n + 1) := by linear_combination n * hss
      rw [e] at w818748
      rcases (Nat.prime_iff_prime_int.1 hp).dvd_or_dvd w818748 with h | h
      · exact absurd h hns
      · exact h
    obtain ⟨l, hl⟩ : ∃ l : ℕ, (l : ℤ) = s * n % p :=
      ⟨(s * n % p).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp.ne_zero))⟩
    have w180663 : l • T = s • w063193 W σ T := by
      rw [← natCast_zsmul, hl, ← hn, smul_smul]
      have := mod_addOrderOf_zsmul T (s * n)
      rwa [hT] at this
    have w126065 : (l : ℤ) ≡ s * n [ZMOD p] := by rw [hl]; exact Int.mod_modEq _ p
    have hdl : (p : ℤ) ∣ (l : ℤ) ^ 2 + l + 1 := by
      refine Int.modEq_zero_iff_dvd.1 ((((w126065.pow 2).add w126065).add_right 1).trans ?_)
      refine Int.modEq_zero_iff_dvd.2 ?_
      have e : (s * n) ^ 2 + s * n + 1 = n * n + s * n + 1 := by linear_combination (n * n) * hss
      rw [e]; exact w540136
    obtain ⟨a, b, hab, w941842⟩ := w470964 p hp w729210 l hdl
    have w662980 : l • T ≠ 0 := by
      rw [w180663]; intro h0
      rcases hs with rfl | rfl
      · rw [one_smul] at h0; exact w416823 W σ w404670 h0
      · rw [neg_smul, one_smul, neg_eq_zero] at h0; exact w416823 W σ w404670 h0
    have w587866 : T.xRep 0 ≠ 1 := by
      intro h1
      rcases w254762 h1 with h | h
      · have := dvd_sub w540136 (dvd_mul_of_dvd_left h (n + 1 + s))
        rw [show n * n + s * n + 1 - (n - 1) * (n + 1 + s) = 2 + s by ring] at this
        rcases hs with rfl | rfl
        · exact w200992 w729210 (by norm_num) (by norm_num) this
        · exact w200992 w729210 (by norm_num) (by norm_num) this
      · have := dvd_sub w540136 (dvd_mul_of_dvd_left h (n - 1 + s))
        rw [show n * n + s * n + 1 - (n + 1) * (n - 1 + s) = 2 - s by ring] at this
        rcases hs with rfl | rfl
        · exact w200992 w729210 (by norm_num) (by norm_num) this
        · exact w200992 w729210 (by norm_num) (by norm_num) this
    have w512847 : w.valuation L (12 * ((l • T).xRep 0 - θ * T.xRep 0) +
        (1 - θ) * (W.baseChange L).b₂) ^ 6 < w.valuation L (W.baseChange L).Δ := by
      have e : 12 * ((l • T).xRep 0 - θ * T.xRep 0) + (1 - θ) * (W.baseChange L).b₂ =
          (w987397 _ (w063193 W σ T) - α * w987397 _ T) + (α - θ) * w987397 _ T := by
        rw [← (hsP (w063193 W σ T)).1, ← w180663, w139180 _ _ w662980, w139180 _ _ w404670]; ring
      rw [e, ← w640087]
      exact pow_lt_pow_left₀ (w920214 w994094 (w632323 _ hα T hpT)) zero_le (by norm_num)
    refine ⟨0, a, b, l, θ, ⟨Or.inr ⟨rfl, hθ, hab, hdl⟩, w941842⟩, by push_cast; simpa using hj, ?_⟩
    intro L' _ _ _ w' e t₀ C ε T' he w573381 _
    exact w337148 (W.baseChange L) w T l 0 θ θ
      (Or.inr ⟨rfl, rfl, w833170⟩) h12 w404670 w587866 w662980 w512847 L' w' e t₀ C ε T' he w573381

theorem w797985 : w023182 :=
  w457312 w788038 w046126

end Final

end w387988
