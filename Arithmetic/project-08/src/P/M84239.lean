module

public import P.M78359
public import P.M32950
public import P.M72743
public import P.M34079
public import P.M44507

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField PowerSeries WeierstrassCurve
open scoped Classical

private lemma w431697 {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) (n : ℕ) : w.valuation K (n : K) ≤ 1 := by
  convert w.valuation_le_one (n : 𝓞 K) using 2
  simp

private lemma w848680 {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) (n : ℤ) : w.valuation K (n : K) ≤ 1 := by
  convert w.valuation_le_one (n : 𝓞 K) using 2
  simp

private lemma w977195 {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) {x y : K} (hy : w.valuation K y ≤ 1)
    (h : w.valuation K (x * y) = 1) : 1 ≤ w.valuation K x := by
  rw [map_mul] at h
  calc (1 : _) = w.valuation K x * w.valuation K y := h.symm
    _ ≤ w.valuation K x * 1 := mul_le_mul' le_rfl hy
    _ = _ := mul_one _

private lemma w601983 {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) {x c d : K} (hc : w.valuation K c ≤ 1)
    (hd : w.valuation K d ≤ 1) (h : x ^ 2 = c + d * x) : w.valuation K x ≤ 1 := by
  by_contra hlt
  push Not at hlt
  have h3 : w.valuation K (d * x) ≤ w.valuation K x := by
    rw [map_mul]
    calc w.valuation K d * w.valuation K x ≤ 1 * w.valuation K x := mul_le_mul' hd le_rfl
      _ = _ := one_mul _
  have hsq : w.valuation K x * w.valuation K x ≤ w.valuation K x * 1 := by
    rw [← map_mul, ← pow_two, h, mul_one]
    exact (Valuation.map_add _ _ _).trans (max_le (hc.trans hlt.le) h3)
  have hx0 : (0 : _) < w.valuation K x := lt_trans zero_lt_one hlt
  exact absurd (le_of_mul_le_mul_left hsq hx0) (not_le.mpr hlt)

private lemma w803972 {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] (w : HeightOneSpectrum (𝓞 L))
    (w' : HeightOneSpectrum (𝓞 L')) {e : ℕ} (he : 0 < e)
    (w107972 : ∀ x : L, w'.valuation L' (algebraMap L L' x) = w.valuation L x ^ e) {x : L}
    (h : w'.valuation L' (algebraMap L L' x) ≤ 1) : w.valuation L x ≤ 1 := by
  rw [w107972] at h
  by_contra hlt
  push Not at hlt
  exact absurd h (not_le.mpr (one_lt_pow₀ hlt he.ne'))

private lemma w254468 {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) {θ : K} (hθ : w.valuation K θ ≤ 1) (c d : ℤ) :
    w.valuation K ((c : K) + d * θ) ≤ 1 := by
  refine (Valuation.map_add _ _ _).trans (max_le (w848680 w c) ?_)
  rw [map_mul]
  exact mul_le_one' (w848680 w d) hθ

private lemma w094988 {K : Type} [Field K] (S : K⟦X⟧) (P : Polynomial K) :
    Polynomial.aeval (HahnSeries.ofPowerSeries ℤ K S) P =
      HahnSeries.ofPowerSeries ℤ K (Polynomial.aeval S P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, map_mul, map_pow]
    congr 1

private lemma w793753 {L L' : Type} [Field L] [Field L'] (f : L →+* L') {j₀ : ℤ} {u : L}
    {φ : L⟦X⟧} (h : w650034 (j₀ : L) u φ) : w650034 (j₀ : L') (f u) (PowerSeries.map f φ) := by
  obtain ⟨h0, h1, h2⟩ := h
  have hd : ∀ χ : L⟦X⟧, PowerSeries.map f (PowerSeries.derivative (R := L) χ) =
      PowerSeries.derivative (R := L') (PowerSeries.map f χ) := by
    intro χ
    ext n
    simp [PowerSeries.coeff_derivative, PowerSeries.coeff_map]
  refine ⟨?_, by rw [coeff_map, h1], ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, h0,
      map_zero]
  rintro x y rfl rfl
  have := congrArg (PowerSeries.map f) (h2 _ _ rfl rfl)
  simp only [map_add, map_mul, map_sub, map_pow, map_ofNat, hd, PowerSeries.map_X,
    map_intCast] at this
  rw [show (C (j₀ : L') : L'⟦X⟧) = (j₀ : L'⟦X⟧) from map_intCast C j₀]
  exact this

private lemma w849984 {L L' : Type} [Field L] [Field L'] (f : L →+* L') {p : ℕ}
    {j₀ : ℤ} {u : L} (h : w057407 p j₀ u) : w057407 p j₀ (f u) := by
  obtain ⟨a, b, θ, h | h⟩ := h
  · refine ⟨a, b, f θ, Or.inl ⟨h.1, ?_, h.2.2.1, ?_⟩⟩
    · simpa using congrArg f h.2.1
    · simpa using congrArg f h.2.2.2
  · refine ⟨a, b, f θ, Or.inr ⟨h.1, ?_, h.2.2.1, ?_⟩⟩
    · simpa using congrArg f h.2.1
    · simpa using congrArg f h.2.2.2

theorem w881943 : w060069 := by
  intro w261986 w291639 w208959 w167003 w601808 w374189 w841103 hAI L _ _ w p j₀ u φ hp h5 w258551 w098827 w691869
  obtain ⟨a, b, θ, w869464⟩ := id w098827
  have hj : j₀ = 0 ∨ j₀ = 1728 := by
    rcases w869464 with h | h
    · exact Or.inr h.1
    · exact Or.inl h.1
  have hp0 : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have w542076 : w.valuation L 6 ≤ 1 := by exact_mod_cast w431697 w 6
  have w626395 : w.valuation L 6 = 1 :=
    le_antisymm w542076 (w977195 w (w431697 w p) w258551)
  have hvp : w.valuation L (p : L) = 1 :=
    le_antisymm (w431697 w p)
      (w977195 w w542076 (by rwa [mul_comm] at w258551))
  have hm1 : w.valuation L (-1) ≤ 1 := by simp
  have w212091 : w.valuation L θ ≤ 1 := by
    rcases w869464 with ⟨-, hθ, -⟩ | ⟨-, hθ, -⟩
    · exact w601983 w (d := 0) hm1 (by simp) (by linear_combination hθ)
    · exact w601983 w hm1 hm1 (by linear_combination hθ)
  have hu1 : w.valuation L u = 1 := by
    rcases w869464 with ⟨-, hθ, hab, hu⟩ | ⟨-, hθ, hab, hu⟩
    · have w808970 : ((a : L) + b * θ) * ((a : L) - b * θ) = p := by
        have : ((a ^ 2 + b ^ 2 : ℤ) : L) = ((p : ℤ) : L) := by rw [hab]
        push_cast at this
        linear_combination this - (b : L) ^ 2 * hθ
      have w036682 : (p : L) ^ 2 * (u * ((a : L) - b * θ) ^ 4 - p ^ 2) = 0 := by
        linear_combination ((a : L) - b * θ) ^ 4 * hu + ((((a : L) + b * θ) ^ 3 *
          ((a : L) - b * θ) ^ 3) + (((a : L) + b * θ) ^ 2 * ((a : L) - b * θ) ^ 2) * p +
          (((a : L) + b * θ) * ((a : L) - b * θ)) * p ^ 2 + (p : L) ^ 3) * w808970
      have w277633 : u * (((a : L) - b * θ) ^ 4 / p ^ 2) = 1 := by
        rcases mul_eq_zero.mp w036682 with h | h
        · exact absurd h (pow_ne_zero 2 hp0)
        · field_simp
          linear_combination h
      have hzb : w.valuation L ((a : L) - b * θ) ≤ 1 := by
        have := w254468 w w212091 a (-b)
        push_cast at this
        simpa [sub_eq_add_neg] using this
      have w974735 : w.valuation L (u * p ^ 2) ≤ 1 := by
        rw [hu, map_pow]
        exact pow_le_one' (w254468 w w212091 a b) 4
      refine le_antisymm ?_ (w977195 w ?_ (by rw [w277633, map_one]))
      · rwa [map_mul, map_pow, hvp, one_pow, mul_one] at w974735
      · rw [map_div₀, map_pow, map_pow, hvp, one_pow, div_one]
        exact pow_le_one' hzb 4
    · have w808970 : ((a : L) + b * θ) * ((a : L) - b - b * θ) = p := by
        have : ((a ^ 2 - a * b + b ^ 2 : ℤ) : L) = ((p : ℤ) : L) := by rw [hab]
        push_cast at this
        linear_combination this - (b : L) ^ 2 * hθ
      have w036682 : (p : L) ^ 3 * (u * ((a : L) - b - b * θ) ^ 6 - p ^ 3) = 0 := by
        linear_combination ((a : L) - b - b * θ) ^ 6 * hu + ((((a : L) + b * θ) *
          ((a : L) - b - b * θ)) ^ 5 + (((a : L) + b * θ) * ((a : L) - b - b * θ)) ^ 4 * p +
          (((a : L) + b * θ) * ((a : L) - b - b * θ)) ^ 3 * p ^ 2 +
          (((a : L) + b * θ) * ((a : L) - b - b * θ)) ^ 2 * p ^ 3 +
          (((a : L) + b * θ) * ((a : L) - b - b * θ)) * p ^ 4 + (p : L) ^ 5) * w808970
      have w277633 : u * (((a : L) - b - b * θ) ^ 6 / p ^ 3) = 1 := by
        rcases mul_eq_zero.mp w036682 with h | h
        · exact absurd h (pow_ne_zero 3 hp0)
        · field_simp
          linear_combination h
      have hzb : w.valuation L ((a : L) - b - b * θ) ≤ 1 := by
        have := w254468 w w212091 (a - b) (-b)
        push_cast at this
        simpa [sub_eq_add_neg] using this
      have w974735 : w.valuation L (u * p ^ 3) ≤ 1 := by
        rw [hu, map_pow]
        exact pow_le_one' (w254468 w w212091 a b) 6
      refine le_antisymm ?_ (w977195 w ?_ (by rw [w277633, map_one]))
      · rwa [map_mul, map_pow, hvp, one_pow, mul_one] at w974735
      · rw [map_div₀, map_pow, map_pow, hvp, one_pow, div_one]
        exact pow_le_one' hzb 6
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu1
  have w965683 : θ ≠ 0 := by
    rintro rfl
    rcases w869464 with ⟨-, hθ, -⟩ | ⟨-, hθ, -⟩ <;> norm_num at hθ
  obtain ⟨L', _, _, _, w', e, -, -, s, he0, w107972, -, -, hs, w217862⟩ :=
    w208959 L (w362772 j₀ (0 : L)) w j₀ p (w419275 hj) hp hj
      (fun h => w984214 h) (fun h => w365894 h) w626395
      (by rw [w937582 hj]; exact w848680 w j₀)
      (by rw [w937582 hj, sub_self, map_zero]; exact zero_lt_one)
  set f := algebraMap L L' with hf
  have w152363 : w'.valuation L' (6 * p : L') = 1 := by
    have h := w107972 (6 * p)
    rwa [w258551, one_pow, map_mul, map_ofNat, map_natCast] at h
  have w738651 : w'.valuation L' 6 = 1 := by
    have h := w107972 6
    rwa [w626395, one_pow, map_ofNat] at h
  have w345047 : (j₀ = 1728 ∧ f θ ^ 2 + 1 = 0 ∧ a ^ 2 + b ^ 2 = p) ∨
      (j₀ = 0 ∧ f θ ^ 2 + f θ + 1 = 0 ∧ a ^ 2 - a * b + b ^ 2 = p) := by
    rcases w869464 with ⟨h1, hθ, hab, -⟩ | ⟨h1, hθ, hab, -⟩
    · exact Or.inl ⟨h1, by simpa using congrArg f hθ, hab⟩
    · exact Or.inr ⟨h1, by simpa using congrArg f hθ, hab⟩
  have w478291 : f θ ≠ 0 := (map_ne_zero f).mpr w965683
  have w396909 : (if j₀ = 1728 then f θ else f θ ^ 2) ≠ 0 := by
    split_ifs
    · exact w478291
    · exact pow_ne_zero 2 w478291
  obtain ⟨e₀, he₀⟩ := w291639 L' (w362772 j₀ (0 : L'))
    { u := Units.mk0 _ w396909, r := 0, s := 0, t := 0 }
  have w734784 := w434270 (K := L') hj (Units.mk0 _ w396909)
    (fun h => by
      rcases w345047 with ⟨-, hθ, -⟩ | ⟨h', -, -⟩
      · simp only [Units.val_mk0, h, ↓reduceIte]
        linear_combination (f θ ^ 2 - 1) * hθ
      · omega)
    (fun h => by
      rcases w345047 with ⟨h', -, -⟩ | ⟨-, hθ, -⟩
      · omega
      · simp only [Units.val_mk0, show j₀ ≠ 1728 by omega, ↓reduceIte]
        linear_combination
          (f θ ^ 10 - f θ ^ 9 + f θ ^ 7 - f θ ^ 6 + f θ ^ 4 - f θ ^ 3 + f θ - 1) * hθ)
  generalize hW' : ({ u := Units.mk0 _ w396909, r := 0, s := 0, t := 0 } : VariableChange L') •
    w362772 j₀ (0 : L') = W' at e₀ he₀
  obtain rfl : W' = w362772 j₀ (0 : L') := hW'.symm.trans w734784
  have w856139 : ∀ P, P ≠ 0 → (e₀ P).xRep 0 = w551388 j₀ (f θ) (P.xRep 0) := by
    intro P hP
    rw [he₀ P hP]
    simp only [Units.val_mk0, w551388, add_zero]
    rcases w345047 with ⟨h', hθ, -⟩ | ⟨h', hθ, -⟩
    · simp only [h', ↓reduceIte]
      linear_combination (P.xRep 0) * hθ
    · simp only [show j₀ ≠ 1728 by omega, ↓reduceIte]
      linear_combination (f θ ^ 2 - f θ) * (P.xRep 0) * hθ
  obtain ⟨P, hPs, hP0⟩ := Finset.exists_mem_ne (s := s) (by rw [hs]; nlinarith [hp.two_le])
    (0 : (w362772 j₀ (0 : L')).toAffine.Point)
  obtain ⟨a', b', l, Q, hprime, w308160, w159769, w052602, hQx⟩ :=
    w719152 hp h5 w345047 e₀ w856139 (w870188 hj) P hP0 (w217862 P hPs)
  have hpQ : p • Q = 0 := by rw [← w052602]; exact addOrderOf_nsmul_eq_zero Q
  have w153896 : ∀ i : ℕ, 0 < i → i < p → w'.valuation L' ((i • Q).xRep 0) ≤ 1 := by
    intro i hi hip
    have w713276 : i • Q ≠ 0 := by
      intro h
      have := addOrderOf_dvd_of_nsmul_eq_zero h
      rw [w052602] at this
      exact absurd (Nat.le_of_dvd hi this) (by omega)
    have hpi : p • (i • Q) = 0 := by rw [smul_smul, mul_comm, ← smul_smul, hpQ, smul_zero]
    exact (w167003 L' w' j₀ p s hj hp h5 w152363 hs w217862 (i • Q) (i • Q) hpi hpi w713276).1
  obtain ⟨T, x, w185635, hx⟩ := w601808 L' j₀ p Q hj hp h5 w052602
  have w314189 : ∀ k : ℕ, 0 < k → k < p → ∀ n, w'.valuation L' (coeff n (x k)) ≤ 1 :=
    fun k hk hkp => (hx k hk hkp).2.2 inferInstance w' w152363 w153896
  have w832169 : 1 < p := hp.one_lt
  obtain ⟨u', φ', w308635, w631750, hcong⟩ := w374189 L' p j₀ a' b' l (f θ) T (x 1) (x l) hp h5 hprime
    w185635 (by simpa using (hx 1 one_pos w832169).1) (hx l w308160 w159769).1
    (by rw [(hx l w308160 w159769).2.1, (hx 1 one_pos w832169).2.1, one_smul]; exact hQx)
  obtain ⟨G, hG, w330732⟩ := w841103 L' w' j₀ p T hj hp w738651
    (fun k hk hkp => ⟨x k, (hx k hk hkp).1, w314189 k hk hkp⟩)
  obtain ⟨U, hU, w416294, w885597⟩ := w923209 (K := L') hj
  have w313977 : w'.valuation L' 2 = 1 := by
    refine le_antisymm (by exact_mod_cast w431697 w' 2)
      (w977195 w' (y := 3) (by exact_mod_cast w431697 w' 3) ?_)
    norm_num [w738651]
  have w229477 : w'.valuation L' 1728 = 1 := by
    rw [show (1728 : L') = 6 ^ 3 * 2 ^ 3 by norm_num, map_mul, map_pow, map_pow, w738651, w313977]
    norm_num
  have w255646 : w'.valuation L' (constantCoeff U) = 1 := by
    rw [w416294]
    split_ifs
    · exact w229477
    · rw [Valuation.map_neg]; exact w229477
  have w294000 : ∀ n, w'.valuation L' (coeff n φ') ≤ 1 := by
    refine w865281 w' (k := if j₀ = 1728 then 2 else 3)
      (by split_ifs <;> norm_num) rfl
      (fun n => ?_) w255646 (G := G - (j₀ : L'⟦X⟧)) (fun n => ?_) (fun μ => ?_)
    · obtain ⟨z, hz⟩ := w885597 n
      rw [hz]
      exact w848680 w' z
    · rw [map_sub, ← map_intCast (C (R := L')) j₀, coeff_C]
      refine (Valuation.map_sub _ _ _).trans (max_le (w330732 n) ?_)
      split_ifs
      · exact w848680 w' j₀
      · rw [map_zero]; exact zero_le
    · obtain ⟨g, hg⟩ := hcong μ
      rw [hG, hU] at hg
      have key : G - (j₀ : L'⟦X⟧) - Polynomial.aeval (X ^ (if j₀ = 1728 then 2 else 3) * U)
          (trunc μ φ') = (X ^ (if j₀ = 1728 then 2 else 3) * U) ^ μ * g := by
        apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
        rw [map_sub, map_sub, map_intCast, map_mul, map_pow, ← hg, w094988]
      rw [key, mul_pow, ← pow_mul, mul_assoc]
      exact dvd_mul_right _ _
  have w169497 : f u ≠ 0 := (map_ne_zero f).mpr hu0
  have w810211 : w650034 (j₀ : L') (f u) (PowerSeries.map f φ) := w793753 f w691869
  have huniq : ∀ (v : L') (χ₁ χ₂ : L'⟦X⟧), v ≠ 0 → w650034 (j₀ : L') v χ₁ →
      w650034 (j₀ : L') v χ₂ → χ₁ = χ₂ := by
    obtain ⟨P, -, hP⟩ := w261986 j₀ hj
    intro v χ₁ χ₂ w573381 h₁ h₂
    ext n
    rw [(hP L' v χ₁ w573381).1 h₁ n, (hP L' v χ₂ w573381).1 h₂ n]
  have hdesc : ∀ n, w'.valuation L' (coeff n (PowerSeries.map f φ)) ≤ 1 →
      w.valuation L (coeff n φ) ≤ 1 := by
    intro n h
    rw [coeff_map] at h
    exact w803972 w w' he0 w107972 h
  rcases w364336 L' p j₀ (f u) u' hp (w849984 f w098827) w308635 with h | h
  · subst h
    intro n
    apply hdesc
    rw [huniq _ _ _ w169497 w810211 w631750]
    exact w294000 n
  · have w343311 : u' ≠ 0 := left_ne_zero_of_mul_eq_one h
    have hc0 : constantCoeff φ' = 0 := w631750.1
    have hunit : IsUnit (coeff 1 φ') := by rw [w631750.2.1]; exact w343311.isUnit
    have hψ : PowerSeries.subst φ' (φ'.substInvOfIsUnit hunit) = X :=
      PowerSeries.subst_substInvOfIsUnit_left φ' hc0 hunit
    have w280033 := hAI L' j₀ u' φ' _ hj w343311 w631750 (constantCoeff_substInvOfIsUnit _ _) hψ
    rw [inv_eq_of_mul_eq_one_right h] at w280033
    intro n
    apply hdesc
    rw [huniq _ _ _ w169497 w810211 w280033]
    have w411760 : w'.valuation L' u' = 1 := by
      rw [← inv_eq_of_mul_eq_one_left h, map_inv₀, w107972, hu1, one_pow, inv_one]
    refine w865281 w' one_pos (S := φ')
      (U := PowerSeries.mk fun n => coeff (n + 1) φ') ?_ (fun n => ?_) ?_ (G := X) (fun n => ?_)
      (fun μ => ?_) n
    · conv_lhs => rw [PowerSeries.eq_X_mul_shift_add_const φ']
      rw [hc0, map_zero, add_zero, pow_one]
    · rw [coeff_mk]
      exact w294000 (n + 1)
    · rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, zero_add, w631750.2.1, w411760]
    · rw [coeff_X]
      split_ifs
      · rw [map_one]
      · rw [map_zero]; exact zero_le
    · rw [one_mul]
      exact w659740 hc0 hψ μ

end w387988
