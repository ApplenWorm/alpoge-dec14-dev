module
public import P.M18146
import P.M30244
import P.M54984
import P.M84241

@[expose] public section

namespace w387988

open Filter Topology WeierstrassCurve

private lemma w581700 (W : WeierstrassCurve ℚ) {u : ℚ} (hu : u ≠ 0)
    {A B : ℤ} (hA : -27 * W.c₄ = u ^ 4 * A) (hB : -54 * W.c₆ = u ^ 6 * B) :
    ∃ C : VariableChange ℚ, C • W = w923474 A B := by
  have w911673 : u / 6 ≠ 0 := div_ne_zero hu (by norm_num)
  refine ⟨⟨Units.mk0 (u / 6) w911673, -W.b₂ / 12, -W.a₁ / 2, -(W.a₃ + -W.b₂ / 12 * W.a₁) / 2⟩, ?_⟩
  have hc₄ : W.c₄ = -(u ^ 4 * A) / 27 := by linear_combination (-1 / 27 : ℚ) * hA
  have w857313 : W.c₆ = -(u ^ 6 * B) / 54 := by linear_combination (-1 / 54 : ℚ) * hB
  have e₄ : W.a₄ - -W.a₁ / 2 * W.a₃ + 2 * (-W.b₂ / 12) * W.a₂ -
      (-(W.a₃ + -W.b₂ / 12 * W.a₁) / 2 + -W.b₂ / 12 * (-W.a₁ / 2)) * W.a₁ +
      3 * (-W.b₂ / 12) ^ 2 - 2 * (-W.a₁ / 2) * (-(W.a₃ + -W.b₂ / 12 * W.a₁) / 2) = -W.c₄ / 48 := by
    simp only [c₄, b₂, b₄]; ring
  have e₆ : W.a₆ + -W.b₂ / 12 * W.a₄ + (-W.b₂ / 12) ^ 2 * W.a₂ + (-W.b₂ / 12) ^ 3 -
      -(W.a₃ + -W.b₂ / 12 * W.a₁) / 2 * W.a₃ - (-(W.a₃ + -W.b₂ / 12 * W.a₁) / 2) ^ 2 -
      -W.b₂ / 12 * (-(W.a₃ + -W.b₂ / 12 * W.a₁) / 2) * W.a₁ = -W.c₆ / 864 := by
    simp only [c₆, b₂, b₄, b₆]; ring
  ext
  · simp only [variableChange_a₁, w923474]; ring
  · simp only [variableChange_a₂, w923474, b₂]; ring
  · simp only [variableChange_a₃, w923474]; ring
  · simp only [variableChange_a₄, w923474, Units.val_inv_eq_inv_val, Units.val_mk0]
    rw [e₄, hc₄]; field_simp; ring
  · simp only [variableChange_a₆, w923474, Units.val_inv_eq_inv_val, Units.val_mk0]
    rw [e₆, w857313]; field_simp; ring

private lemma w592386 (W : WeierstrassCurve ℚ) (hΔ : W.Δ ≠ 0) :
    ∃ A B : ℤ, w160820 A B ≠ 0 ∧ w102580 A B ∧
      ∃ C : VariableChange ℚ, C • W = w923474 A B := by
  set w451989 : ℕ := W.c₄.den
  set w154343 : ℕ := W.c₆.den
  have hn : ((w451989 * w154343 : ℕ) : ℚ) ≠ 0 := by positivity
  have e₄ : W.c₄ * (w451989 : ℚ) = W.c₄.num := Rat.mul_den_eq_num W.c₄
  have e₆ : W.c₆ * (w154343 : ℚ) = W.c₆.num := Rat.mul_den_eq_num W.c₆
  set A₀ : ℤ := -27 * W.c₄.num * (w451989 : ℤ) ^ 3 * (w154343 : ℤ) ^ 4
  set B₀ : ℤ := -54 * W.c₆.num * (w451989 : ℤ) ^ 6 * (w154343 : ℤ) ^ 5
  have hA₀ : (A₀ : ℚ) = -27 * W.c₄ * ((w451989 * w154343 : ℕ) : ℚ) ^ 4 := by
    simp only [A₀]; push_cast
    linear_combination (27 * (w451989 : ℚ) ^ 3 * (w154343 : ℚ) ^ 4) * e₄
  have hB₀ : (B₀ : ℚ) = -54 * W.c₆ * ((w451989 * w154343 : ℕ) : ℚ) ^ 6 := by
    simp only [B₀]; push_cast
    linear_combination (54 * (w451989 : ℚ) ^ 6 * (w154343 : ℚ) ^ 5) * e₆
  have w341762 : (w160820 A₀ B₀ : ℚ) = -136048896 * ((w451989 * w154343 : ℕ) : ℚ) ^ 12 * W.Δ := by
    simp only [w160820]; push_cast
    rw [hA₀, hB₀]
    push_cast
    linear_combination 78732 * ((w451989 : ℚ) * w154343) ^ 12 * W.c_relation
  have w272412 : w160820 A₀ B₀ ≠ 0 := by
    intro h
    have : (w160820 A₀ B₀ : ℚ) = 0 := by exact_mod_cast h
    rw [w341762] at this
    exact hΔ ((mul_eq_zero.1 this).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hn)))
  obtain ⟨A, B, v, w573381, hR, hAv, w500740⟩ := w240277 A₀ B₀ w272412
  have hD : w160820 A B ≠ 0 := by
    intro h
    apply w272412
    rw [hAv, w500740]
    simp only [w160820] at h ⊢
    linear_combination v ^ 12 * h
  refine ⟨A, B, hD, hR, w581700 W (u := (v : ℚ) / (w451989 * w154343 : ℕ))
    (div_ne_zero (by exact_mod_cast w573381) hn) ?_ ?_⟩
  · have w867524 : (A₀ : ℚ) = (v : ℚ) ^ 4 * A := by exact_mod_cast hAv
    rw [div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 4 hn)]
    linear_combination w867524 - hA₀
  · have w855017 : (B₀ : ℚ) = (v : ℚ) ^ 6 * B := by exact_mod_cast w500740
    rw [div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 6 hn)]
    linear_combination w855017 - hB₀

private lemma w631911 {W W' : WeierstrassCurve ℚ}
    (e : W.toAffine.Point ≃+ W'.toAffine.Point) {a b : ℚ} (ha : a ≠ 0)
    (he : ∀ (x y : ℚ) (h : W.toAffine.Nonsingular x y), ∃ (y' : ℚ)
      (h' : W'.toAffine.Nonsingular (a * x + b) y'), e (.some x y h) = .some (a * x + b) y' h') :
    ∃ C : ℝ, ∀ Q : W.toAffine.Point, |(e Q).naiveHeight - Q.naiveHeight| ≤ C := by
  obtain ⟨C, hC⟩ := w966543 a b ha
  refine ⟨C, fun Q ↦ ?_⟩
  match Q with
  | 0 =>
    have h0 : ∀ V : WeierstrassCurve ℚ, (0 : V.toAffine.Point).naiveHeight = 0 := fun V ↦ by
      rw [Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.xRep_zero]
      simp
    rw [map_zero, h0, h0, sub_self, abs_zero]
    exact (abs_nonneg _).trans (hC 0)
  | .some x y h =>
    obtain ⟨y', h', hxy⟩ := he x y h
    rw [hxy, Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.naiveHeight_eq_logHeight₁,
      Affine.Point.xRep_some, Affine.Point.xRep_some]
    simpa using hC x

private lemma w529867 (hL : w003640) {W : WeierstrassCurve ℚ}
    {A B : ℤ} (hD : w160820 A B ≠ 0) (e : W.toAffine.Point ≃+ w131508 A B) {a b : ℚ}
    (ha : a ≠ 0)
    (he : ∀ (x y : ℚ) (h : W.toAffine.Nonsingular x y), ∃ (y' : ℚ)
      (h' : (w923474 A B).toAffine.Nonsingular (a * x + b) y'),
      e (.some x y h) = .some (a * x + b) y' h') (P : W.toAffine.Point) :
    Tendsto (fun m : ℕ ↦ ((2 ^ m) • P).naiveHeight / 4 ^ m) atTop (𝓝 (w633609 (e P))) := by
  obtain ⟨C, hC⟩ := w631911 e ha he
  have hdiff : Tendsto (fun m : ℕ ↦ ((2 ^ m) • e P).naiveHeight / 4 ^ m -
      ((2 ^ m) • P).naiveHeight / 4 ^ m) atTop (𝓝 0) := by
    have w969259 : Tendsto (fun m : ℕ ↦ C / (4 : ℝ) ^ m) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    refine squeeze_zero_norm (fun m ↦ ?_) w969259
    rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ m)]
    gcongr
    have h := hC ((2 ^ m) • P)
    rwa [map_nsmul] at h
  simpa using (hL A B hD (e P)).sub hdiff

private lemma w987009 {W : WeierstrassCurve ℚ} (h : W.toAffine.Point → ℝ) (h0 : h 0 = 0)
    (hs : ∀ x y hxy, h (.some x y hxy) = Real.log (max |((x.num : ℤ) : ℝ)| ((x.den : ℕ) : ℝ))) :
    h = fun Q ↦ Q.naiveHeight := by
  funext Q
  match Q with
  | 0 =>
    rw [h0, Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.xRep_zero]
    simp
  | .some x y hxy =>
    rw [hs, Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.xRep_some]
    simp [Rat.logHeight₁_eq_log_max, Nat.cast_max, Nat.cast_natAbs]

theorem w749818 : w290766 := by
  intro hL c t hc w634877 w863199 W hΔ
  obtain ⟨A, B, hD, hR, C, hC⟩ := w592386 W hΔ
  obtain ⟨e, a, b, ha, he⟩ : ∃ e : W.toAffine.Point ≃+ w131508 A B, ∃ a b : ℚ, a ≠ 0 ∧
      ∀ (x y : ℚ) (h : W.toAffine.Nonsingular x y), ∃ (y' : ℚ)
        (h' : (w923474 A B).toAffine.Nonsingular (a * x + b) y'),
        e (.some x y h) = .some (a * x + b) y' h' := by
    have key : ∀ W₂ : WeierstrassCurve ℚ, C • W = W₂ →
        ∃ e : W.toAffine.Point ≃+ W₂.toAffine.Point, ∃ a b : ℚ, a ≠ 0 ∧
          ∀ (x y : ℚ) (h : W.toAffine.Nonsingular x y), ∃ (y' : ℚ)
            (h' : W₂.toAffine.Nonsingular (a * x + b) y'),
            e (.some x y h) = .some (a * x + b) y' h' := by
      rintro _ rfl
      exact w130068 W C
    exact key _ hC
  refine ⟨fun s hs ↦ ?_, fun h h0 hh P hP ↦ ?_⟩
  · have hcard := w863199 A B hD (s.map e.toEquiv.toEmbedding) (by
      intro Q hQ
      obtain ⟨P, hP, rfl⟩ := Finset.mem_map.1 hQ
      simpa using e.toAddMonoidHom.isOfFinAddOrder (hs P hP))
    simpa using hcard
  · obtain rfl := w987009 h h0 hh
    rw [(w529867 hL hD e ha he P).limUnder_eq]
    have hnt : ¬ IsOfFinAddOrder (e P) := by
      intro h
      apply hP
      simpa using e.symm.toAddMonoidHom.isOfFinAddOrder h
    have w800715 := w634877 A B hD hR (e P) hnt
    have w513829 : Real.log 2 ≤ w444119 A B := Real.log_le_log (by norm_num) (le_max_right _ _)
    have hJ' : (1 / 2 : ℝ) ≤ w444119 A B := by linarith [Real.log_two_gt_d9]
    nlinarith

end w387988
