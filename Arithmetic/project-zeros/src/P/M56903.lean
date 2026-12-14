module

public import P.M26907
public import P.M39691
public import P.M33625

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w066218

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w474772 {x : ℝ} (hx : 3 ≤ x) :
    1 ≤ ⌈x * Real.log x ^ 2⌉₊ / 2 ∧ (⌈x * Real.log x ^ 2⌉₊ : ℝ) ≤ x ^ 4 := by
  have hx0 : 0 < x := by linarith
  have he : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
  have w502370 : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have w922451 : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
  have w667311 : 1 ≤ Real.log x ^ 2 := one_le_pow₀ w502370
  have hy : (1 : ℝ) < x * Real.log x ^ 2 := by nlinarith
  have h2 : 1 < ⌈x * Real.log x ^ 2⌉₊ := Nat.lt_ceil.2 (by exact_mod_cast hy)
  refine ⟨by omega, ?_⟩
  have hc := Nat.ceil_lt_add_one (mul_nonneg hx0.le (sq_nonneg (Real.log x)))
  have hsq : Real.log x ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by linarith) w922451 2
  have h3 : x * Real.log x ^ 2 ≤ x ^ 3 := by
    calc x * Real.log x ^ 2 ≤ x * x ^ 2 := mul_le_mul_of_nonneg_left hsq hx0.le
      _ = x ^ 3 := by ring
  have hx3 : 1 ≤ x ^ 3 := one_le_pow₀ (by linarith)
  have h4 : x ^ 4 = x * x ^ 3 := by ring
  nlinarith [mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hx3)]

theorem w327501 {x a : ℝ} (hx : 1 ≤ x) (ha : 0 ≤ a) : x ^ 4 ≤ x ^ (4 * (a + 30)) := by
  have h := Real.rpow_le_rpow_of_exponent_le hx (show (4 : ℝ) ≤ 4 * (a + 30) by linarith)
  have e : x ^ (4 : ℝ) = x ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast]
    norm_num
  rwa [e] at h

theorem w099301 {x a : ℝ} (hx : 1 ≤ x) (ha : 0 ≤ a) : x ≤ x ^ (a + 30) := by
  have h := Real.rpow_le_rpow_of_exponent_le hx (show (1 : ℝ) ≤ a + 30 by linarith)
  rwa [Real.rpow_one] at h

variable (E : w541013 L)

theorem w875054 (j : ℕ) : 0 < E.w368455 j :=
  mul_pos E.g.w751549 (Real.exp_pos _)

theorem w849238 {i j : ℕ} (h : i ≤ j) : E.w368455 i ≤ E.w368455 j := by
  unfold w541013.w368455
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) E.g.w751549.le
  have hN : (0 : ℝ) ≤ E.N₁ := Nat.cast_nonneg _
  have hij : (i : ℝ) ≤ j := by exact_mod_cast h
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hij hN) E.g.w890138.le

theorem w038280 {j : ℕ} {μ : ℝ} (h : μ ∈ E.w317654 j) : E.w368455 j < μ := by
  simp only [w541013.w317654, Set.mem_iUnion, exists_prop] at h
  obtain ⟨t, ht, hμ⟩ := h
  simp only [w541013.v205952, Finset.mem_Ico] at ht
  have hη := E.g.w890138
  have hβ := E.g.w751549
  obtain ⟨h1, -⟩ := hμ
  refine lt_of_le_of_lt ?_ h1
  unfold w541013.w368455
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hβ.le
  have w268762 : ((j : ℝ) * E.N₁) ≤ t := by exact_mod_cast ht.1
  exact mul_le_mul_of_nonneg_right w268762 hη.le

end w920300.w066218

namespace w920300.w017958

open w883580 w883580.Field w357961 w357961.w080701 w903466
open w920300.w066218

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w800670 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ w402844 : ℕ, c₀ ≤ w402844 → ∀ (w908345 w066321 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (w231743 : w177254 L β₀ A a c B) (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321), x₀ ≤ w231743.x → ∀ p : R.supp,
      1 ≤ w231743.w246276 / 2 ∧ (w231743.w246276 : ℝ) ≤ (R.L' p).Z ∧ 0 < ((R.L' p).A : ℝ) ∧
      ((w231743.w246276 / 2 : ℕ) : ℝ) * (2 * w231743.a₀) / (R.L' p).P ≤ (R.L' p).A ∧
      ∀ (k : R.w558414) (τ : L ≃ₐ[ℚ] L) (j : ℕ), (R.L' p).flat w231743.a₀ (R.S k) τ j ≠ 0 →
        j + (R.L' p).m₁ < (R.L' p).w646443 ∧ (R.L' p).w368455 (j + 1) ≤ 2 * w231743.a₀ := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₀, hc₀⟩ := w497097.v075138 (L := L) β₀ A a K₀ Q cH
  refine ⟨c₀, fun w402844 w380836 w908345 w066321 c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hc₀ w402844 w380836 w908345 w066321 c B
  refine ⟨max x₁ 3, fun w231743 R hx p => ?_⟩
  have hx3 : (3 : ℝ) ≤ w231743.x := le_trans (le_max_right _ _) hx
  have hF := (hx₁ w231743 R (le_trans (le_max_left _ _) hx)).1
  have hx0 : 0 < w231743.x := by linarith
  have ha := R.w128842
  obtain ⟨w663627, w125084⟩ := w474772 hx3
  have w091341 : (w231743.w246276 : ℝ) ≤ w231743.x ^ 4 := w125084
  have w094685 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.w639599.one_lt.le
  have hcard : 3 ≤ 10 * Fintype.card (L ≃ₐ[ℚ] L) := by
    have := Fintype.card_pos_iff.2 ⟨(1 : L ≃ₐ[ℚ] L)⟩
    omega
  have hq3 : (R.q₀ : ℝ) ^ 3 ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
    pow_le_pow_right₀ w094685 hcard
  have w501123 := w327501 (by linarith : (1 : ℝ) ≤ w231743.x) ha
  have w496086 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := one_le_pow₀ w094685
  have w551015 : 0 ≤ w231743.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
  have w921384 : (w231743.w246276 : ℝ) * (R.q₀ : ℝ) ^ 3 ≤ R.Z := by
    calc (w231743.w246276 : ℝ) * (R.q₀ : ℝ) ^ 3 ≤ w231743.x ^ (4 * (a + 30)) * (R.q₀ : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right (w091341.trans w501123) (by positivity)
      _ = (R.q₀ : ℝ) ^ 3 * w231743.x ^ (4 * (a + 30)) := mul_comm _ _
      _ ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * w231743.x ^ (4 * (a + 30)) :=
          mul_le_mul_of_nonneg_right hq3 w551015
      _ ≤ R.Z := R.w357577
  have w176121 : (w231743.w246276 : ℝ) ≤ R.Z := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) w231743.w246276) (sub_nonneg.2 w496086)]
  have w019127 : 0 < R.Z := by linarith [R.w472339]
  have hh : 0 < w231743.h := lt_of_lt_of_le (pow_pos w019127 _) R.w723118
  have w742972 : w231743.a₀ = w231743.h * w231743.x := rfl
  have ha₀ : 0 < w231743.a₀ := by rw [w742972]; exact mul_pos hh hx0
  have w190203 : (0 : ℝ) < (R.q₀ : ℝ) ^ 3 := pow_pos (by linarith) 3
  have w869705 : 0 < R.β := by rw [R.β_eq]; exact div_pos (mul_pos hh hx0) w190203
  have w478534 : (R.L' p).Z = R.Z := rfl
  have w409569 : (R.L' p).g.β = R.β := R.w174129 p.1 p.2
  have hA : ((R.L' p).A : ℝ) = R.β * R.Z := by
    show (((R.L' p).g.β * (R.L' p).Z).toNNReal : ℝ) = _
    rw [w409569, w478534, Real.coe_toNNReal _ (mul_pos w869705 w019127).le]
  refine ⟨w663627, w176121, by rw [hA]; exact mul_pos w869705 w019127, ?_, ?_⟩
  · rw [hA]
    have hP : (1 : ℝ) ≤ ((R.L' p).P : ℝ) := by
      have h5 : 1 ≤ (R.L' p).P := le_trans (by norm_num) (R.L' p).w982104
      exact_mod_cast h5
    have hd : ((w231743.w246276 / 2 : ℕ) : ℝ) * 2 ≤ w231743.w246276 := by exact_mod_cast Nat.div_mul_le_self w231743.w246276 2
    have hnum : 0 ≤ ((w231743.w246276 / 2 : ℕ) : ℝ) * (2 * w231743.a₀) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith)
    calc ((w231743.w246276 / 2 : ℕ) : ℝ) * (2 * w231743.a₀) / (R.L' p).P ≤ ((w231743.w246276 / 2 : ℕ) : ℝ) * (2 * w231743.a₀) :=
          div_le_self hnum hP
      _ ≤ w231743.w246276 * w231743.a₀ := by nlinarith
      _ ≤ R.β * R.Z := by
          rw [R.β_eq, w742972, div_mul_eq_mul_div, le_div_iff₀ w190203]
          nlinarith [mul_le_mul_of_nonneg_left w921384 (mul_pos hh hx0).le]
  · intro k τ j w947021
    have w612022 := hF p (R.w600635 k)
    rcases ((R.L' p).w317654 j).eq_empty_or_nonempty with hj | ⟨μ, hμ⟩
    · exact absurd (w920300.w317590.w925982 (E := R.L' p) (a₀ := w231743.a₀) (S := R.S) k τ j hj)
        w947021
    have w573381 : ((R.L' p).flat w231743.a₀ (R.S k) τ j : ℝ) ≤ R.S k τ (Real.log (w231743.a₀ / μ)) :=
      w920300.w317590.w255053 w612022 ⟨k, rfl⟩ τ j hμ
    have h1 : (1 : ℝ) ≤ ((R.L' p).flat w231743.a₀ (R.S k) τ j : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 w947021
    have hS : R.S k τ (Real.log (w231743.a₀ / μ)) ≠ 0 := by
      intro h0
      rw [h0] at w573381
      linarith
    have hsupp := (w612022.supp ⟨k, rfl⟩ τ (Real.log (w231743.a₀ / μ)) hS).2
    have w800715 := w038280 (R.L' p) hμ
    have hμ0 : 0 < μ := lt_trans (w875054 (R.L' p) j) w800715
    have w952903 : w231743.a₀ * Real.exp (-Real.log (w231743.a₀ / μ)) = μ := by
      rw [Real.exp_neg, Real.exp_log (div_pos ha₀ hμ0)]
      field_simp
    rw [w952903] at hsupp
    have w691230 : (R.L' p).m₁ ≤ (R.L' p).w646443 := (R.L' p).w940696
    have w350317 : j + (R.L' p).m₁ < (R.L' p).w646443 := by
      by_contra hc
      push_neg at hc
      have := w849238 (R.L' p) (show (R.L' p).w646443 - (R.L' p).m₁ ≤ j by omega)
      linarith
    refine ⟨w350317, (w849238 (R.L' p) (show j + 1 ≤ (R.L' p).w646443 - (R.L' p).m₁ by omega)).trans ?_⟩
    have htop : R.β * Real.exp ((((R.L' p).w646443 : ℝ) - 1 - (R.L' p).m₁) * (R.L' p).N₁ * (R.L' p).g.η) <
        w231743.a₀ := R.w183221 p.1 p.2
    have w113729 : ((R.L' p).N₁ : ℝ) * (R.L' p).m₁ * (R.L' p).g.η = Real.log ((R.L' p).P : ℝ) :=
      (R.L' p).w484530
    have hm1 : (R.L' p).m₁ = ⌈Real.log ((R.L' p).P : ℝ) * w231743.x ^ (a + 30)⌉₊ := R.w067251 p.1 p.2
    have w929839 : Real.log ((R.L' p).P : ℝ) * w231743.x ^ (a + 30) ≤ (R.L' p).m₁ := by
      rw [hm1]
      exact Nat.le_ceil _
    have w464893 : 0 < Real.log ((R.L' p).P : ℝ) := by
      have h5 : 1 < (R.L' p).P := lt_of_lt_of_le (by norm_num) (R.L' p).w982104
      exact Real.log_pos (by exact_mod_cast h5)
    have hc0 : 0 ≤ ((R.L' p).N₁ : ℝ) * (R.L' p).g.η :=
      mul_nonneg (Nat.cast_nonneg _) (R.L' p).g.w890138.le
    have hX : 3 ≤ w231743.x ^ (a + 30) := hx3.trans (w099301 (by linarith) ha)
    have w672386 : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * (R.L' p).m₁ = Real.log ((R.L' p).P : ℝ) := by
      rw [← w113729]
      ring
    have e1 : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * (Real.log ((R.L' p).P : ℝ) * w231743.x ^ (a + 30)) ≤
        Real.log ((R.L' p).P : ℝ) :=
      (mul_le_mul_of_nonneg_left w929839 hc0).trans w672386.le
    have w562137 : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * w231743.x ^ (a + 30) ≤ 1 := by
      by_contra hcon
      push_neg at hcon
      have h3 := mul_lt_mul_of_pos_left hcon w464893
      have h4 : Real.log ((R.L' p).P : ℝ) * (((R.L' p).N₁ : ℝ) * (R.L' p).g.η * w231743.x ^ (a + 30)) =
          ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * (Real.log ((R.L' p).P : ℝ) * w231743.x ^ (a + 30)) := by ring
      linarith
    have w009678 : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η ≤ Real.log 2 := by
      nlinarith [Real.log_two_gt_d9, mul_nonneg hc0 (sub_nonneg.2 hX)]
    have w347995 : Real.exp (((R.L' p).N₁ : ℝ) * (R.L' p).g.η) ≤ 2 :=
      (Real.exp_le_exp.2 w009678).trans (Real.exp_log (by norm_num)).le
    have hsplit : (R.L' p).w368455 ((R.L' p).w646443 - (R.L' p).m₁) =
        R.β * Real.exp ((((R.L' p).w646443 : ℝ) - 1 - (R.L' p).m₁) * (R.L' p).N₁ * (R.L' p).g.η) *
          Real.exp (((R.L' p).N₁ : ℝ) * (R.L' p).g.η) := by
      have e : (((R.L' p).w646443 : ℝ) - (R.L' p).m₁) * (R.L' p).N₁ * (R.L' p).g.η =
          (((R.L' p).w646443 : ℝ) - 1 - (R.L' p).m₁) * (R.L' p).N₁ * (R.L' p).g.η +
            (R.L' p).N₁ * (R.L' p).g.η := by ring
      unfold w541013.w368455
      rw [w409569, Nat.cast_sub w691230, e, Real.exp_add]
      ring
    rw [hsplit]
    calc R.β * Real.exp ((((R.L' p).w646443 : ℝ) - 1 - (R.L' p).m₁) * (R.L' p).N₁ * (R.L' p).g.η) *
          Real.exp (((R.L' p).N₁ : ℝ) * (R.L' p).g.η) ≤
          w231743.a₀ * Real.exp (((R.L' p).N₁ : ℝ) * (R.L' p).g.η) :=
          mul_le_mul_of_nonneg_right htop.le (Real.exp_pos _).le
      _ ≤ w231743.a₀ * 2 := mul_le_mul_of_nonneg_left w347995 ha₀.le
      _ = 2 * w231743.a₀ := mul_comm _ _

end w920300.w017958

end
