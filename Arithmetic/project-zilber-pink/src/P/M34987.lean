module
public import P.M54655
public import P.M93467
public import P.M38631
public import P.M09413
public import P.M13912
public import P.M04850
public import P.M48546

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace w883580.Field
open w357961 w903466 v767560 w080701
namespace w569962
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : v166225 L} {k : ℕ}

theorem w947080 : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ}, 1 ≤ k → ∀ (E : h.w555175 k), E.w932892 (0, 1) →
    ∀ {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit}, h.w081161 E s W → ∀ n : ℤ,
      h.w445346 (w868010 E s n (2 * ∑ v, s v + 1)) +
          ∑ v, ∑ i ∈ Finset.range (s v), h.w445346 ((E.z v).step ((((n + 1) * s v - i : ℤ)) : ℝ)) -
          c * ((∑ v, s v : ℕ) : ℝ) ^ 2 * Real.log (2 * E.H) * (w322504.w553964 (W (n - 3)) - w322504.w553964 (W (n + 2))) -
          c * (∑ v, s v : ℕ) * Real.log (24 * (∑ v, s v : ℕ)) ≤
        h.w445346 (w868010 E s (n + 1) (3 * ∑ v, s v + 1)) := by
  obtain ⟨C, w821773, w018716⟩ := w670120.w840021 (h := h)
  have w203211 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set a : ℝ := Real.log C / Real.log 2 with ha
  set w577489 : ℝ := Real.log (Fintype.card h.D) with w811978
  have ha0 : 0 ≤ a := div_nonneg (Real.log_natCast_nonneg C) w203211.le
  have hD0 : 0 ≤ w577489 := Real.log_natCast_nonneg _
  refine ⟨4 * (a + 3) + 36 + 36 * w577489, by linarith, ?_⟩
  intro k hk E h₀ s W hW n
  obtain ⟨w141995, hinj, hN, w723505⟩ := w018716 hk E h₀ hW n (e := 2 * ∑ v, s v + 1) le_rfl
  have w917250 : 1 ≤ ∑ v, s v :=
    (hW.pos ⟨0, hk⟩).trans (Finset.single_le_sum (fun v _ => Nat.zero_le (s v)) (Finset.mem_univ _))
  have w119855 : 1 ≤ E.H := E.one_le
  set Z := w904492.w264436 fun p : (Σ v, Fin (s v)) => (E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ)
    with w512847
  have w193155 : h.W.v968609 Z := w670120.w158285 fun p => (E.fin p.1).2 _
  have w849535 := w683103 E s n (2 * ∑ v, s v + 1)
  have w429428 : h.W.v968609 ((w868010 E s n (2 * ∑ v, s v + 1)).w530411 Z) := w670120.w535092 w849535 w193155
  have w105403 : h.W.v968609 (v747052.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2))) :=
    w670120.w385546 (hW.word _)
  have hle := w670120.w195696 E hW n
  rw [show 2 * ∑ v, s v + 1 + ∑ v, s v - 1 = 3 * ∑ v, s v by omega] at hN
  have hN1 : 1 ≤ C * (2 * E.H) ^ (3 * ∑ v, s v) :=
    Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (pow_ne_zero _ (by omega)))
  have hcard : Fintype.card (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) = 2 * ∑ v, s v + 1 + ∑ v, s v := by
    simp [Fintype.card_sum, Fintype.card_sigma]
  have hrel := h.toExt.w653780 w429428 w105403 hle w141995 hinj hN1 hN
  rw [w723505, w670120.w229920 (by rw [hcard, Fintype.card_fin]) w141995 hinj (hW.word _), hcard,
    Fintype.card_fin] at hrel
  have w472208 : h.w445346 ((w868010 E s n (2 * ∑ v, s v + 1)).w530411 Z) =
      h.w445346 (w868010 E s n (2 * ∑ v, s v + 1)) +
        ∑ v, ∑ i ∈ Finset.range (s v), h.w445346 ((E.z v).step ((((n + 1) * s v - i : ℤ)) : ℝ)) := by
    rw [h.toExt.w280171 _ _ w849535 w193155, w512847, h.toExt.w488049 (fun p : (Σ v, Fin (s v)) =>
      (E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ)) fun p => (E.fin p.1).2 _, Fintype.sum_sigma]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    exact Fin.sum_univ_eq_sum_range (fun i => h.w445346 ((E.z v).step ((((n + 1) * s v - i : ℤ)) : ℝ))) (s v)
  have hT : h.w445346 (w868010 E s (n + 1) (2 * ∑ v, s v + 1 + ∑ v, s v)) =
      h.w445346 (w868010 E s (n + 1) (3 * ∑ v, s v + 1)) := by
    rw [show 2 * ∑ v, s v + 1 + ∑ v, s v = 3 * ∑ v, s v + 1 by omega]
  rw [w472208, hT] at hrel
  have w660569 := w670120.w318065 hk E hW n
  have w653423 : w322504.w553964 (v747052.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2))) =
      ((2 * ∑ v, s v + 1 + ∑ v, s v : ℕ) : ℝ) * w322504.w553964 (W (n + 2)) := by
    rw [w322504.w814998, hcard]
  have hΔ : 0 ≤ w322504.w553964 (W (n - 3)) - w322504.w553964 (W (n + 2)) :=
    sub_nonneg.2 (w322504.w168669 (hW.anti (by omega)))
  have hc3 : ((3 * ∑ v, s v + 1 : ℕ) : ℝ) = 3 * ((∑ v, s v : ℕ) : ℝ) + 1 := by push_cast; ring
  have w009678 : ((2 * ∑ v, s v + 1 + ∑ v, s v : ℕ) : ℝ) = 3 * ((∑ v, s v : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [hc3] at w660569
  rw [w009678] at w653423 hrel
  have w091241 : (1 : ℝ) ≤ (E.H : ℝ) := by exact_mod_cast w119855
  have hσ : (1 : ℝ) ≤ ((∑ v, s v : ℕ) : ℝ) := by exact_mod_cast w917250
  have w083485 : ((C * (2 * E.H) ^ (3 * ∑ v, s v) : ℕ) : ℝ) = (C : ℝ) * (2 * (E.H : ℝ)) ^ (3 * ∑ v, s v) := by
    push_cast; ring
  have w587115 : Real.log ((C * (2 * E.H) ^ (3 * ∑ v, s v) : ℕ) : ℝ) =
      Real.log C + 3 * ((∑ v, s v : ℕ) : ℝ) * Real.log (2 * E.H) := by
    rw [w083485, Real.log_mul (by exact_mod_cast (show C ≠ 0 by omega)) (pow_ne_zero _ (by linarith)),
      Real.log_pow]
    push_cast
    ring
  have w048902 : 0 ≤ Real.log ((C * (2 * E.H) ^ (3 * ∑ v, s v) : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have hM1 : 3 * w894435 (2 * ∑ v, s v + 1 + ∑ v, s v + 2 * (2 * ∑ v, s v + 1 + ∑ v, s v)) ≤
      36 * ((∑ v, s v : ℕ) : ℝ) * Real.log (24 * (∑ v, s v : ℕ)) := by
    have h1 : w894435 (2 * ∑ v, s v + 1 + ∑ v, s v + 2 * (2 * ∑ v, s v + 1 + ∑ v, s v)) ≤ w894435 (12 * ∑ v, s v) :=
      w818903 (by omega)
    have h2 : w894435 (12 * ∑ v, s v) = 12 * ((∑ v, s v : ℕ) : ℝ) * Real.log (24 * (∑ v, s v : ℕ)) := by
      unfold w894435
      push_cast
      ring_nf
    linarith
  have w940824 : 1 ≤ Real.log (24 * ((∑ v, s v : ℕ) : ℝ)) := by
    have he : Real.exp 1 ≤ 24 * ((∑ v, s v : ℕ) : ℝ) := by
      have := Real.exp_one_lt_d9
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos 1) he
  set σ : ℝ := ((∑ v, s v : ℕ) : ℝ) with w978826
  set ℓ : ℝ := Real.log (2 * (E.H : ℝ)) with w832117
  set Δ : ℝ := w322504.w553964 (W (n - 3)) - w322504.w553964 (W (n + 2)) with w963605
  set w494742 : ℝ := Real.log (24 * σ) with w400445
  set w900349 : ℝ := Real.log ((C * (2 * E.H) ^ (3 * ∑ v, s v) : ℕ) : ℝ) with w169210
  have w788689 : Real.log 2 ≤ ℓ := Real.log_le_log (by norm_num) (by linarith)
  have w122429 : 0 ≤ ℓ := w203211.le.trans w788689
  have w729679 : w900349 ≤ (a + 3) * σ * ℓ := by
    rw [w587115]
    have h0 : Real.log C = a * Real.log 2 := by rw [ha, div_mul_cancel₀ _ w203211.ne']
    have h1 : a * Real.log 2 ≤ a * ℓ := mul_le_mul_of_nonneg_left w788689 ha0
    have h2 : a * ℓ * 1 ≤ a * ℓ * σ := mul_le_mul_of_nonneg_left hσ (mul_nonneg ha0 w122429)
    nlinarith
  have w728137 : (w322504.w553964 ((w868010 E s n (2 * ∑ v, s v + 1)).w530411 Z) -
      w322504.w553964 (v747052.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2)))) * w900349 ≤
      (4 * (a + 3) + 36 + 36 * w577489) * σ ^ 2 * ℓ * Δ := by
    have hX : w322504.w553964 ((w868010 E s n (2 * ∑ v, s v + 1)).w530411 Z) -
        w322504.w553964 (v747052.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2))) ≤ (3 * σ + 1) * Δ := by
      rw [w653423, w963605]
      nlinarith
    have hP : 0 ≤ Δ * (a + 3) * σ * ℓ :=
      mul_nonneg (mul_nonneg (mul_nonneg hΔ (by linarith)) (by linarith)) w122429
    have hQ : 0 ≤ σ ^ 2 * ℓ * Δ := mul_nonneg (mul_nonneg (by positivity) w122429) hΔ
    have h1 := mul_le_mul_of_nonneg_right hX w048902
    have h2 : (3 * σ + 1) * Δ * w900349 ≤ (3 * σ + 1) * Δ * ((a + 3) * σ * ℓ) :=
      mul_le_mul_of_nonneg_left w729679 (mul_nonneg (by linarith) hΔ)
    have h3 : (3 * σ + 1) * (Δ * (a + 3) * σ * ℓ) ≤ (4 * σ) * (Δ * (a + 3) * σ * ℓ) :=
      mul_le_mul_of_nonneg_right (by linarith) hP
    have h4 : 0 ≤ (36 + 36 * w577489) * (σ ^ 2 * ℓ * Δ) := mul_nonneg (by linarith) hQ
    linarith [h1, h2, h3, h4]
  have hM2 : 3 * ((3 * σ + 1) + 2 * (3 * σ + 1)) * w577489 ≤ 36 * w577489 * σ * w494742 := by
    have h1 : 0 ≤ w577489 * (σ - 1) := mul_nonneg hD0 (by linarith)
    have h2 : 0 ≤ w577489 * σ * (w494742 - 1) := mul_nonneg (mul_nonneg hD0 (by linarith)) (by linarith)
    linarith only [h1, h2]
  have hA : 0 ≤ 4 * (a + 3) * σ * w494742 := by
    have : 0 ≤ w494742 := by linarith
    positivity
  linarith only [hrel, w728137, hM1, hM2, hA]

end w569962
end w883580.Field
