module

public import P.M15119
public import P.M74424

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators NNReal

namespace w920300.w716291

open w541013

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w736066 (E : w541013 L) {κ : Type} [Fintype κ] {a₀ : ℝ} {S : κ → (L ≃ₐ[ℚ] L) → ℝ → ℝ} {n J : ℕ}
    (ha : 0 < a₀) (hnn : ∀ k τ u, 0 ≤ S k τ u) (w083233 : ∀ k τ u, ∃ m : ℕ, S k τ u = m)
    (w325597 : ∀ τ u, ∑ k, S k τ u ≤ n)
    (hsupp : ∀ k τ u, S k τ u ≠ 0 →
      E.g.β < a₀ * Real.exp (-u) ∧ a₀ * Real.exp (-u) ≤ E.w368455 (E.w646443 - E.m₁))
    (w498352 : ∀ τ, ∃ s : Finset ℝ, s.card ≤ J ∧
      ∀ k u u', (∀ v ∈ s, v < min u u' ∨ max u u' < v) → S k τ u = S k τ u')
    (m : ℕ) :
    ∑ k, w060503 m (fun τ => w741107 a₀ (S k τ)) (E.v500975 (w375367 E a₀ (S k))) ≤
      Fintype.card (L ≃ₐ[ℚ] L) * n * (E.w646443 * E.g.η + J * (E.w348346 + 2 * E.g.η)) := by
  classical
  choose s hs w718680 using w498352
  have hβ := E.g.w751549
  have hη := E.g.w890138
  have w000845 : 0 ≤ E.w348346 := mul_nonneg (by
    have : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.w477225
    linarith) hη.le
  have hpos : ∀ j, 0 < E.w368455 j := fun j => mul_pos hβ (Real.exp_pos _)
  have hAs : ∀ k τ d μ, (w741107 a₀ (S k τ) d μ : ℝ) ≠ 0 → E.g.β < μ ∧ μ ≤ E.w368455 E.w646443 := by
    intro k τ d μ w713276
    have hμ : 0 < μ := by
      by_contra hle
      apply w713276
      unfold w741107
      rw [if_neg (fun h' => hle h'.1)]
      simp
    rw [w648685 hμ] at w713276
    have hS : S k τ (Real.log (a₀ / μ)) ≠ 0 := by
      intro h0
      apply w713276
      rw [h0, if_neg (not_lt.2 (Nat.cast_nonneg d))]
    obtain ⟨h1, h2⟩ := hsupp k τ _ hS
    have w421773 : a₀ * Real.exp (-Real.log (a₀ / μ)) = μ := by
      rw [Real.exp_neg, Real.exp_log (div_pos ha hμ), inv_div]
      field_simp
    rw [w421773] at h1 h2
    exact ⟨h1, h2.trans (w716291.w849238 E (Nat.sub_le _ _))⟩
  have hBs : ∀ k τ d μ, (E.v500975 (w375367 E a₀ (S k)) τ d μ : ℝ) ≠ 0 → E.g.β < μ ∧ μ ≤ E.w368455 E.w646443 := by
    intro k τ d μ w713276
    by_cases hμ : ∃ j < E.w646443, μ ∈ E.w317654 j
    · obtain ⟨j, hj, w257032⟩ := hμ
      exact w716291.w242014 E hj w257032
    · push_neg at hμ
      exact absurd (w716291.w157849 E _ τ d hμ) w713276
  have w940575 : ∀ k τ d μ, 0 ≤ (w741107 a₀ (S k τ) d μ : ℝ) ∧ (w741107 a₀ (S k τ) d μ : ℝ) ≤ 1 := by
    intro k τ d μ
    unfold w741107
    split_ifs <;> simp
  have w871779 : ∀ k τ d μ, 0 ≤ (E.v500975 (w375367 E a₀ (S k)) τ d μ : ℝ) ∧
      (E.v500975 (w375367 E a₀ (S k)) τ d μ : ℝ) ≤ 1 := by
    intro k τ d μ
    by_cases hμ : ∃ j < E.w646443, μ ∈ E.w317654 j
    · obtain ⟨j, hj, w257032⟩ := hμ
      rw [w716291.w584247 E _ τ d hj w257032]
      split_ifs <;> norm_num
    · push_neg at hμ
      rw [w716291.w157849 E _ τ d hμ]
      norm_num
  have habs : ∀ x : ℝ, 0 ≤ x ∧ x ≤ 1 → |x| ≤ 1 := fun x hx => by rw [abs_of_nonneg hx.1]; exact hx.2
  have w106705 : ∀ k τ d, AEStronglyMeasurable (fun μ => (w741107 a₀ (S k τ) d μ : ℝ))
      (volume.restrict (Set.Ioi 0)) := by
    intro k τ d
    refine (w231253 (b := 0) ha (w718680 τ k)
      (fun x => if (d : ℝ) < x then (1 : ℝ) else 0)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with μ hμ
    simp only [sub_zero]
    rw [w648685 hμ]
  have w536209 : ∀ k τ d, AEStronglyMeasurable (fun μ => (E.v500975 (w375367 E a₀ (S k)) τ d μ : ℝ))
      (volume.restrict (Set.Ioi 0)) := by
    intro k τ d
    refine (Measurable.coe_nnreal_real ?_).aestronglyMeasurable
    show Measurable fun μ => ∑ j ∈ Finset.range E.w646443,
      (if d < w375367 E a₀ (S k) τ j then (E.w317654 j).indicator 1 μ else 0)
    refine Finset.measurable_sum _ fun j _ => ?_
    by_cases hd : d < w375367 E a₀ (S k) τ j
    · simp only [hd, if_true]
      exact measurable_one.indicator (w716291.w122375 E j)
    · simp only [hd, if_false]
      exact measurable_const
  have w824370 : ∀ k τ d, IntegrableOn (fun μ => (w741107 a₀ (S k τ) d μ : ℝ) * w741107 a₀ (S k τ) d μ / μ)
      (Set.Ioi 0) := fun k τ d => w527436 hβ (w106705 k τ d) (w106705 k τ d)
        (fun μ => habs _ (w940575 k τ d μ)) (fun μ => habs _ (w940575 k τ d μ)) (hAs k τ d)
  have w917417 : ∀ k τ d, IntegrableOn (fun μ => (E.v500975 (w375367 E a₀ (S k)) τ d μ : ℝ) *
      E.v500975 (w375367 E a₀ (S k)) τ d μ / μ) (Set.Ioi 0) := fun k τ d => w527436 hβ (w536209 k τ d)
        (w536209 k τ d) (fun μ => habs _ (w871779 k τ d μ)) (fun μ => habs _ (w871779 k τ d μ)) (hBs k τ d)
  have hab : ∀ k τ d, IntegrableOn (fun μ => (w741107 a₀ (S k τ) d μ : ℝ) *
      E.v500975 (w375367 E a₀ (S k)) τ d μ / μ) (Set.Ioi 0) := fun k τ d => w527436 hβ (w106705 k τ d)
        (w536209 k τ d) (fun μ => habs _ (w940575 k τ d μ)) (fun μ => habs _ (w871779 k τ d μ)) (hAs k τ d)
  have w223204 : ∀ k τ d, IntegrableOn (fun μ => ((w741107 a₀ (S k τ) d μ : ℝ) -
      E.v500975 (w375367 E a₀ (S k)) τ d μ) ^ 2 / μ) (Set.Ioi 0) := by
    intro k τ d
    refine (((w824370 k τ d).add (w917417 k τ d)).sub ((hab k τ d).const_mul 2)).congr (ae_of_all _ fun μ => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  set good : (L ≃ₐ[ℚ] L) → Finset ℕ := fun τ => (Finset.range E.w646443).filter (fun j =>
    ∀ v ∈ s τ, v < Real.log (a₀ / (E.w368455 j * Real.exp E.w348346)) ∨ Real.log (a₀ / E.w368455 j) < v) with w926297
  set R : (L ≃ₐ[ℚ] L) → ℝ → ℝ := fun τ μ =>
    (n : ℝ) * ((Set.Ioc E.g.β (E.w368455 E.w646443)).indicator (1 : ℝ → ℝ) μ * 1 / μ) -
      ∑ j ∈ good τ, (n : ℝ) * ((Set.Ioc (E.w368455 j) (E.w368455 j * Real.exp E.w348346)).indicator
        (1 : ℝ → ℝ) μ * 1 / μ) with hR
  have w384496 : ∀ τ, IntegrableOn (R τ) (Set.Ioi 0) := fun τ =>
    ((w393675 hβ).const_mul _).sub
      (integrable_finset_sum _ fun j _ => (w393675 (hpos j)).const_mul _)
  have w167635 : ∀ τ, ∀ μ ∈ Set.Ioi (0 : ℝ), ∑ k, ∑ d ∈ Finset.range m,
      ((w741107 a₀ (S k τ) d μ : ℝ) - E.v500975 (w375367 E a₀ (S k)) τ d μ) ^ 2 / μ ≤ R τ μ := by
    intro τ μ hμ
    have hμ0 : (0 : ℝ) < μ := hμ
    have key : ∑ k, ∑ d ∈ Finset.range m,
        ((w741107 a₀ (S k τ) d μ : ℝ) - E.v500975 (w375367 E a₀ (S k)) τ d μ) ^ 2 ≤
        (n : ℝ) * (Set.Ioc E.g.β (E.w368455 E.w646443)).indicator (1 : ℝ → ℝ) μ -
          ∑ j ∈ good τ, (n : ℝ) * (Set.Ioc (E.w368455 j) (E.w368455 j * Real.exp E.w348346)).indicator
            (1 : ℝ → ℝ) μ := by
      by_cases hg : ∃ j₀ ∈ good τ, μ ∈ E.w317654 j₀
      · obtain ⟨j₀, w095346, w257032⟩ := hg
        have w918329 : j₀ < E.w646443 := Finset.mem_range.1 (Finset.mem_filter.1 w095346).1
        have w573381 := (Finset.mem_filter.1 w095346).2
        have w579418 : ∀ k d, ((w741107 a₀ (S k τ) d μ : ℝ) - E.v500975 (w375367 E a₀ (S k)) τ d μ) = 0 := by
          intro k d
          rw [w648685 hμ0, w716291.w584247 E _ τ d w918329 w257032]
          have hc := w914451 (a₀ := a₀) (w083233 k) w257032 (w716291.w355212 E ha (w718680 τ k) w573381 w257032)
          rw [← hc]
          by_cases hd : d < w375367 E a₀ (S k) τ j₀ <;> simp [hd]
        have hL : ∑ k, ∑ d ∈ Finset.range m,
            ((w741107 a₀ (S k τ) d μ : ℝ) - E.v500975 (w375367 E a₀ (S k)) τ d μ) ^ 2 = 0 :=
          Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun d _ => by rw [w579418 k d]; norm_num
        have hmem : μ ∈ Set.Ioc E.g.β (E.w368455 E.w646443) := w716291.w242014 E w918329 w257032
        have hsum : ∑ j ∈ good τ, (n : ℝ) * (Set.Ioc (E.w368455 j) (E.w368455 j * Real.exp E.w348346)).indicator
            (1 : ℝ → ℝ) μ = n := by
          rw [Finset.sum_eq_single j₀]
          · rw [← w716291.w845413 E, Set.indicator_of_mem w257032, Pi.one_apply, mul_one]
          · intro j _ w713276
            rw [← w716291.w845413 E, Set.indicator_apply,
              if_neg (fun h' => w713276 (w716291.w152019 E h' w257032)), mul_zero]
          · intro h'
            exact absurd w095346 h'
        rw [hL, hsum, Set.indicator_of_mem hmem, Pi.one_apply, mul_one, sub_self]
      · push_neg at hg
        have hsum : ∑ j ∈ good τ, (n : ℝ) * (Set.Ioc (E.w368455 j) (E.w368455 j * Real.exp E.w348346)).indicator
            (1 : ℝ → ℝ) μ = 0 :=
          Finset.sum_eq_zero fun j hj => by
            rw [← w716291.w845413 E, Set.indicator_apply, if_neg (hg j hj), mul_zero]
        rw [hsum, sub_zero]
        by_cases hmem : μ ∈ Set.Ioc E.g.β (E.w368455 E.w646443)
        · rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
          have hle : ∀ k d, ((w741107 a₀ (S k τ) d μ : ℝ) - E.v500975 (w375367 E a₀ (S k)) τ d μ) ^ 2 ≤
              (w741107 a₀ (S k τ) d μ : ℝ) := by
            intro k d
            have hBA : (E.v500975 (w375367 E a₀ (S k)) τ d μ : ℝ) ≤ w741107 a₀ (S k τ) d μ := by
              by_cases hp : ∃ j < E.w646443, μ ∈ E.w317654 j
              · obtain ⟨j, hj, w257032⟩ := hp
                rw [w716291.w584247 E _ τ d hj w257032, w648685 hμ0]
                have hf := w914912 (a₀ := a₀) (hnn k) τ w257032
                by_cases hd : d < w375367 E a₀ (S k) τ j
                · have hd' : (d : ℝ) < S k τ (Real.log (a₀ / μ)) :=
                    lt_of_lt_of_le ((Nat.cast_lt (α := ℝ)).2 hd) hf
                  rw [if_pos hd, if_pos hd']
                · rw [if_neg hd]
                  split_ifs <;> norm_num
              · push_neg at hp
                rw [w716291.w157849 E _ τ d hp]
                exact (w940575 k τ d μ).1
            have hA := w940575 k τ d μ
            have hB := w871779 k τ d μ
            set A := (w741107 a₀ (S k τ) d μ : ℝ)
            set B := (E.v500975 (w375367 E a₀ (S k)) τ d μ : ℝ)
            nlinarith [mul_nonneg (sub_nonneg.2 hBA) (show (0 : ℝ) ≤ 1 - (A - B) by linarith [hA.2, hB.1])]
          calc ∑ k, ∑ d ∈ Finset.range m,
                ((w741107 a₀ (S k τ) d μ : ℝ) - E.v500975 (w375367 E a₀ (S k)) τ d μ) ^ 2
              ≤ ∑ k, ∑ d ∈ Finset.range m, (w741107 a₀ (S k τ) d μ : ℝ) :=
                Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun d _ => hle k d
            _ ≤ ∑ k, S k τ (Real.log (a₀ / μ)) := Finset.sum_le_sum fun k _ => by
                obtain ⟨M, hM⟩ := w083233 k τ (Real.log (a₀ / μ))
                simp only [w648685 hμ0, hM]
                exact w016050 m M
            _ ≤ n := w325597 τ _
        · rw [Set.indicator_apply, if_neg hmem, mul_zero]
          refine le_of_eq (Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun d _ => ?_)
          have w671926 : (w741107 a₀ (S k τ) d μ : ℝ) = 0 := by
            by_contra w713276
            exact hmem (hAs k τ d μ w713276)
          have hB0 : (E.v500975 (w375367 E a₀ (S k)) τ d μ : ℝ) = 0 := by
            by_contra w713276
            exact hmem (hBs k τ d μ w713276)
          rw [w671926, hB0]
          norm_num
    calc ∑ k, ∑ d ∈ Finset.range m,
          ((w741107 a₀ (S k τ) d μ : ℝ) - E.v500975 (w375367 E a₀ (S k)) τ d μ) ^ 2 / μ
        = (∑ k, ∑ d ∈ Finset.range m,
            ((w741107 a₀ (S k τ) d μ : ℝ) - E.v500975 (w375367 E a₀ (S k)) τ d μ) ^ 2) * μ⁻¹ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun d _ => div_eq_mul_inv _ _
      _ ≤ ((n : ℝ) * (Set.Ioc E.g.β (E.w368455 E.w646443)).indicator (1 : ℝ → ℝ) μ -
          ∑ j ∈ good τ, (n : ℝ) * (Set.Ioc (E.w368455 j) (E.w368455 j * Real.exp E.w348346)).indicator
            (1 : ℝ → ℝ) μ) * μ⁻¹ := mul_le_mul_of_nonneg_right key (inv_nonneg.2 hμ0.le)
      _ = R τ μ := by
          simp only [hR]
          rw [sub_mul, Finset.sum_mul]
          congr 1
          · ring
          · exact Finset.sum_congr rfl fun j _ => by ring
  have w560720 : E.g.β ≤ E.w368455 E.w646443 :=
    le_mul_of_one_le_right hβ.le (Real.one_le_exp (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Nat.cast_nonneg _)) hη.le))
  have hI1 : ∫ μ in Set.Ioi 0, (Set.Ioc E.g.β (E.w368455 E.w646443)).indicator (1 : ℝ → ℝ) μ * 1 / μ =
      E.w646443 * E.N₁ * E.g.η := by
    rw [w598924 hβ w560720]
    simp only [w368455]
    rw [mul_div_cancel_left₀ _ hβ.ne', Real.log_exp]
  have hI2 : ∀ j, ∫ μ in Set.Ioi 0, (Set.Ioc (E.w368455 j) (E.w368455 j * Real.exp E.w348346)).indicator
      (1 : ℝ → ℝ) μ * 1 / μ = E.w348346 := by
    intro j
    rw [w598924 (hpos j) (le_mul_of_one_le_right (hpos j).le (Real.one_le_exp w000845)),
      mul_div_cancel_left₀ _ (hpos j).ne', Real.log_exp]
  have hint : ∀ τ, ∫ μ in Set.Ioi 0, R τ μ = n * (E.w646443 * E.N₁ * E.g.η) - (good τ).card * (n * E.w348346) := by
    intro τ
    simp only [hR]
    rw [integral_sub ((w393675 hβ).const_mul _)
      (integrable_finset_sum _ fun j _ => (w393675 (hpos j)).const_mul _),
      integral_finset_sum _ fun j _ => (w393675 (hpos j)).const_mul _]
    simp only [integral_const_mul, hI1, hI2, Finset.sum_const, nsmul_eq_mul]
  have hcard : ∀ τ, (E.w646443 : ℝ) ≤ (good τ).card + J := by
    intro τ
    set w757149 := (Finset.range E.w646443).filter (fun j => ¬ ∀ v ∈ s τ,
      v < Real.log (a₀ / (E.w368455 j * Real.exp E.w348346)) ∨ Real.log (a₀ / E.w368455 j) < v) with w373821
    have hsub : Finset.range E.w646443 ⊆ good τ ∪ w757149 := by
      intro j hj
      by_cases hP : ∀ v ∈ s τ, v < Real.log (a₀ / (E.w368455 j * Real.exp E.w348346)) ∨
          Real.log (a₀ / E.w368455 j) < v
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hj, hP⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hj, hP⟩)
    have w926708 : w757149.card ≤ J := by
      refine le_trans ?_ (hs τ)
      have hex : ∀ j ∈ w757149, ∃ v ∈ s τ, Real.log (a₀ / (E.w368455 j * Real.exp E.w348346)) ≤ v ∧
          v ≤ Real.log (a₀ / E.w368455 j) := by
        intro j hj
        have hj' := (Finset.mem_filter.1 hj).2
        push_neg at hj'
        exact hj'
      refine Finset.card_le_card_of_injOn (fun j => if hj : ∃ v ∈ s τ,
          Real.log (a₀ / (E.w368455 j * Real.exp E.w348346)) ≤ v ∧ v ≤ Real.log (a₀ / E.w368455 j)
        then hj.choose else 0) ?_ ?_
      · intro j hj
        have he := hex j (Finset.mem_coe.1 hj)
        simp only [dif_pos he]
        exact Finset.mem_coe.2 he.choose_spec.1
      · intro j hj j' hj' heq
        have he := hex j (Finset.mem_coe.1 hj)
        have w681963 := hex j' (Finset.mem_coe.1 hj')
        simp only [dif_pos he, dif_pos w681963] at heq
        have c1 := he.choose_spec.2
        have c2 := w681963.choose_spec.2
        rw [← heq] at c2
        exact w716291.w518565 E ha c1.1 c1.2 c2.1 c2.2
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_range] at h1
    have h2 : ((E.w646443 : ℕ) : ℝ) ≤ ((good τ).card + w757149.card : ℕ) := by exact_mod_cast h1
    have h3 : (w757149.card : ℝ) ≤ J := by exact_mod_cast w926708
    push_cast at h2
    linarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc ∑ k, w060503 m (fun τ => w741107 a₀ (S k τ)) (E.v500975 (w375367 E a₀ (S k)))
      = ∑ k, ∑ τ, ∑ d ∈ Finset.range m, ∫ μ in Set.Ioi 0,
          ((w741107 a₀ (S k τ) d μ : ℝ) - E.v500975 (w375367 E a₀ (S k)) τ d μ) ^ 2 / μ :=
        Finset.sum_congr rfl fun k _ => w597677 m _ _ (w824370 k) (w917417 k) (hab k)
    _ = ∑ τ, ∫ μ in Set.Ioi 0, ∑ k, ∑ d ∈ Finset.range m,
          ((w741107 a₀ (S k τ) d μ : ℝ) - E.v500975 (w375367 E a₀ (S k)) τ d μ) ^ 2 / μ := by
        refine Finset.sum_comm.trans (Finset.sum_congr rfl fun τ _ => ?_)
        symm
        rw [integral_finset_sum]
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [integral_finset_sum]
          exact fun d _ => w223204 k τ d
        · exact fun k _ => integrable_finset_sum _ fun d _ => w223204 k τ d
    _ ≤ ∑ τ : L ≃ₐ[ℚ] L, ∫ μ in Set.Ioi 0, R τ μ := Finset.sum_le_sum fun τ _ =>
        setIntegral_mono_on (integrable_finset_sum _ fun k _ => integrable_finset_sum _ fun d _ => w223204 k τ d)
          (w384496 τ) measurableSet_Ioi (w167635 τ)
    _ ≤ ∑ w354584 : L ≃ₐ[ℚ] L, (n : ℝ) * (E.w646443 * E.g.η + J * (E.w348346 + 2 * E.g.η)) := by
        refine Finset.sum_le_sum fun τ _ => ?_
        rw [hint τ]
        have hL : E.w348346 = ((E.N₁ : ℝ) - 1) * E.g.η := rfl
        have hc := hcard τ
        have h1 : ((E.w646443 : ℝ) - (good τ).card) * E.w348346 ≤ J * E.w348346 :=
          mul_le_mul_of_nonneg_right (by linarith) w000845
        have h3 : (n : ℝ) * (E.w646443 * E.N₁ * E.g.η) - (good τ).card * (n * E.w348346) =
            n * (E.w646443 * E.g.η) + n * (((E.w646443 : ℝ) - (good τ).card) * E.w348346) := by
          rw [hL]; ring
        nlinarith [mul_le_mul_of_nonneg_left h1 hn, mul_nonneg (mul_nonneg hn (Nat.cast_nonneg J)) hη.le]
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end w920300.w716291
