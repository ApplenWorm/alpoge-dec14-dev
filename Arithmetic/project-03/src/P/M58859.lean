module
public import P.M46938
public import P.M96991
public import P.M63642
public import P.M07443

@[expose] public section

noncomputable section
namespace w387988.w898504
open Finset Real
open scoped Classical

private theorem w692606 (p κ S : ℝ) (hpk : p ≤ κ) (hκ : 0 < κ) (w120857 : κ ≤ 1 / 4)
    (hS : 0 ≤ S) :
    (1 - p) * -Real.log (1 - κ) + p * (Real.log 2 - Real.log κ) + Real.sqrt p * (S / 2) ≤
      κ * (1 - Real.log κ) + κ * Real.log 2 + Real.sqrt κ * S := by
  have w169478 : 0 < 1 - κ := by linarith
  have hd : Real.log κ ≤ Real.log (1 - κ) := Real.log_le_log hκ (by linarith)
  have w203211 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hb : 1 - (1 - κ)⁻¹ ≤ Real.log (1 - κ) := Real.one_sub_inv_le_log_of_pos w169478
  have he : (1 - κ) * (1 - (1 - κ)⁻¹) = -κ := by field_simp; ring
  have hb' : -κ ≤ (1 - κ) * Real.log (1 - κ) := he ▸ mul_le_mul_of_nonneg_left hb w169478.le
  have hsq : Real.sqrt p * (S / 2) ≤ Real.sqrt κ * S := by
    have := Real.sqrt_le_sqrt hpk
    nlinarith [Real.sqrt_nonneg p, Real.sqrt_nonneg κ]
  have h1 := mul_le_mul_of_nonneg_right hpk (sub_nonneg.mpr hd)
  have h2 := mul_le_mul_of_nonneg_right hpk w203211
  nlinarith

theorem w907906 : w387613 := by
  intro w947525 κ hκ w120857 Ω₁ Ω₂ G α β γ _ μ₁ μ₂ x al y be W h₁ h₂ hW w313408
  have hμ : (μ₁.v227210 μ₂).w249543 := w696229.w611844 h₁ h₂
  have hw₁ := h₁.1
  have hw₂ := h₂.1
  have hp₁ : ∀ E, 0 ≤ μ₁.w987722 E := fun E => Finset.sum_nonneg fun ω _ => hw₁ ω
  have hp₂ : ∀ E, 0 ≤ μ₂.w987722 E := fun E => Finset.sum_nonneg fun ω _ => hw₂ ω
  obtain ⟨m, hm⟩ := w141080.w905991 (μ₁.v227210 μ₂) hμ (fun ω => x ω.1) W
  obtain ⟨R₁, hR₁⟩ : ∃ R₁ : G → Ω₁ → ℝ, ∀ a ω, R₁ a ω =
      μ₁.w987722 (fun ω' => x ω' = a ∧ al ω' = al ω) / μ₁.w987722 (fun ω' => al ω' = al ω) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨R₂, hR₂⟩ : ∃ R₂ : G → Ω₂ → ℝ, ∀ v ω, R₂ v ω =
      μ₂.w987722 (fun ω' => y ω' = v ∧ be ω' = be ω) / μ₂.w987722 (fun ω' => be ω' = be ω) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : G → Ω₁ × Ω₂ → ℝ, ∀ a ω, Q a ω =
      if a = m (W ω) then 1 - κ else κ * ((R₁ a ω.1 + R₂ (x ω.1 + y ω.2 - a) ω.2) / 2) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨i, hi⟩ : ∃ i : Ω₁ → ℝ, ∀ ω, i ω = Real.log (μ₁.w987722 fun ω' => al ω' = al ω) -
      Real.log (μ₁.w987722 fun ω' => x ω' = x ω ∧ al ω' = al ω) := ⟨_, fun _ => rfl⟩
  obtain ⟨j, hj⟩ : ∃ j : Ω₂ → ℝ, ∀ ω, j ω = Real.log (μ₂.w987722 fun ω' => be ω' = be ω) -
      Real.log (μ₂.w987722 fun ω' => y ω' = y ω ∧ be ω' = be ω) := ⟨_, fun _ => rfl⟩
  have w754981 : ∀ a ω, 0 ≤ R₁ a ω := fun a ω => by rw [hR₁]; exact div_nonneg (hp₁ _) (hp₁ _)
  have w681423 : ∀ v ω, 0 ≤ R₂ v ω := fun v ω => by rw [hR₂]; exact div_nonneg (hp₂ _) (hp₂ _)
  have hpos₁ : ∀ ω ∈ μ₁.supp, 0 < μ₁.w ω → 0 < μ₁.w987722 (fun ω' => x ω' = x ω ∧ al ω' = al ω) ∧
      μ₁.w987722 (fun ω' => x ω' = x ω ∧ al ω' = al ω) ≤ μ₁.w987722 (fun ω' => al ω' = al ω) := fun ω hω hw =>
    ⟨w696229.w339881 μ₁ hw₁ hω hw ⟨rfl, rfl⟩, w696229.w749940 μ₁ hw₁ fun _ h => h.2⟩
  have hpos₂ : ∀ ω ∈ μ₂.supp, 0 < μ₂.w ω → 0 < μ₂.w987722 (fun ω' => y ω' = y ω ∧ be ω' = be ω) ∧
      μ₂.w987722 (fun ω' => y ω' = y ω ∧ be ω' = be ω) ≤ μ₂.w987722 (fun ω' => be ω' = be ω) := fun ω hω hw =>
    ⟨w696229.w339881 μ₂ hw₂ hω hw ⟨rfl, rfl⟩, w696229.w749940 μ₂ hw₂ fun _ h => h.2⟩
  have w842391 : ∀ ω ∈ (μ₁.v227210 μ₂).supp, 0 < (μ₁.v227210 μ₂).w ω →
      ω.1 ∈ μ₁.supp ∧ ω.2 ∈ μ₂.supp ∧ 0 < μ₁.w ω.1 ∧ 0 < μ₂.w ω.2 := by
    intro ω hω hw
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hω
    have hw' : 0 < μ₁.w ω.1 * μ₂.w ω.2 := hw
    refine ⟨h1, h2, lt_of_le_of_ne (hw₁ _) fun h => ?_, lt_of_le_of_ne (hw₂ _) fun h => ?_⟩
    · rw [← h, zero_mul] at hw'; exact lt_irrefl _ hw'
    · rw [← h, mul_zero] at hw'; exact lt_irrefl _ hw'
  have w802658 : ∀ ω ∈ μ₁.supp, 0 < μ₁.w ω → 0 ≤ i ω := fun ω hω hw => by
    obtain ⟨h1, h2⟩ := hpos₁ ω hω hw
    rw [hi]; exact sub_nonneg.mpr (Real.log_le_log h1 h2)
  have hj0 : ∀ ω ∈ μ₂.supp, 0 < μ₂.w ω → 0 ≤ j ω := fun ω hω hw => by
    obtain ⟨h1, h2⟩ := hpos₂ ω hω hw
    rw [hj]; exact sub_nonneg.mpr (Real.log_le_log h1 h2)
  have hG := w696229.w980674 (μ₁.v227210 μ₂) (fun ω => x ω.1) W Q hμ ?hQ ?hnn ?hsum ?hpos
  case hQ =>
    intro ω hω ω' w399353 w179694 a
    have e := hW ω hω ω' w399353 w179694
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1, e2, w694113⟩ := e
    rw [hQ, hQ, hR₁, hR₁, hR₂, hR₂, w179694, e1, e2, w694113]
  case hnn =>
    intro ω _ a
    rw [hQ]
    split_ifs
    · linarith
    · exact mul_nonneg hκ.le (div_nonneg (add_nonneg (w754981 _ _) (w681423 _ _)) two_pos.le)
  case hsum =>
    intro ω _
    set T := ((μ₁.v227210 μ₂).supp.filter fun ω' => W ω' = W ω).image fun ω => x ω.1
    have hS₁ : ∑ a ∈ T, R₁ a ω.1 ≤ 1 := by
      simp only [hR₁, ← Finset.sum_div]
      exact div_le_one_of_le₀ (w696229.w149257 μ₁ hw₁ x T _) (hp₁ _)
    have hS₂ : ∑ a ∈ T, R₂ (x ω.1 + y ω.2 - a) ω.2 ≤ 1 := by
      simp only [hR₂, ← Finset.sum_div]
      refine div_le_one_of_le₀ (le_trans (le_of_eq ?_) (w696229.w149257 μ₂ hw₂
        (fun ω' => x ω.1 + y ω.2 - y ω') T (fun ω' => be ω' = be ω.2))) (hp₂ _)
      refine Finset.sum_congr rfl fun a _ => ?_
      unfold w403676.w987722
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext ω'
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h, h1, h2⟩; exact ⟨h, by rw [h1]; abel, h2⟩
      · rintro ⟨h, h1, h2⟩; exact ⟨h, by rw [← h1]; abel, h2⟩
    calc ∑ a ∈ T, Q a ω ≤ ∑ a ∈ T, ((if a = m (W ω) then 1 - κ else 0) +
          κ * ((R₁ a ω.1 + R₂ (x ω.1 + y ω.2 - a) ω.2) / 2)) := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [hQ]
          split_ifs
          · have := mul_nonneg hκ.le (div_nonneg (add_nonneg (w754981 a ω.1)
              (w681423 (x ω.1 + y ω.2 - a) ω.2)) two_pos.le)
            linarith
          · simp
      _ = (∑ a ∈ T, if a = m (W ω) then 1 - κ else 0) +
          κ * ((∑ a ∈ T, R₁ a ω.1 + ∑ a ∈ T, R₂ (x ω.1 + y ω.2 - a) ω.2) / 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib]
      _ ≤ (1 - κ) + κ * ((1 + 1) / 2) := by
          gcongr
          rw [Finset.sum_ite_eq']
          split_ifs
          · exact le_rfl
          · linarith
      _ = 1 := by ring
  case hpos =>
    intro ω hω hw
    obtain ⟨m1, w066881, w247127, w187560⟩ := w842391 ω hω hw
    rw [hQ]
    split_ifs
    · linarith
    · refine mul_pos hκ (div_pos (add_pos_of_pos_of_nonneg ?_ (w681423 _ _)) two_pos)
      obtain ⟨h1, h2⟩ := hpos₁ ω.1 m1 w247127
      rw [hR₁]; exact div_pos h1 (h1.trans_le h2)
  have w167635 : ∀ ω ∈ (μ₁.v227210 μ₂).supp, (μ₁.v227210 μ₂).w ω * -Real.log (Q (x ω.1) ω) ≤
      (μ₁.v227210 μ₂).w ω * (if x ω.1 ≠ m (W ω) then (Real.log 2 - Real.log κ) + min (i ω.1) (j ω.2)
        else -Real.log (1 - κ)) := by
    intro ω hω
    rcases (hμ.1 ω).eq_or_lt with h0 | hw
    · rw [← h0, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ hw.le
    obtain ⟨m1, w066881, w247127, w187560⟩ := w842391 ω hω hw
    rw [hQ]
    by_cases w939068 : x ω.1 = m (W ω)
    · simp only [w939068, ne_eq, not_true_eq_false, ↓reduceIte, le_refl]
    simp only [w939068, ne_eq, not_false_eq_true, ↓reduceIte, add_sub_cancel_left]
    obtain ⟨a1, a2⟩ := hpos₁ ω.1 m1 w247127
    obtain ⟨w747348, w583709⟩ := hpos₂ ω.2 w066881 w187560
    have hr1 : 0 < R₁ (x ω.1) ω.1 := by rw [hR₁]; exact div_pos a1 (a1.trans_le a2)
    have w367731 : 0 < R₂ (y ω.2) ω.2 := by rw [hR₂]; exact div_pos w747348 (w747348.trans_le w583709)
    have l1 : Real.log (R₁ (x ω.1) ω.1) = -i ω.1 := by
      rw [hR₁, Real.log_div a1.ne' (a1.trans_le a2).ne', hi]; ring
    have w079641 : Real.log (R₂ (y ω.2) ω.2) = -j ω.2 := by
      rw [hR₂, Real.log_div w747348.ne' (w747348.trans_le w583709).ne', hj]; ring
    have hsum := add_pos hr1 w367731
    have w463900 : Real.log (κ * ((R₁ (x ω.1) ω.1 + R₂ (y ω.2) ω.2) / 2)) =
        Real.log κ + Real.log (R₁ (x ω.1) ω.1 + R₂ (y ω.2) ω.2) - Real.log 2 := by
      rw [Real.log_mul hκ.ne' (div_pos hsum two_pos).ne', Real.log_div hsum.ne' two_ne_zero]; ring
    have w456038 := Real.log_le_log hr1 (le_add_of_nonneg_right w367731.le)
    have w475049 := Real.log_le_log w367731 (le_add_of_nonneg_left hr1.le)
    have : -Real.log (R₁ (x ω.1) ω.1 + R₂ (y ω.2) ω.2) ≤ min (i ω.1) (j ω.2) :=
      le_min (by linarith) (by linarith)
    rw [w463900]; linarith
  set p := (μ₁.v227210 μ₂).w987722 fun ω => x ω.1 ≠ m (W ω) with w218842
  have hsplit : ∑ ω ∈ (μ₁.v227210 μ₂).supp, (μ₁.v227210 μ₂).w ω *
      (if x ω.1 ≠ m (W ω) then (Real.log 2 - Real.log κ) + min (i ω.1) (j ω.2) else -Real.log (1 - κ)) =
      (1 - p) * -Real.log (1 - κ) + p * (Real.log 2 - Real.log κ) +
        ∑ ω ∈ (μ₁.v227210 μ₂).supp, (μ₁.v227210 μ₂).w ω * (if x ω.1 ≠ m (W ω) then min (i ω.1) (j ω.2) else 0) := by
    have hp : p = ∑ ω ∈ (μ₁.v227210 μ₂).supp, if x ω.1 ≠ m (W ω) then (μ₁.v227210 μ₂).w ω else 0 := by
      simp only [w218842, w403676.w987722, Finset.sum_filter]
    have e : ∀ ω, (μ₁.v227210 μ₂).w ω * (if x ω.1 ≠ m (W ω) then (Real.log 2 - Real.log κ) + min (i ω.1) (j ω.2)
        else -Real.log (1 - κ)) = -Real.log (1 - κ) * (μ₁.v227210 μ₂).w ω -
          -Real.log (1 - κ) * (if x ω.1 ≠ m (W ω) then (μ₁.v227210 μ₂).w ω else 0) +
        (Real.log 2 - Real.log κ) * (if x ω.1 ≠ m (W ω) then (μ₁.v227210 μ₂).w ω else 0) +
        (μ₁.v227210 μ₂).w ω * (if x ω.1 ≠ m (W ω) then min (i ω.1) (j ω.2) else 0) := by
      intro ω; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun ω _ => e ω, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hμ.2, ← hp]
    ring
  have hCS := w487144.w307315 μ₁ μ₂ h₁ h₂ i j w802658 hj0 fun ω => x ω.1 ≠ m (W ω)
  have w429416 : μ₁.v359787 i = μ₁.w974530 x al := by
    rw [w696229.w037818, w403676.v359787]; exact Finset.sum_congr rfl fun ω _ => by rw [hi]
  have w977828 : μ₂.v359787 j = μ₂.w974530 y be := by
    rw [w696229.w037818, w403676.v359787]; exact Finset.sum_congr rfl fun ω _ => by rw [hj]
  rw [w429416, w977828, ← w218842] at hCS
  have hS : 0 ≤ μ₁.w974530 x al + μ₂.w974530 y be :=
    add_nonneg (w947525 μ₁ x al al h₁).1 (w947525 μ₂ y be be h₂).1
  calc (μ₁.v227210 μ₂).w974530 (fun ω => x ω.1) W
      ≤ ∑ ω ∈ (μ₁.v227210 μ₂).supp, (μ₁.v227210 μ₂).w ω * -Real.log (Q (x ω.1) ω) := hG
    _ ≤ _ := Finset.sum_le_sum w167635
    _ = _ := hsplit
    _ ≤ (1 - p) * -Real.log (1 - κ) + p * (Real.log 2 - Real.log κ) +
        Real.sqrt p * ((μ₁.w974530 x al + μ₂.w974530 y be) / 2) := by
        gcongr
        convert hCS using 4
    _ ≤ _ := w692606 p κ _ (hm.trans w313408) hκ w120857 hS

end w387988.w898504
