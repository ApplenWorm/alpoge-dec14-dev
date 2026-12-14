module
public import P.M53808

@[expose] public section

noncomputable section

namespace w439130.w165611

open NumberField Height Real Module

namespace w099134

theorem w556068 (F : Type) [Field F] [NumberField F] (m : ℕ) :
    logHeight₁ (m : F) ≤ finrank ℚ F * log m := by
  have h := logHeight₁_sum_le (K := F) (Finset.range m) (fun _ => (1 : F))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, logHeight₁_one,
    smul_zero, add_zero, totalWeight_eq_finrank] at h
  exact h

theorem w672007 (F : Type) [Field F] [NumberField F] (T : Finset F) (c : F → ℕ)
    (J : ℝ) (w513829 : 1 ≤ J) (hT : ∀ t ∈ T, logHeight₁ t ≤ J) (hc : ∀ t, c t ≤ finrank ℚ F ^ 2)
    (hcard : T.card ≤ finrank ℚ F) :
    logHeight₁ (∑ t ∈ T, (c t : F) * t) ≤
      ((finrank ℚ F : ℝ) ^ 2 + (finrank ℚ F : ℝ) ^ 4 + finrank ℚ F) * J := by
  have w579870 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have w632629 : (0 : ℝ) ≤ J := zero_le_one.trans w513829
  have w559366 : (T.card : ℝ) ≤ finrank ℚ F := by exact_mod_cast hcard
  have w220495 : ∀ t ∈ T, logHeight₁ ((c t : F) * t) ≤ (finrank ℚ F : ℝ) * (finrank ℚ F : ℝ) ^ 2 + J := by
    intro t ht
    have hct : (c t : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := by exact_mod_cast hc t
    calc logHeight₁ ((c t : F) * t) ≤ logHeight₁ (c t : F) + logHeight₁ t := logHeight₁_mul_le _ _
      _ ≤ finrank ℚ F * log (c t) + J := add_le_add (w556068 F _) (hT t ht)
      _ ≤ finrank ℚ F * (c t : ℝ) + J := by
        gcongr
        exact log_le_self (Nat.cast_nonneg _)
      _ ≤ (finrank ℚ F : ℝ) * (finrank ℚ F : ℝ) ^ 2 + J := by gcongr
  have hsum := logHeight₁_sum_le (K := F) T (fun t => (c t : F) * t)
  rw [totalWeight_eq_finrank] at hsum
  have w463900 : log (T.card : ℝ) ≤ finrank ℚ F := (log_le_self (Nat.cast_nonneg _)).trans w559366
  have w182475 : ∑ t ∈ T, logHeight₁ ((c t : F) * t) ≤
      (finrank ℚ F : ℝ) * ((finrank ℚ F : ℝ) * (finrank ℚ F : ℝ) ^ 2 + J) := by
    calc ∑ t ∈ T, logHeight₁ ((c t : F) * t)
        ≤ ∑ t ∈ T, ((finrank ℚ F : ℝ) * (finrank ℚ F : ℝ) ^ 2 + J) := Finset.sum_le_sum w220495
      _ = T.card * ((finrank ℚ F : ℝ) * (finrank ℚ F : ℝ) ^ 2 + J) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by gcongr
  have hmul : (finrank ℚ F : ℝ) * log (T.card : ℝ) ≤ (finrank ℚ F : ℝ) * finrank ℚ F :=
    mul_le_mul_of_nonneg_left w463900 w579870
  have w036682 : 0 ≤ ((finrank ℚ F : ℝ) ^ 2 + (finrank ℚ F : ℝ) ^ 4) * (J - 1) :=
    mul_nonneg (by positivity) (sub_nonneg.2 w513829)
  nlinarith

theorem w613633 (F : Type) [Field F] [NumberField F] (θ : F) (n : ℕ) (hn : n ≠ 0)
    (hle : (n : ℝ) ≤ mulHeight₁ θ) :
    logHeight₁ ((n : F) * θ) ≤ ((finrank ℚ F : ℝ) + 1) * logHeight₁ θ := by
  have w463900 : log (n : ℝ) ≤ logHeight₁ θ :=
    log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn) hle
  calc logHeight₁ ((n : F) * θ) ≤ logHeight₁ (n : F) + logHeight₁ θ := logHeight₁_mul_le _ _
    _ ≤ finrank ℚ F * log n + logHeight₁ θ := by gcongr; exact w556068 F n
    _ ≤ finrank ℚ F * logHeight₁ θ + logHeight₁ θ := by gcongr
    _ = ((finrank ℚ F : ℝ) + 1) * logHeight₁ θ := by ring

theorem w598696 (F : Type) [Field F] [NumberField F] (θ : F) (n : ℕ) (hn : n ≠ 0)
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) : IntermediateField.adjoin ℚ {(n : F) * θ} = ⊤ := by
  rw [eq_top_iff, ← hθ, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
  have hn' : (n : F) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hmem := IntermediateField.mem_adjoin_simple_self ℚ ((n : F) * θ)
  have hinv : ((n : F))⁻¹ ∈ IntermediateField.adjoin ℚ {(n : F) * θ} :=
    inv_mem (natCast_mem _ n)
  simpa [hn'] using mul_mem hinv hmem

end w099134

open w099134 in
theorem w742074 : w099134 := by
  intro hFG w528673 hDL w758293 d
  refine ⟨2 * ((d : ℝ) - 1) * ((d : ℝ) + 1) * ((d : ℝ) ^ 2 + (d : ℝ) ^ 4 + d) + (d : ℝ) ^ 2 * log 2, ?_⟩
  intro F _ _ hd S J w513829 hS hgen
  obtain ⟨T, hTS, hTcard, w614408⟩ := hFG F S hgen
  obtain ⟨c, hc, w411643⟩ := w528673 F T w614408
  obtain ⟨n, hn, hnle, w603886⟩ := exists_nat_le_mulHeight₁ (∑ t ∈ T, (c t : F) * t)
  have hθ := w672007 F T c J w513829 (fun t ht => hS t (hTS ht)) hc hTcard
  have hα := w613633 F _ n hn hnle
  have h1 := hDL F _ w603886 (w598696 F _ n hn w411643)
  have h2 := w758293 F ((n : F) * ∑ t ∈ T, (c t : F) * t)
  have hdisc : 0 < |(discr F : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero F))
  have w463900 := (log_le_log hdisc h1).trans h2
  subst hd
  have w110546 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have w632629 : (0 : ℝ) ≤ J := zero_le_one.trans w513829
  have hpos := zero_le_logHeight₁ (∑ t ∈ T, (c t : F) * t)
  have hA : 2 * ((finrank ℚ F : ℝ) - 1) * logHeight₁ ((n : F) * ∑ t ∈ T, (c t : F) * t) ≤
      2 * ((finrank ℚ F : ℝ) - 1) * ((finrank ℚ F : ℝ) + 1) *
        ((finrank ℚ F : ℝ) ^ 2 + (finrank ℚ F : ℝ) ^ 4 + finrank ℚ F) * J := by
    have h3 : 0 ≤ 2 * ((finrank ℚ F : ℝ) - 1) := by linarith
    calc _ ≤ 2 * ((finrank ℚ F : ℝ) - 1) * (((finrank ℚ F : ℝ) + 1) *
          logHeight₁ (∑ t ∈ T, (c t : F) * t)) := mul_le_mul_of_nonneg_left hα h3
      _ ≤ 2 * ((finrank ℚ F : ℝ) - 1) * (((finrank ℚ F : ℝ) + 1) *
          (((finrank ℚ F : ℝ) ^ 2 + (finrank ℚ F : ℝ) ^ 4 + finrank ℚ F) * J)) := by gcongr
      _ = _ := by ring
  have hB : (finrank ℚ F : ℝ) ^ 2 * log 2 ≤ (finrank ℚ F : ℝ) ^ 2 * log 2 * J :=
    le_mul_of_one_le_right (by positivity) w513829
  nlinarith

end w439130.w165611
