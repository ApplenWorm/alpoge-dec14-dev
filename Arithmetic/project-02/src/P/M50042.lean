import P.M11548
import P.M51342

noncomputable section

namespace w439130.w893729.v024315

open Module w902588 IntermediateField v084879
open scoped NNReal Classical Matrix

namespace w270327

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [w030724 Ω F] {t : Ω}

theorem w172559 (k : w032377) (hB : v696127 L t) (X : Frame Ω F) (b : w267866 L t) {S : w753444 L} {M : w289150 Ω F S}
    (hM : w690427 b.1 M) {n : ℤ} (hn : 0 ≤ n) {q : F} (hq : q ∈ X.R n 0) (c : Ω) :
    w460837 X n b.1 (c • q) = b.1 c * w460837 X n b.1 q := by
  have h := k.form.w460837 L Ω F t hB X b S M hM n hn
  rw [(h q hq).2, (h (c • q) (Submodule.smul_mem _ c hq)).2, NNReal.mul_finset_sup]
  refine Finset.sup_congr rfl fun i _ => ?_
  simp only [w289150.w393737]
  rw [smul_div_assoc, Algebra.smul_def, map_mul, hM.ext]

theorem w228450 (k : w032377) (hB : v696127 L t) (X : Frame Ω F) (b : w267866 L t) {S : w753444 L} {M : w289150 Ω F S}
    (hM : w690427 b.1 M) (β : S.w931005) {q : F} (hq : q ∈ X.R 3 0) {c : Ω} (hc : c ≠ 0)
    (hqc : w460837 X 3 b.1 q ≤ b.1 c) : q * M.gen X β ^ 3 / algebraMap Ω F c ∈ M.v129527 β := by
  have hq' : c⁻¹ • q ∈ X.R 3 0 := Submodule.smul_mem _ _ hq
  have hn : w460837 X 3 b.1 (c⁻¹ • q) ≤ 1 := by
    rw [w172559 k hB X b hM (by norm_num) hq, map_inv₀,
      inv_mul_le_iff₀ (pos_iff_ne_zero.2 ((map_ne_zero _).2 hc)), mul_one]
    exact hqc
  have heq : q * M.gen X β ^ 3 / algebraMap Ω F c = c⁻¹ • q * M.gen X β ^ (3 : ℤ) := by
    rw [zpow_ofNat, Algebra.smul_def, map_inv₀, div_eq_inv_mul]
    ring
  rw [heq]
  obtain ⟨h1, h2, h3, -⟩ := k.form.w702814 L Ω F t hB X b S M hM β 3 (c⁻¹ • q)
  have w621878 : (Finset.univ.sup fun i => M.w393737 X 3 i (c⁻¹ • q)) ≤ 1 := by
    rw [← (k.form.w460837 L Ω F t hB X b S M hM 3 (by norm_num) _ hq').2]
    exact hn
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · by_cases h0 : c⁻¹ • q = 0
    · exact Or.inl (by rw [h0, zero_mul])
    · rcases (k.w482450.w335429 Ω F (3 • X.K + 0) (c⁻¹ • q)).1 hq' x with h | h
      · exact absurd h h0
      · refine Or.inr ?_
        rw [h3 h0 x hx]
        simp only [Finsupp.smul_apply, smul_eq_mul, add_zero] at h
        omega
  · rw [h1]
    exact (Finset.le_sup (f := fun i => M.w393737 X 3 i (c⁻¹ • q)) (Finset.mem_univ β.1)).trans w621878
  · rw [h2]
    exact (Finset.le_sup (f := fun i => M.w393737 X 3 i (c⁻¹ • q)) (Finset.mem_univ (S.w224517 β).1)).trans w621878

end w270327

theorem w853310 : w470850 := by
  intro k w265582 L Ω F _ _ _ _ _ _ t hB _ X l n hcan b S M P hP β V hV
  have hM : w690427 b.1 M := hP.model.pre
  obtain ⟨s, w048101, hsn, w401429⟩ := hP.gen β
  have hs1 : s * M.gen X β ^ 3 ∈ M.v129527 β := by
    simpa using w270327.w228450 k hB X b hM β w048101 one_ne_zero (by simpa using hsn)
  obtain ⟨hs0, w585401⟩ := (((w265582.rings L Ω F t hB X b S M hM).2 β).2.2.2 _ hs1).2.2.2.1 w401429
  have hvs : V.valuation (s * M.gen X β ^ 3) = 1 := by
    refine le_antisymm ((V.valuation_le_one_iff _).2 (hV _ hs1)) ?_
    rw [← map_one V.valuation]
    exact (v759039 V hs0).2 (by simpa using hV _ w585401)
  obtain ⟨c, hc0, hbc, hvc⟩ : ∃ c : Ω, c ≠ 0 ∧ b.1 c = max 1 (b.1 t) ^ n ∧
      V.valuation (algebraMap Ω F c) = max 1 (V.valuation (algebraMap Ω F t)) ^ n := by
    rcases le_or_gt (b.1 t) 1 with ht | ht
    · have hvt : V.valuation (algebraMap Ω F t) ≤ 1 :=
        (V.valuation_le_one_iff _).2 (hV _ (M.w766522 k.w482450 hM.tow398337 β ht))
      exact ⟨1, one_ne_zero, by simp [ht], by simp [hvt]⟩
    · have w846707 : t ≠ 0 := by
        rintro rfl
        simp at ht
      have hi : b.1 t⁻¹ ≤ 1 := by
        rw [map_inv₀]
        exact inv_le_one_of_one_le₀ ht.le
      have hvt : 1 ≤ V.valuation (algebraMap Ω F t) := by
        rw [← map_one V.valuation]
        exact (v759039 V (by simpa using w846707)).2 (by simpa using hV _ (M.w766522 k.w482450 hM.tow398337 β hi))
      exact ⟨t ^ n, pow_ne_zero _ w846707, by rw [max_eq_right ht.le, map_pow],
        by rw [max_eq_right hvt, map_pow, map_pow]⟩
  have hcs : w460837 X 3 b.1 (c • s) ≤ max 1 (b.1 t) ^ n := by
    rw [w270327.w172559 k hB X b hM (by norm_num) w048101, hbc]
    exact mul_le_of_le_one_right zero_le hsn
  obtain ⟨a, w350689, ha⟩ := (hcan b).2 (c • s) (Submodule.smul_mem _ c w048101) hcs
  have hl : l.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    rw [Finset.sum_empty, smul_eq_zero] at ha
    rcases ha with h | h
    · exact hc0 h
    · exact hs0 (by rw [h, zero_mul])
  obtain ⟨q0, w190203, hsup⟩ := Finset.exists_mem_eq_sup l hl V.valuation
  rw [hsup, ← hvc]
  refine le_antisymm ?_ ?_
  · obtain ⟨w741219, w397259⟩ := (hcan b).1 q0 w190203
    have hmem := hV _ (w270327.w228450 k hB X b hM β w741219 hc0 (by rw [hbc]; exact w397259))
    rw [← map_pow, ← map_mul]
    exact (v759039 V ((map_ne_zero _).2 hc0)).2 hmem
  · calc V.valuation (algebraMap Ω F c) = V.valuation (algebraMap Ω F c) * V.valuation (s * M.gen X β ^ 3) := by
          rw [hvs, mul_one]
      _ = V.valuation (∑ q ∈ l, a q • q * M.gen X β ^ 3) := by
          rw [← Finset.sum_mul, ← ha, ← map_mul, Algebra.smul_def, mul_assoc]
      _ ≤ V.valuation q0 * V.valuation (M.gen X β) ^ 3 := by
          refine Valuation.map_sum_le _ fun q hq => ?_
          have h1 : V.valuation (algebraMap Ω F (a q)) ≤ 1 :=
            (V.valuation_le_one_iff _).2 (hV _ (M.w766522 k.w482450 hM.tow398337 β (w350689 q)))
          have h2 : V.valuation q ≤ V.valuation q0 := hsup ▸ Finset.le_sup (f := V.valuation) hq
          rw [Algebra.smul_def, map_mul, map_mul, map_pow]
          calc V.valuation (algebraMap Ω F (a q)) * V.valuation q * V.valuation (M.gen X β) ^ 3
              ≤ 1 * V.valuation q0 * V.valuation (M.gen X β) ^ 3 := mul_le_mul' (mul_le_mul' h1 h2) le_rfl
            _ = V.valuation q0 * V.valuation (M.gen X β) ^ 3 := by rw [one_mul]

end w439130.w893729.v024315
