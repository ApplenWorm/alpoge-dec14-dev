import P.M68960
import P.M17749
import P.M64882
import P.M82500
import P.M95527

section

noncomputable section

namespace w403962.w525494

open _root_.NumberField Module

private theorem w451559 {F : Type} [Field F] [NumberField F] {I : Ideal (𝓞 F)}
    (hI : I ≠ ⊥) : 0 ≤ Real.log (Ideal.absNorm I : ℝ) :=
  Real.log_nonneg <| by exact_mod_cast Nat.one_le_iff_ne_zero.2 (mt Ideal.absNorm_eq_zero_iff.1 hI)

theorem w207176 {F : Type} [Field F] [NumberField F] (X : F) (B : ℝ) (hB : 0 ≤ B)
    (hX : ∀ w : InfinitePlace F, w X ≤ Real.exp B) :
    ∃ a c : 𝓞 F, c ≠ 0 ∧ (a : F) = X * c ∧ w439130.v896959.w168457 c ≤ w351061.ht X + w439130.v896959.w627752 F ∧
      w439130.v896959.w168457 a ≤ w351061.ht X + w439130.v896959.w627752 F + B ∧ w439130.v896959.w168457 (c - a) ≤ w351061.ht X +
          w439130.v896959.w627752 F + B + 1 ∧
      finrank ℚ F * (w351061.ht X - B) ≤ w370835 c ∧
      Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) ≤ finrank ℚ F * w439130.v896959.w627752 F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have w970660 : 0 ≤ w439130.v896959.w627752 F := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ |(discr F : ℝ)| by
      exact_mod_cast Int.one_le_abs (discr_ne_zero F))
    unfold w439130.v896959.w627752
    linarith
  obtain ⟨a', c', hc', w217141⟩ := IsFractionRing.div_surjective (A := 𝓞 F) X
  have hc0 : c' ≠ 0 := nonZeroDivisors.ne_zero hc'
  obtain ⟨J, w513829⟩ :=
    Ideal.dvd_iff_le.2 (Ideal.span_mono (show ({c'} : Set (𝓞 F)) ⊆ {a', c'} by simp))
  have w673276 : Ideal.span {a', c'} * J ≠ ⊥ := by rw [← w513829]; simpa using hc0
  have hD : Ideal.span {a', c'} ≠ ⊥ := fun h ↦ w673276 (by rw [h, Ideal.bot_mul])
  have w632629 : J ≠ ⊥ := fun h ↦ w673276 (by rw [h, Ideal.mul_bot])
  have w333736 : (0 : ℝ) < Ideal.absNorm J := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 w632629)
  obtain ⟨L, hL⟩ : ∃ L, Real.log (Ideal.absNorm J : ℝ) = L := ⟨_, rfl⟩
  have w262360 : 0 ≤ L := hL ▸ w451559 w632629
  have w016899 : (finrank ℚ F : ℝ) * (L / finrank ℚ F) = L := mul_div_cancel₀ _ hd.ne'
  have hs : 0 ≤ w439130.v896959.w627752 F + L / finrank ℚ F := add_nonneg w970660 (div_nonneg w262360 hd.le)
  have hnorm : w370835 c' = Real.log (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) + L := by
    rw [w185896, w513829, map_mul, Nat.cast_mul, Real.log_mul _ w333736.ne', hL]
    exact_mod_cast mt Ideal.absNorm_eq_zero_iff.1 hD
  obtain ⟨S, hS⟩ : ∃ S, ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w X)) = S :=
    ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS ▸ Finset.sum_nonneg fun w _ ↦
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left _ _))
  have hSB : S ≤ finrank ℚ F * B := by
    rw [← hS]
    calc ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w X))
        ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * B := by
          refine Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)]
          exact max_le (Real.one_le_exp hB) (hX w)
      _ = finrank ℚ F * B := by
          rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have w774704 := w411532 F a' c' hc0
  rw [w217141, hnorm, hS] at w774704
  obtain ⟨c, w277847, hc, w351557⟩ := w371637 J w632629
    (fun _ ↦ Real.exp (L / finrank ℚ F)) (fun _ ↦ Real.exp_pos _) <| le_of_eq <| by
      rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ← Real.exp_nat_mul, w016899,
        ← hL, Real.exp_log w333736]
  obtain ⟨a, ha⟩ : ∃ a : 𝓞 F, (a : F) = X * c := by
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 <| w513829 ▸
      Ideal.mul_mem_mul (Ideal.subset_span (by simp) : a' ∈ Ideal.span {a', c'}) w277847
    refine ⟨a, ?_⟩
    rw [← w217141, div_mul_eq_mul_div,
      eq_div_iff (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hc')]
    exact_mod_cast ha
  have w064821 : w439130.v896959.w168457 c ≤ w439130.v896959.w627752 F + L / finrank ℚ F :=
    w130867 c hs fun w ↦ by
      rw [Real.exp_add]; exact w351557 w
  have w082541 : w439130.v896959.w168457 a ≤ B + (w439130.v896959.w627752 F + L / finrank ℚ F) :=
    w130867 a (add_nonneg hB hs) fun w ↦ by
      rw [ha, map_mul, Real.exp_add, Real.exp_add]
      exact mul_le_mul (hX w) (w351557 w) (by positivity) (by positivity)
  have hac : (a : F) / c = X := by rw [ha, mul_div_cancel_right₀ _ (by exact_mod_cast hc)]
  have w875541 := w411532 F a c hc
  rw [hac, hS] at w875541
  have w982629 := w451559 (I := Ideal.span {a, c}) fun h ↦
    hc (Ideal.span_eq_bot.1 h c (by simp))
  have w291209 := (w408138 c hc).2
  have hdc := mul_le_mul_of_nonneg_left w064821 hd.le
  rw [mul_add, w016899] at hdc
  have hsub := w608365 c (-a)
  rw [w223511, ← sub_eq_add_neg] at hsub
  generalize L / finrank ℚ F = ℓ at *
  have w546845 : ℓ ≤ w351061.ht X := le_of_mul_le_mul_left (by linarith) hd
  have hmax : max (w439130.v896959.w168457 c) (w439130.v896959.w168457 a) ≤ w351061.ht X + w439130.v896959.w627752 F + B := max_le
      (by linarith) (by linarith)
  exact ⟨a, c, hc, ha, by linarith, by linarith, by linarith, by linarith, by linarith⟩

end w403962.w525494
