module
public import P.M60101

@[expose] public section

noncomputable section
namespace w439130.v875870.w066109
open NumberField Module TopologicalSpace w439130.V w439130.V.w618655 w439130.V.w052580 w439130.v875870 w667230

theorem w679122 (hL : w110534) {F : Type} [Field F] [NumberField F] (N N'' : ℕ+) (w988597 w053395 w413455 w427552 w627752 w900527 : w877358 F → ℝ)
    (T : Finset (w877358 F)) (m g : ℕ) (ε E₀ : ℝ) (hm : 0 < m) (hε : 1 / ((g : ℝ) + 1) ≤ ε)
    (hfK : w413455.support.Finite) (hfA : w427552.support.Finite) (hK : ∀ w, |w988597 w - w413455 w| ≤ Real.log (w.bound N))
    (hA : ∀ w, |w053395 w - w427552 w| ≤ Real.log (w.bound N)) (hD : ∀ w ∈ T, w627752 w ≤ w900527 w + Real.log (w.bound N))
    (hB : (∑ᶠ w, w413455 w) + ∑ w ∈ T, (w900527 w - w.w370835) ≤ 1 / ((g : ℝ) + 1) * ∑ᶠ w, w427552 w + E₀)
    (w285542 : -(2 * finrank ℚ F * Real.log (N'' : ℕ)) ≤ m * ∑ᶠ w, w427552 w) :
    (∑ᶠ w, w988597 w) + ∑ w ∈ T, (w627752 w - w.w370835) ≤
      E₀ + ε * ∑ᶠ w, w053395 w + 2 * finrank ℚ F * ((2 + ε) * Real.log (N : ℕ) + ε * Real.log (N'' : ℕ)) := by
  set d : ℝ := (finrank ℚ F : ℝ) with hd
  set L : ℝ := Real.log (N : ℕ) with w842274
  set L'' : ℝ := Real.log (N'' : ℕ) with w573163
  set S : ℝ := ∑ᶠ w, w427552 w with hS
  have w262360 : 0 ≤ L := Real.log_natCast_nonneg _
  have w471828 : 0 ≤ L'' := Real.log_natCast_nonneg _
  have w579870 : 0 ≤ d := Nat.cast_nonneg _
  have hg : (0 : ℝ) < (g : ℝ) + 1 := by positivity
  have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) hε
  have hKs := (w522014 hL N w988597 w413455 hfK hK).2
  have hAs := (w522014 hL N w053395 w427552 hfA hA).2
  rw [abs_le] at hKs hAs
  have hT : ∑ w ∈ T, (w627752 w - w.w370835) ≤ ∑ w ∈ T, (w900527 w - w.w370835) + 2 * d * L := by
    have h1 : ∑ w ∈ T, (w627752 w - w.w370835) ≤ ∑ w ∈ T, ((w900527 w - w.w370835) + Real.log (w.bound N)) :=
      Finset.sum_le_sum fun w hw => by linarith [hD w hw]
    rw [Finset.sum_add_distrib] at h1
    linarith [w180516 hL N T]
  have w935674 : 1 / ((g : ℝ) + 1) * S ≤ ε * S + 2 * ε * d * L'' := by
    rcases le_or_gt 0 S with h0 | h0
    · have : 0 ≤ 2 * ε * d * L'' := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hε h0]
    · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have w351207 : (m : ℝ) * S ≤ S := by nlinarith
      have hneg : 1 / ((g : ℝ) + 1) * S < 0 := mul_neg_of_pos_of_neg (by positivity) h0
      have : -(2 * d * L'') ≤ S := le_trans w285542 w351207
      nlinarith [mul_le_mul_of_nonneg_left this hε0.le]
  have w120135 : ε * S ≤ ε * ∑ᶠ w, w053395 w + 2 * ε * d * L := by
    nlinarith [mul_le_mul_of_nonneg_left (show S ≤ ∑ᶠ w, w053395 w + 2 * d * L by linarith) hε0.le]
  nlinarith

end w439130.v875870.w066109
