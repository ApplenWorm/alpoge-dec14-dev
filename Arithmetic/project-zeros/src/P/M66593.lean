module
public import P.M75473

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

theorem w817777 (hN : v037641 h η β r k₀) {ω : w189047} {i : ℕ}
    (hst : ∀ j k, (ω j k : ℝ) ≤ r * ((ω j k : ℝ) - ω (j + 1) k)) (hle : ∀ j k, ω j k ≤ v599355.w929785 r η k₀ i j k)
    (hoff : ∀ j k, ¬ v599355.w864605 η k → ω j k = 0) : ω.v364617 r k₀ (w517947 η) := by
  have hr : (0 : ℝ) < r := by exact_mod_cast hN.w879364
  have hη := hN.w890138
  have w399561 : ∀ j k, ω j k ≤ 1 := by
    intro j k
    refine (hle j k).trans ?_
    unfold v599355.w929785 v599355.v407895
    have hx : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
    split_ifs
    · exact Real.toNNReal_le_one.mpr (by linarith)
    · exact le_refl _
    · exact zero_le_one
    · exact zero_le_one
  refine ⟨fun k => antitone_nat_of_succ_le fun j => ?_, w399561, fun j k hj => ?_, fun j k w713276 => ?_⟩
  · have h := hst j k
    have h0 : (0 : ℝ) ≤ ω j k := (ω j k).2
    have h1 : (0 : ℝ) ≤ ω (j + 1) k := (ω (j + 1) k).2
    have : (ω (j + 1) k : ℝ) ≤ ω j k := by nlinarith
    exact_mod_cast this
  · refine le_antisymm ((hle j k).trans (le_of_eq ?_)) (by positivity)
    have hrj : (r : ℝ) ≤ j := by exact_mod_cast hj
    have hx : (1 : ℝ) - ((i : ℝ) + j) / r ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hr]
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith
    have w693883 : ¬ j < r := by omega
    unfold v599355.w929785 v599355.v407895
    split_ifs <;> simp_all
  · have hb : v599355.w864605 η k := by
      by_contra hh
      exact w713276 (hoff j k hh)
    obtain ⟨h1, h2⟩ := hb
    have w306636 : (0 : ℝ) < k := by
      by_contra hh
      push_neg at hh
      have : (k : ℝ) * η ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hh hη.le
      have := Real.exp_le_one_iff.mpr this
      linarith
    have w532320 : (0 : ℤ) < k := by exact_mod_cast w306636
    refine ⟨le_trans hN.w721048 w532320.le, ?_⟩
    have h3 : ((k : ℝ) + 1) * η < Real.log 2 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have : ((k : ℝ) + 1) * η = ((k + 1 : ℤ) : ℝ) * η := by push_cast; ring
      linarith
    have h4 : (k : ℝ) < Real.log 2 / η := by
      rw [lt_div_iff₀ hη]
      nlinarith
    unfold w517947
    exact Int.lt_ceil.mpr h4

end w920300.v468098
