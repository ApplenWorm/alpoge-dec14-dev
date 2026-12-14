module
public import P.M44490
public import P.M28129
public import P.M25204
public import P.M57035

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace w883580.Field
open w357961 w903466 v767560 w080701

namespace v166225
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

theorem w284775 : ∃ c : ℝ, ∀ w809109 ≥ c, h.w036807 w809109 := by
  obtain ⟨c1, hc1, w378092⟩ := w696189.w625508 h
  refine ⟨2 * c1, fun w809109 w916902 => ?_⟩
  intro k E p Hp hp hHp h1 h2
  obtain ⟨ε, hε⟩ := w378092 E p Hp hp hHp h1 h2
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have w221876 : (0 : ℝ) ≤ E.w492462 := Nat.cast_nonneg _
  have w966046 : 0 ≤ ∑ v, h.v319926 (E.z v) + ((E.w492462 : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.w492462 : ℝ) + 1)) +
      ((E.w492462 : ℝ) + 1) * Real.log Hp := by
    have a : 0 ≤ ∑ v, h.v319926 (E.z v) := Finset.sum_nonneg fun v _ => h.w488754 (E.fin v)
    have b : 0 ≤ Real.log (2 * E.H * ((E.w492462 : ℝ) + 1)) := Real.log_nonneg (by nlinarith)
    have c : 0 ≤ Real.log Hp := Real.log_nonneg (by exact_mod_cast hHp)
    have : 0 ≤ ((E.w492462 : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.w492462 : ℝ) + 1)) := mul_nonneg (by positivity) b
    have : 0 ≤ ((E.w492462 : ℝ) + 1) * Real.log Hp := mul_nonneg (by positivity) c
    linarith
  have w036682 : ((2 * E.w492462 : ℕ) : ℝ) * w696189.w128037 h c1 E Hp ≤ h.w113777 w809109 E Hp := by
    unfold w696189.w128037 v166225.w113777
    set X := ∑ v, h.v319926 (E.z v) + ((E.w492462 : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.w492462 : ℝ) + 1)) +
      ((E.w492462 : ℝ) + 1) * Real.log Hp
    have hc : 2 * c1 ≤ w809109 := w916902
    have hn : (0 : ℝ) ≤ ((E.w492462 : ℝ) + 1) ^ 2 * X := mul_nonneg (by positivity) w966046
    have hcast : ((2 * E.w492462 : ℕ) : ℝ) = 2 * (E.w492462 : ℝ) := by push_cast; ring
    rw [hcast]
    have h3 : 2 * (E.w492462 : ℝ) * (c1 * ((E.w492462 : ℝ) + 1) * X) ≤ 2 * c1 * (((E.w492462 : ℝ) + 1) ^ 2 * X) := by
      have := mul_nonneg (mul_nonneg hc1 (by positivity : (0 : ℝ) ≤ (E.w492462 : ℝ) + 1)) w966046
      nlinarith
    calc 2 * (E.w492462 : ℝ) * (c1 * ((E.w492462 : ℝ) + 1) * X) ≤ 2 * c1 * (((E.w492462 : ℝ) + 1) ^ 2 * X) := h3
      _ ≤ w809109 * (((E.w492462 : ℝ) + 1) ^ 2 * X) := mul_le_mul_of_nonneg_right hc hn
      _ = w809109 * ((E.w492462 : ℝ) + 1) ^ 2 * X := by ring
  have hP : ((p.1 : L), (p.2 : L)) ≠ 0 := by
    intro h0
    apply hp
    have e1 : (p.1 : L) = 0 := congrArg Prod.fst h0
    have e2 : (p.2 : L) = 0 := congrArg Prod.snd h0
    exact Prod.ext (by exact_mod_cast e1) (by exact_mod_cast e2)
  refine ⟨w696189.w687414 h E p hp, ?_, ?_⟩
  · rw [w696189.w687468 h E hP]
    refine le_trans ?_ w036682
    calc ∑ j ∈ Finset.range (2 * E.w492462), -h.w445346 ((E.v565840.v892529 ((p.1 : L), (p.2 : L))).step (E.w492462 - j))
        ≤ ∑ _j ∈ Finset.range (2 * E.w492462), w696189.w128037 h c1 E Hp :=
          Finset.sum_le_sum fun j hj => (hε j (Finset.mem_range.1 hj)).2.2.1
      _ = ((2 * E.w492462 : ℕ) : ℝ) * w696189.w128037 h c1 E Hp := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · refine ⟨fun q => ∑ j ∈ Finset.range (2 * E.w492462), ε j q,
      fun q => Finset.sum_nonneg fun j hj => (hε j (Finset.mem_range.1 hj)).1 q, fun s => ?_,
      fun q E' hE hq => ?_⟩
    · refine le_trans ?_ w036682
      calc ∑ q ∈ s, (∑ j ∈ Finset.range (2 * E.w492462), ε j q) * h.w866283 q
          = ∑ j ∈ Finset.range (2 * E.w492462), ∑ q ∈ s, ε j q * h.w866283 q := by
            simp_rw [Finset.sum_mul]
            exact Finset.sum_comm
        _ ≤ ∑ _j ∈ Finset.range (2 * E.w492462), w696189.w128037 h c1 E Hp :=
            Finset.sum_le_sum fun j hj => (hε j (Finset.mem_range.1 hj)).2.1 s
        _ = ((2 * E.w492462 : ℕ) : ℝ) * w696189.w128037 h c1 E Hp := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    · refine le_trans (w696189.w832247 h E p q E' hE hq) ?_
      have w840424 : (0 : ℝ) ≤ 4 * E.w492462 := by positivity
      refine mul_le_mul_of_nonneg_left ?_ w840424
      exact Finset.sum_le_sum fun j hj => (hε j (Finset.mem_range.1 hj)).2.2.2 q E' hE hq

end v166225

end w883580.Field
