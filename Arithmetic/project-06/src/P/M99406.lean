import P.M39044

noncomputable section
namespace w439130.v274497
open NumberField Real Module Function
open w351061 (ht)

namespace w119661

variable {F : Type} [Field F] [NumberField F]

theorem w528287 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    log (min a b) = log a + log b - log (max a b) := by
  have h := congrArg log (min_mul_max a b)
  rw [log_mul (lt_min ha hb).ne' (lt_max_of_lt_left ha).ne', log_mul ha.ne' hb.ne'] at h
  linarith

omit [NumberField F] in
theorem w384736 (w : InfinitePlace F) (y : F) :
    max 1 (w y) / 2 ≤ max (w y) (w (1 - y)) := by
  have h1 : w 1 ≤ w y + w (1 - y) := by
    have := w.1.add_le y (1 - y)
    rw [add_sub_cancel] at this
    exact this
  rw [map_one] at h1
  have hy := le_max_left (w y) (w (1 - y))
  have hy' := le_max_right (w y) (w (1 - y))
  rcases le_total 1 (w y) with h | h
  · rw [max_eq_right h]; linarith [(w.1.nonneg y : 0 ≤ w y)]
  · rw [max_eq_left h]; linarith

theorem w298582 (P : FinitePlace F) (y : F) : max 1 (P y) ≤ max (P y) (P (1 - y)) := by
  have h := P.add_le y (1 - y)
  rw [add_sub_cancel, map_one] at h
  exact max_le h (le_max_left _ _)

theorem w320726 {x : F} (hx : x ≠ 0) (S : Finset (FinitePlace F))
    (hS : mulSupport (fun P : FinitePlace F => P x) ⊆ S) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * log (w x) + ∑ P ∈ S, log (P x) = 0 := by
  have h := prod_abs_eq_one hx
  rw [finprod_eq_prod_of_mulSupport_subset _ hS] at h
  have hw : ∀ w : InfinitePlace F, w x ≠ 0 := fun w => (w.pos_iff.mpr hx).ne'
  have hP : ∀ P : FinitePlace F, P x ≠ 0 := fun P => (FinitePlace.pos_iff.mpr hx).ne'
  have h2 := congrArg log h
  rw [log_one, log_mul (Finset.prod_ne_zero_iff.mpr fun w _ => pow_ne_zero _ (hw w))
    (Finset.prod_ne_zero_iff.mpr fun P _ => hP P), log_prod (fun w _ => pow_ne_zero _ (hw w)),
    log_prod (fun P _ => hP P)] at h2
  simpa only [log_pow] using h2

end w119661

open w119661 in
theorem w929141 : w119661 := by
  intro F _ _ y hy hy1
  classical
  have w443835 : (1 : F) - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy1)
  set S : Finset (FinitePlace F) := (FinitePlace.hasFiniteMulSupport hy).toFinset ∪
    (FinitePlace.hasFiniteMulSupport w443835).toFinset with w677583
  have w047883 : mulSupport (fun P : FinitePlace F => P y) ⊆ S := fun P hP =>
    Finset.mem_coe.mpr (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr hP))
  have hS1 : mulSupport (fun P : FinitePlace F => P (1 - y)) ⊆ S := fun P hP =>
    Finset.mem_coe.mpr (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr hP))
  have hout : ∀ P, P ∉ S → P y = 1 ∧ P (1 - y) = 1 := fun P hP =>
    ⟨not_not.mp fun h => hP (w047883 h), not_not.mp fun h => hP (hS1 h)⟩
  have w987613 : ∑ᶠ P : FinitePlace F, log (min (P y) (P (1 - y))) =
      ∑ P ∈ S, log (min (P y) (P (1 - y))) := by
    refine finsum_eq_sum_of_support_subset _ fun P hP => ?_
    by_contra h
    obtain ⟨a, b⟩ := hout P h
    exact hP (by simp [a, b])
  have w330328 : ∑ᶠ P : FinitePlace F, log⁺ (P y) = ∑ P ∈ S, log⁺ (P y) := by
    refine finsum_eq_sum_of_support_subset _ fun P hP => ?_
    by_contra h
    exact hP (by simp [(hout P h).1])
  have hh := logHeight₁_eq y
  rw [w330328] at hh
  have w978985 := w320726 hy S w047883
  have p1 := w320726 w443835 S hS1
  have hinf : ∀ w : InfinitePlace F, (w.mult : ℝ) * log (min (w y) (w (1 - y))) ≤
      w.mult * log (w y) + w.mult * log (w (1 - y)) - w.mult * log⁺ (w y) + w.mult * log 2 := by
    intro w
    have ha : 0 < w y := w.pos_iff.mpr hy
    have hb : 0 < w (1 - y) := w.pos_iff.mpr w443835
    have hm : log⁺ (w y) - log 2 ≤ log (max (w y) (w (1 - y))) := by
      rw [posLog_eq_log_max_one ha.le, ← log_div (by positivity) two_ne_zero]
      exact log_le_log (by positivity) (w384736 w y)
    rw [w528287 ha hb]
    nlinarith [InfinitePlace.one_le_mult (w := w)]
  have hfin : ∀ P : FinitePlace F, log (min (P y) (P (1 - y))) ≤
      log (P y) + log (P (1 - y)) - log⁺ (P y) := by
    intro P
    have ha : 0 < P y := FinitePlace.pos_iff.mpr hy
    have hb : 0 < P (1 - y) := FinitePlace.pos_iff.mpr w443835
    rw [w528287 ha hb, posLog_eq_log_max_one ha.le]
    have := log_le_log (by positivity) (w298582 P y)
    linarith
  have w233073 := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => hinf w
  have sf := Finset.sum_le_sum fun P (_ : P ∈ S) => hfin P
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul] at w233073 sf
  have w098827 : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have w774704 : (finrank ℚ F : ℝ) * ht y = Height.logHeight₁ y := by
    simp only [w351061.ht]; field_simp
  rw [w987613, mul_sub, w774704, hh]
  rw [w098827] at w233073
  nlinarith [log_two_lt_d9]

end w439130.v274497
