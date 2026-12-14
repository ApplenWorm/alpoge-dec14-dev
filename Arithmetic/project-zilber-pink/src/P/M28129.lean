module
public import P.M25131
public import P.M83406
public import P.M07097

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace w883580.Field.w696189
open w357961 w903466 v767560

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

theorem w687468 {k : ℕ} (E : h.w555175 k) {p : L × L} (hp : p ≠ 0) :
    h.v319926 (E.v565840.v892529 p) = ∑ j ∈ Finset.range (2 * E.w492462), -h.w445346 ((E.v565840.v892529 p).step (E.w492462 - j)) := by
  classical
  haveI : Infinite L := inferInstance
  obtain ⟨hc, htop, hbot⟩ := w904492.v999155.w093978 E.tov999155 hp
  set y := E.v565840.v892529 p with hy
  set R := E.w492462 with hR
  have h0 : h.w445346 (⊤ : h.W.M.Sub Unit) = 0 := Ext.w415814 h.toExt
  have h1 : h.w445346 (⊥ : h.W.M.Sub Unit) = 0 := Ext.w896942 h.toExt
  have w102701 : (Finset.range (2 * R)).image (fun j : ℕ => (R : ℤ) - j) = Finset.Ioc (-(R : ℤ)) R := by
    ext n
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Ioc]
    constructor
    · rintro ⟨j, hj, rfl⟩
      omega
    · intro hn
      exact ⟨(R - n).toNat, by omega, by omega⟩
  have hsum : ∑ j ∈ Finset.range (2 * R), -h.w445346 (y.step (R - j)) =
      ∑ n ∈ Finset.Ioc (-(R : ℤ)) R, -h.w445346 (y.step n) := by
    rw [← w102701, Finset.sum_image (fun i _ j _ hij => by simpa using hij)]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    rfl
  rw [hsum]
  have w167635 : ∀ a : ℝ, h.w445346 (y.step a) = ∑ n ∈ Finset.Ioc (-(R : ℤ)) R,
      (Set.Ioc ((n : ℝ) - 1) n).indicator (fun _ => h.w445346 (y.step n)) a := by
    intro a
    have hind : ∀ n : ℤ, (Set.Ioc ((n : ℝ) - 1) n).indicator (fun _ => h.w445346 (y.step n)) a =
        if ⌈a⌉ = n then h.w445346 (y.step a) else 0 := by
      intro n
      by_cases hn : ⌈a⌉ = n
      · have hmem : a ∈ Set.Ioc ((n : ℝ) - 1) n := by
          rw [← hn]
          exact ⟨by linarith [Int.ceil_lt_add_one a], Int.le_ceil a⟩
        rw [Set.indicator_of_mem hmem, if_pos hn, hc a, hn]
      · have hmem : a ∉ Set.Ioc ((n : ℝ) - 1) n := by
          rintro ⟨w860464, h2'⟩
          exact hn ((Int.ceil_eq_iff).2 ⟨by linarith, h2'⟩)
        rw [Set.indicator_of_notMem hmem, if_neg hn]
    rw [Finset.sum_congr rfl (fun n _ => hind n),
      Finset.sum_ite_eq (Finset.Ioc (-(R : ℤ)) R) ⌈a⌉ (fun _ => h.w445346 (y.step a))]
    by_cases w660186 : ⌈a⌉ ∈ Finset.Ioc (-(R : ℤ)) R
    · rw [if_pos w660186]
    · rw [if_neg w660186]
      rw [Finset.mem_Ioc] at w660186
      rcases not_and_or.1 w660186 with hlo | hhi
      · have hle : a ≤ -(R : ℝ) := by
          have : ⌈a⌉ ≤ -(R : ℤ) := not_lt.1 hlo
          have : (⌈a⌉ : ℝ) ≤ -(R : ℝ) := by exact_mod_cast this
          linarith [Int.le_ceil a]
        have : y.step a = ⊤ := top_unique (htop ▸ y.anti hle)
        rw [this, h0]
      · have w112245 : (R : ℝ) + 1 ≤ (⌈a⌉ : ℝ) := by
          have : (R : ℤ) + 1 ≤ ⌈a⌉ := by omega
          exact_mod_cast this
        have : y.step a = ⊥ := by
          rw [hc a]
          exact bot_unique (hbot ▸ y.anti w112245)
        rw [this, h1]
  rw [show h.v319926 y = -∫ a, h.w445346 (y.step a) from rfl]
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall w167635)]
  rw [MeasureTheory.integral_finset_sum _ (fun n _ =>
    (MeasureTheory.integrable_indicator_iff measurableSet_Ioc).2
      (MeasureTheory.integrableOn_const (by simp)))]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [MeasureTheory.integral_indicator_const _ measurableSet_Ioc]
  simp

end w883580.Field.w696189
