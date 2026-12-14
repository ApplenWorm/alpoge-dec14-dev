module
public import P.M04735

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w357961.w080701.w063112

variable {m : ℕ} [NeZero m]

theorem w239044.mono {τ τ' : ℝ} {E : w131897 → ZMod m} {V : w131897 → ℤ} (h : w239044 τ E V) (hτ : τ ≤ τ') : w239044 τ' E V :=
  ⟨h.1, h.2.trans hτ⟩

theorem w239044.w405995 {τ : ℝ} {E : w131897 → ZMod m} {V : w131897 → ℤ} (h : w239044 τ E V) : w369767 E :=
  h.1

theorem w239044.w652197 {τ τ' : ℝ} {E E' : w131897 → ZMod m} {V : w131897 → ℤ} (h : w239044 τ E V) (h' : w239044 τ' E' V) :
    v780494 (fun ω => E ω ≠ E' ω) ≤ τ + τ' := by
  have hsub : {ω | E ω ≠ E' ω} ⊆ {ω | E ω ≠ w398963 m V ω} ∪ {ω | E' ω ≠ w398963 m V ω} := by
    intro ω hω
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc
    exact hω (hc.1.trans hc.2.symm)
  calc v780494 (fun ω => E ω ≠ E' ω) = w682678.real {ω | E ω ≠ E' ω} := rfl
    _ ≤ w682678.real ({ω | E ω ≠ w398963 m V ω} ∪ {ω | E' ω ≠ w398963 m V ω}) := measureReal_mono hsub
    _ ≤ w682678.real {ω | E ω ≠ w398963 m V ω} + w682678.real {ω | E' ω ≠ w398963 m V ω} := measureReal_union_le _ _
    _ ≤ τ + τ' := add_le_add h.2 h'.2

theorem w104564 {q : ℕ} [NeZero q] {X : w131897 → ZMod q} (hX : w369767 X) :
    ∃ E : w131897 → ZMod m, w239044 ((m : ℝ) / q) E (w136914 X) := by
  classical
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  obtain ⟨Z, w512847, w437781⟩ := w264918 (ZMod m) hX.1
  have hXZ : Indep X Z := w437781.symm
  set k := q / m with hk
  have w815056 : k * m ≤ q := Nat.div_mul_le_self q m
  have hrm : q - k * m < m := by
    have h1 : m * k + q % m = q := Nat.div_add_mod q m
    have h2 : q % m < m := Nat.mod_lt _ hm
    rw [mul_comm] at h1
    generalize k * m = t at *
    omega
  let B : ZMod q → Prop := fun x => k * m ≤ x.val
  let E : w131897 → ZMod m := fun ω => if B (X ω) then Z ω else ((X ω).val : ZMod m)
  have w382820 : (Finset.univ.filter B).card = q - k * m := by
    rw [← Nat.card_Ico (k * m) q]
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B] at hx
      exact Finset.mem_Ico.2 ⟨hx, ZMod.val_lt x⟩
    · intro a _ b _ h
      exact ZMod.val_injective q h
    · intro n hn
      rw [Finset.mem_Ico] at hn
      refine ⟨(n : ZMod q), ?_, ZMod.val_cast_of_lt hn.2⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, ZMod.val_cast_of_lt hn.2]
      exact hn.1
  have w725415 : ∀ c : ZMod m, (Finset.univ.filter fun x : ZMod q => ¬ B x ∧ ((x.val : ZMod m) = c)).card = k := by
    intro c
    have hc : ((Finset.range (k * m)).filter fun n => n ≡ c.val [MOD m]).card = k := by
      have h0 := Nat.count_modEq_card (k * m) hm c.val
      rw [Nat.count_eq_card_filter_range] at h0
      rw [h0, Nat.mul_div_cancel _ hm, Nat.mul_mod_left]
      simp
    refine Eq.trans ?_ hc
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, not_le] at hx
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 hx.1, ?_⟩
      exact (ZMod.natCast_eq_natCast_iff _ _ _).1 (hx.2.trans (ZMod.natCast_zmod_val c).symm)
    · intro a _ b _ h
      exact ZMod.val_injective q h
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_range] at hn
      have hnq : n < q := lt_of_lt_of_le hn.1 w815056
      refine ⟨(n : ZMod q), ?_, ZMod.val_cast_of_lt hnq⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, not_le, ZMod.val_cast_of_lt hnq]
      exact ⟨hn.1, ((ZMod.natCast_eq_natCast_iff _ _ _).2 hn.2).trans (ZMod.natCast_zmod_val c)⟩
  have w651522 : v780494 (fun ω => B (X ω)) = ((q - k * m : ℕ) : ℝ) / q := by
    rw [w134808 hX B, w932335.v780494, ZMod.card]
    congr 2
    convert w382820
  have w975281 : ∀ c : ZMod m, v780494 (fun ω => ¬ B (X ω) ∧ ((X ω).val : ZMod m) = c) = (k : ℝ) / q := by
    intro c
    rw [w134808 hX (fun x => ¬ B x ∧ ((x.val : ZMod m) = c)), w932335.v780494, ZMod.card]
    congr 2
    convert w725415 c
  have hloc : Loc E := (hX.1.v908891 w512847.1).w966344 fun ω ω' h => by
    simp only [Prod.mk.injEq] at h
    simp only [E, h.1, h.2]
  refine ⟨E, ⟨hloc, fun c => ?_⟩, ?_⟩
  · have hsplit : {ω | E ω = c} = {ω | B (X ω) ∧ Z ω = c} ∪ {ω | ¬ B (X ω) ∧ ((X ω).val : ZMod m) = c} := by
      ext ω
      simp only [E, Set.mem_setOf_eq, Set.mem_union]
      by_cases hb : B (X ω) <;> simp [hb]
    have hdisj : Disjoint {ω | B (X ω) ∧ Z ω = c} {ω | ¬ B (X ω) ∧ ((X ω).val : ZMod m) = c} := by
      rw [Set.disjoint_left]
      intro ω h1 h2
      exact h2.1 h1.1
    have hmeas : MeasurableSet {ω | ¬ B (X ω) ∧ ((X ω).val : ZMod m) = c} :=
      w794093 (hX.1.w966344 (w733382 X fun x => ¬ B x ∧ ((x.val : ZMod m) = c)))
    have hind := w880111 hXZ B (fun z => z = c)
    have hZc := w512847.2 c
    calc v780494 (fun ω => E ω = c) = w682678.real {ω | E ω = c} := rfl
      _ = w682678.real {ω | B (X ω) ∧ Z ω = c} + w682678.real {ω | ¬ B (X ω) ∧ ((X ω).val : ZMod m) = c} := by
        rw [hsplit, measureReal_union hdisj hmeas]
      _ = v780494 (fun ω => B (X ω)) * v780494 (fun ω => Z ω = c) +
          v780494 (fun ω => ¬ B (X ω) ∧ ((X ω).val : ZMod m) = c) := by
        rw [← hind]; rfl
      _ = 1 / Fintype.card (ZMod m) := by
        rw [w651522, hZc, w975281 c, ZMod.card, Nat.cast_sub w815056, Nat.cast_mul]
        have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
        have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
        field_simp
        ring
  · have hsub : {ω | E ω ≠ w398963 m (w136914 X) ω} ⊆ {ω | B (X ω)} := by
      intro ω hω
      by_contra hb
      apply hω
      have hb' : ¬ B (X ω) := hb
      simp only [E, if_neg hb', w398963, w136914, Int.cast_natCast]
    calc v780494 (fun ω => E ω ≠ w398963 m (w136914 X) ω) = w682678.real {ω | E ω ≠ w398963 m (w136914 X) ω} := rfl
      _ ≤ w682678.real {ω | B (X ω)} := measureReal_mono hsub
      _ = ((q - k * m : ℕ) : ℝ) / q := w651522
      _ ≤ (m : ℝ) / q := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg q)
        exact_mod_cast hrm.le

end w883580
