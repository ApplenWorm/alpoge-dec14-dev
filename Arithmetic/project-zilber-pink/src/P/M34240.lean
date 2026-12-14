module
public import P.M48425
public import P.M59972
public import P.M01095
public import P.M95603

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace w883580.Field.v690086.w986318
open w357961 w357961.w080701 w357961.w080701.w063112 w903466 w883580.Field

theorem w767040 {q : ℕ} [NeZero q] {X : w131897 → ZMod q} (hX : w369767 X) {s : w131897 → ℤ} {a : ℝ} (ha : 0 ≤ a)
    {Q : ℕ} (hQ : 0 < Q) (hs : ∀ o, (|s o| : ℝ) ≤ a) :
    v780494 (fun o => ¬ (0 ≤ ((X o).val : ℤ) + s o ∧ ((X o).val : ℤ) + s o < ((q / Q * Q : ℕ) : ℤ))) ≤
      (2 * a + Q) / q := by
  classical
  set M := q / Q * Q
  set c := ⌈a⌉₊
  set f := ⌊a⌋₊
  have hfl : ((f : ℕ) : ℤ) = ⌊a⌋ := Int.natCast_floor_eq_floor ha
  have hsub : ∀ o, ¬ (0 ≤ ((X o).val : ℤ) + s o ∧ ((X o).val : ℤ) + s o < (M : ℤ)) →
      (X o).val < c ∨ M ≤ (X o).val + f := by
    intro o h
    have hso := hs o
    have h1 : (s o : ℝ) ≤ a := le_trans (le_abs_self _) hso
    have h2 : -(s o : ℝ) ≤ a := le_trans (neg_le_abs _) hso
    by_cases h0 : 0 ≤ ((X o).val : ℤ) + s o
    · right
      have hlt : ¬ (((X o).val : ℤ) + s o < (M : ℤ)) := fun hh => h ⟨h0, hh⟩
      have w827350 : s o ≤ ⌊a⌋ := Int.le_floor.mpr (by exact_mod_cast h1)
      rw [← hfl] at w827350
      omega
    · left
      have hneg : (((X o).val : ℤ) : ℝ) + (s o : ℝ) < 0 := by exact_mod_cast (lt_of_not_ge h0)
      have hx : ((X o).val : ℝ) < a := by push_cast at hneg; linarith
      exact Nat.lt_ceil.mpr hx
  have hA : v780494 (fun o => (X o).val < c) ≤ (c : ℝ) / q := by
    rw [w883580.w768344.w832242 hX (· < c)]
    gcongr
    calc ((Finset.range q).filter (· < c)).card ≤ (Finset.range c).card :=
          Finset.card_le_card (fun v w573381 => by simp only [Finset.mem_filter] at w573381; simpa using w573381.2)
      _ = c := by simp
  have hB : v780494 (fun o => M ≤ (X o).val + f) ≤ ((q - (M - f) : ℕ) : ℝ) / q := by
    rw [w883580.w768344.w832242 hX (fun v => M ≤ v + f)]
    gcongr
    calc ((Finset.range q).filter (fun v => M ≤ v + f)).card ≤ (Finset.Ico (M - f) q).card :=
          Finset.card_le_card (fun v w573381 => by
            simp only [Finset.mem_filter, Finset.mem_range] at w573381
            simp only [Finset.mem_Ico]
            omega)
      _ = q - (M - f) := by simp
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have w245098 : q % Q + M = q := Nat.mod_add_div' q Q
  have hmodlt : q % Q < Q := Nat.mod_lt q hQ
  have w725415 : ((q - (M - f) : ℕ) : ℝ) ≤ (Q : ℝ) - 1 + f := by
    have : q - (M - f) ≤ Q - 1 + f := by omega
    calc ((q - (M - f) : ℕ) : ℝ) ≤ ((Q - 1 + f : ℕ) : ℝ) := by exact_mod_cast this
      _ = (Q : ℝ) - 1 + f := by
          rw [Nat.cast_add, Nat.cast_sub (by omega)]
          simp
  have w005232 : (c : ℝ) < a + 1 := Nat.ceil_lt_add_one ha
  have w741467 : (f : ℝ) ≤ a := Nat.floor_le ha
  calc v780494 (fun o => ¬ (0 ≤ ((X o).val : ℤ) + s o ∧ ((X o).val : ℤ) + s o < ((M : ℕ) : ℤ)))
      ≤ v780494 (fun o => (X o).val < c ∨ M ≤ (X o).val + f) := by
        unfold v780494
        exact measureReal_mono (fun o ho => hsub o ho)
    _ ≤ v780494 (fun o => (X o).val < c) + v780494 (fun o => M ≤ (X o).val + f) := by
        unfold v780494
        rw [Set.setOf_or]
        exact measureReal_union_le _ _
    _ ≤ (c : ℝ) / q + ((q - (M - f) : ℕ) : ℝ) / q := add_le_add hA hB
    _ ≤ (2 * a + Q) / q := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by linarith) hq.le

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w178017 L} {ω : v052466} {Y : ℕ} {ζ : ℝ}

theorem w100395 (T : w.w874671 ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y)
    (hN : 2 ≤ N') {Q : ℕ} (hQ : 0 < Q) (hQq : Q ≤ Y * N') {t : ℝ} {u u' : 𝓞 L}
    (hb : ∀ o j, (|(w.v072991 β).repr (u * T.w249891 β N' o) j| : ℝ) ≤ t * ((Y : ℝ) * N') ∧
      (|(w.v072991 β).repr (u' * T.w249891 β N' o) j| : ℝ) ≤ t * ((Y : ℝ) * N')) :
    v780494 (fun o => ¬ ∀ j, (0 ≤ (w.v072991 β).repr (T.w174256 β N' (false, u) o) j ∧
             (w.v072991 β).repr (T.w174256 β N' (false, u) o) j < ((Y * N' / Q * Q : ℕ) : ℤ)) ∧
      (0 ≤ (w.v072991 β).repr (T.w174256 β N' (true, u') o) j ∧
        (w.v072991 β).repr (T.w174256 β N' (true, u') o) j < ((Y * N' / Q * Q : ℕ) : ℤ))) ≤
      2 * Fintype.card w.D * (2 * t + Q / ((Y : ℝ) * N')) := by
  classical
  have w853981 : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have w128625 : (0 : ℝ) < N' := by exact_mod_cast (show 0 < N' by omega)
  have hq : (0 : ℝ) < (Y : ℝ) * N' := mul_pos w853981 w128625
  rcases lt_or_ge t 0 with ht | ht
  · by_cases hD : IsEmpty w.D
    · have h0 : v780494 (fun o => ¬ ∀ j, (0 ≤ (w.v072991 β).repr (T.w174256 β N' (false, u) o) j ∧
          (w.v072991 β).repr (T.w174256 β N' (false, u) o) j < ((Y * N' / Q * Q : ℕ) : ℤ)) ∧
          (0 ≤ (w.v072991 β).repr (T.w174256 β N' (true, u') o) j ∧
          (w.v072991 β).repr (T.w174256 β N' (true, u') o) j < ((Y * N' / Q * Q : ℕ) : ℤ))) = 0 := by
        unfold v780494
        simp [IsEmpty.forall_iff]
      rw [h0, Fintype.card_eq_zero]
      simp
    · exfalso
      obtain ⟨j⟩ := not_isEmpty_iff.mp hD
      obtain ⟨o⟩ := nonempty_of_isProbabilityMeasure (w682678)
      have h1 := (hb o j).1
      have h2 : t * ((Y : ℝ) * N') < 0 := mul_neg_of_neg_of_pos ht hq
      linarith [abs_nonneg ((((w.v072991 β).repr (u * T.w249891 β N' o) j : ℤ)) : ℝ)]
  · set a := t * ((Y : ℝ) * N') with w112074
    have ha : 0 ≤ a := mul_nonneg ht hq.le
    have w889814 : ∀ o j, (w.v072991 β).repr (T.w174256 β N' (false, u) o) j =
        ((T.w365126 β N' o j).val : ℤ) + (w.v072991 β).repr (u * T.w249891 β N' o) j := by
      intro o j
      change (w.v072991 β).repr (w136914 (w.v072991 β) (T.w365126 β N' o) + u * T.w249891 β N' o) j = _
      rw [map_add, Finsupp.add_apply, w577046]
    have w392197 : ∀ o j, (w.v072991 β).repr (T.w174256 β N' (true, u') o) j =
        ((T.w246095 β N' o j).val : ℤ) + (w.v072991 β).repr (u' * T.w249891 β N' o) j := by
      intro o j
      change (w.v072991 β).repr (w136914 (w.v072991 β) (T.w246095 β N' o) + u' * T.w249891 β N' o) j = _
      rw [map_add, Finsupp.add_apply, w577046]
    have hcast : (((Y * N' : ℕ) : ℝ)) = (Y : ℝ) * N' := by push_cast; ring
    have w021265 : ∀ j, v780494 (fun o => ¬ (0 ≤ (w.v072991 β).repr (T.w174256 β N' (false, u) o) j ∧
        (w.v072991 β).repr (T.w174256 β N' (false, u) o) j < ((Y * N' / Q * Q : ℕ) : ℤ))) ≤
        (2 * a + Q) / ((Y : ℝ) * N') := by
      intro j
      simp only [w889814]
      have hX : w369767 (fun o => T.w365126 β N' o j) :=
        w883580.w684230 (E := fun j o => T.w365126 β N' o j) (T.w543569 β hY hN) j
      have := w767040 (q := Y * N') hX (s := fun o => (w.v072991 β).repr (u * T.w249891 β N' o) j) ha hQ
        (fun o => (hb o j).1)
      rwa [hcast] at this
    have w616499 : ∀ j, v780494 (fun o => ¬ (0 ≤ (w.v072991 β).repr (T.w174256 β N' (true, u') o) j ∧
        (w.v072991 β).repr (T.w174256 β N' (true, u') o) j < ((Y * N' / Q * Q : ℕ) : ℤ))) ≤
        (2 * a + Q) / ((Y : ℝ) * N') := by
      intro j
      simp only [w392197]
      have hX : w369767 (fun o => T.w246095 β N' o j) :=
        w883580.w684230 (E := fun j o => T.w246095 β N' o j) (T.w968874 β hY hN) j
      have := w767040 (q := Y * N') hX (s := fun o => (w.v072991 β).repr (u' * T.w249891 β N' o) j) ha hQ
        (fun o => (hb o j).2)
      rwa [hcast] at this
    calc _ ≤ v780494 (fun o => ∃ j ∈ (Finset.univ : Finset w.D),
          (¬ (0 ≤ (w.v072991 β).repr (T.w174256 β N' (false, u) o) j ∧
            (w.v072991 β).repr (T.w174256 β N' (false, u) o) j < ((Y * N' / Q * Q : ℕ) : ℤ))) ∨
          (¬ (0 ≤ (w.v072991 β).repr (T.w174256 β N' (true, u') o) j ∧
            (w.v072991 β).repr (T.w174256 β N' (true, u') o) j < ((Y * N' / Q * Q : ℕ) : ℤ)))) := by
          unfold v780494
          refine measureReal_mono (fun o ho => ?_)
          obtain ⟨j, hj⟩ := not_forall.mp ho
          exact ⟨j, Finset.mem_univ _, not_and_or.mp hj⟩
      _ ≤ ∑ j ∈ (Finset.univ : Finset w.D), v780494 (fun o =>
          (¬ (0 ≤ (w.v072991 β).repr (T.w174256 β N' (false, u) o) j ∧
            (w.v072991 β).repr (T.w174256 β N' (false, u) o) j < ((Y * N' / Q * Q : ℕ) : ℤ))) ∨
          (¬ (0 ≤ (w.v072991 β).repr (T.w174256 β N' (true, u') o) j ∧
            (w.v072991 β).repr (T.w174256 β N' (true, u') o) j < ((Y * N' / Q * Q : ℕ) : ℤ)))) := by
          unfold v780494
          refine (measureReal_mono (fun o ho => ?_) (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
          obtain ⟨j, hj, hB⟩ := ho
          exact Set.mem_biUnion hj hB
      _ ≤ ∑ _j ∈ (Finset.univ : Finset w.D), 2 * ((2 * a + Q) / ((Y : ℝ) * N')) := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          have w574403 : ∀ A B : w131897 → Prop, v780494 (fun o => A o ∨ B o) ≤ v780494 A + v780494 B := by
            intro A B
            unfold v780494
            rw [Set.setOf_or]
            exact measureReal_union_le _ _
          refine (w574403 _ _).trans ?_
          linarith [w021265 j, w616499 j]
      _ = 2 * Fintype.card w.D * (2 * t + Q / ((Y : ℝ) * N')) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, w112074]
          field_simp

end w883580.Field.v690086.w986318
