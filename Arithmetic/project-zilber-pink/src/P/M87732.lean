module
public import P.M87003
public import P.M97003

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section

open scoped NNReal NumberField

namespace w883580.Field.v690086.w993584.w165149.w889004

open w357961 w357961.w080701 w903466 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584.w165149

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w926410 {D O : Type} [CommRing O] [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ O) {q : ℕ}
    (x : w778835 D q) (i : D) : b.repr (w136914 b x) i = ((x i).val : ℤ) := by
  rw [w136914, b.repr_sum_self]

theorem w904343 (w : w178017 L) {q : ℕ} [NeZero q] (u : 𝓞 L) {H : ℝ}
    (hu : NumberField.house (u : L) ≤ H) (x : w778835 w.D q) (i : w.D) :
    (|((w.v072991 1).repr (u * w136914 (w.v072991 1) x) i : ℝ)|) ≤ w.w809109 ^ 2 * Fintype.card w.D * H * q := by
  have hHL := w.w949725.house
  have hc0 : 0 < w.w809109 := by
    have h1 := (hHL 1 1).2
    have w313712 : NumberField.house (((1 : 𝓞 L) : L)) = 1 := by
      simpa using NumberField.house_intCast (K := L) 1
    rw [w313712] at h1
    have hS : (0 : ℝ) ≤ ∑ j, (|((w.v072991 1).repr 1 j : ℝ)|) := Finset.sum_nonneg fun j _ => abs_nonneg _
    by_contra hn
    push_neg at hn
    nlinarith
  set y : 𝓞 L := w136914 (w.v072991 1) x with hy
  have hy1 : NumberField.house ((y : 𝓞 L) : L) ≤ w.w809109 * (Fintype.card w.D * q) := by
    refine (hHL 1 y).2.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hc0.le
    have hle : ∀ j ∈ (Finset.univ : Finset w.D), (|((w.v072991 1).repr y j : ℝ)|) ≤ q := by
      intro j _
      rw [hy, w926410]
      have w573381 : (x j).val ≤ q := (ZMod.val_lt (x j)).le
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast w573381
    calc ∑ j, (|((w.v072991 1).repr y j : ℝ)|) ≤ ∑ _j : w.D, (q : ℝ) := Finset.sum_le_sum hle
      _ = Fintype.card w.D * q := by simp [Finset.sum_const, nsmul_eq_mul]
  have hmul : (((u * y : 𝓞 L)) : L) = (u : L) * (y : L) := by push_cast; rfl
  have w152520 : 0 ≤ NumberField.house ((y : 𝓞 L) : L) := NumberField.house_nonneg _
  have hu0 : 0 ≤ NumberField.house (u : L) := NumberField.house_nonneg _
  calc (|((w.v072991 1).repr (u * y) i : ℝ)|) ≤ w.w809109 * NumberField.house (((u * y : 𝓞 L)) : L) := (hHL 1 (u * y)).1 i
    _ ≤ w.w809109 * (NumberField.house (u : L) * NumberField.house ((y : 𝓞 L) : L)) := by
        rw [hmul]; exact mul_le_mul_of_nonneg_left (NumberField.house_mul_le _ _) hc0.le
    _ ≤ w.w809109 * (H * (w.w809109 * (Fintype.card w.D * q))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hu hy1 w152520 (hu0.trans hu)) hc0.le
    _ = w.w809109 ^ 2 * Fintype.card w.D * H * q := by ring

variable {w : w178017 L} {sc : w816080} {g : w566519} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {w743383 w700772 : Type} [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772] {N : ℕ} [NeZero N]
  {w340002 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (w340002 γ)] {C : Type} [Fintype C] [DecidableEq C] {p : v921748 L}
  (D : v999155 w sc g c σ₀ w743383 w700772 N w340002 C p)

theorem v068534 (v : C) :
    v780494 (fun o => w.w623945 1 (D.w248530 v) o ≠ w.w623945 1 D.w696289.X o + D.ul v * w.w623945 1 D.Y o) ≤ (sc.T ^ 901)⁻¹ := by
  have hc := D.w587033
  have hR := D.w654594
  have hu := D.w671160 v
  set u : 𝓞 L := D.ul v with w657862
  have hT := sc.w487912
  have w404670 : 0 < sc.T := by linarith
  have w857782 : 1 ≤ sc.T := by linarith
  have w916902 : w.w809109 ^ 10 ≤ sc.T := hR.2.2.2
  have hD : (Fintype.card w.D : ℝ) ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ Unit)) := Nat.one_le_cast.mpr Fintype.card_pos
    have h2 := D.w696289.card
    have h0 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    nlinarith
  have w078799 : w.w809109 ^ 2 ≤ sc.T := by
    rcases le_total |w.w809109| 1 with h | h
    · have : w.w809109 ^ 2 ≤ 1 := by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h
      linarith
    · calc w.w809109 ^ 2 = |w.w809109| ^ 2 := (sq_abs _).symm
        _ ≤ |w.w809109| ^ 10 := pow_le_pow_right₀ h (by norm_num)
        _ = w.w809109 ^ 10 := by rw [pow_abs, abs_of_nonneg (by positivity)]
        _ ≤ sc.T := w916902
  set q : ℕ := w340002 (.inr D.w696289.j) with hq
  set r : ℝ := w.w809109 ^ 2 * Fintype.card w.D * sc.T ^ 62 * q with hr
  have hr0 : 0 ≤ r := by positivity
  have hB : ∀ o, w154501 (w.v072991 1) (u * w.w623945 1 (D.w696289.U (.inr D.w696289.j)) o) ≤ ⌈r⌉₊ := by
    intro o
    unfold w154501
    refine Finset.sup_le fun i _ => ?_
    have h := w904343 w u hu (D.w696289.U (.inr D.w696289.j) o) i
    have h' : (((w.v072991 1).repr (u * w.w623945 1 (D.w696289.U (.inr D.w696289.j)) o) i).natAbs : ℝ) ≤ r := by
      rw [Nat.cast_natAbs, Int.cast_abs]; exact h
    exact_mod_cast h'.trans (Nat.le_ceil r)
  have h : w369767 (v908891 D.w696289.X fun o => (D.w696289.T₀ o, D.w696289.T₁ o)) := D.w696289.w405995
  have hi : Indep D.w696289.X fun o => u * w.w623945 1 (D.w696289.U (.inr D.w696289.j)) o := by
    refine v724198.w667195 h.v255836 fun o o' w882716 => ?_
    have h1 : D.w696289.T₁ o = D.w696289.T₁ o' := congrArg Prod.snd w882716
    have h2 := D.w696289.w380393 D.w696289.j o o' h1
    simp only [w178017.w623945, h2]
  have w137697 := w155340 (w.v072991 1) h.v206528 hi hB
  refine le_trans (le_of_eq ?_) (w137697.trans ?_)
  · rfl
  have hN := D.w696289.w868008.1
  have w128625 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have w094685 : (1 : ℝ) ≤ q := by
    have : 0 < q := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  have hceil : (⌈r⌉₊ : ℝ) ≤ r + 1 := (Nat.ceil_lt_add_one hr0).le
  have hr' : r ≤ sc.T ^ 65 * q := by
    calc r = w.w809109 ^ 2 * Fintype.card w.D * sc.T ^ 62 * q := hr
      _ ≤ sc.T * sc.T * sc.T ^ 62 * q := by gcongr
      _ ≤ sc.T * sc.T * sc.T ^ 62 * q * sc.T := le_mul_of_one_le_right (by positivity) w857782
      _ = sc.T ^ 65 * q := by ring
  have w081660 : (1 : ℝ) ≤ sc.T ^ 65 * q := one_le_mul_of_one_le_of_one_le (one_le_pow₀ w857782) w094685
  have w337249 : (0 : ℝ) < sc.T ^ 901 := by positivity
  have hc' : sc.T * (2 * sc.T ^ 65) * sc.T ^ 901 ≤ sc.T ^ c := by
    calc sc.T * (2 * sc.T ^ 65) * sc.T ^ 901 ≤ sc.T * (sc.T * sc.T ^ 65) * sc.T ^ 901 := by gcongr; linarith
      _ = sc.T ^ 968 := by ring
      _ ≤ sc.T ^ c := pow_le_pow_right₀ w857782 (by omega)
  rw [div_le_iff₀ w128625, inv_mul_eq_div, le_div_iff₀ w337249]
  calc (Fintype.card w.D : ℝ) * (⌈r⌉₊ : ℝ) * sc.T ^ 901 ≤ sc.T * (sc.T ^ 65 * q + sc.T ^ 65 * q) * sc.T ^ 901 := by
        gcongr
        linarith
    _ = sc.T * (2 * sc.T ^ 65) * sc.T ^ 901 * q := by ring
    _ ≤ sc.T ^ c * q := by gcongr
    _ = q * sc.T ^ c := by ring
    _ ≤ N := hN

end w883580.Field.v690086.w993584.w165149.w889004
