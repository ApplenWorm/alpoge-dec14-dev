module

public import P.M80571
public import P.M80458
public import P.M34304

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w665938
open w357961 w357961.w080701 w903466 w904492 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584 w883580.Field.v690086.w993584.w323032
open w883580.Field.v690086.w993584.w323032.w426546 w920300.w541013

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (E : w541013 L)

theorem w764683 {ι : Type} [Fintype ι] [DecidableEq ι] {q : ι → ℕ} [∀ z, NeZero (q z)]
    {X : ∀ z, w131897 → w778835 E.w.D (q z)} (hX : E.w295295 X) {x y : ι} (hxy : x ≠ y) (u : 𝓞 L)
    (hu : NumberField.house (u : L) ≤ E.sc.T ^ 62) (hd : (Fintype.card E.w.D : ℝ) ≤ E.sc.T)
    (hq : (q y : ℝ) * (8 * E.sc.T ^ 66 * E.g.β) ≤ q x) :
    v780494 (fun o => E.w.w623945 1 (E.w.w425505 1 (X x) fun o => u * E.w.w623945 1 (X y) o) o ≠
      E.w.w623945 1 (X x) o + u * E.w.w623945 1 (X y) o) ≤ E.sc.τ / 4 := by
  have hT := E.sc.w487912
  have w857782 : (1 : ℝ) ≤ E.sc.T := by linarith
  have w916902 : E.w.w809109 ^ 10 ≤ E.sc.T := E.w654594.2.2.2
  have w078799 : E.w.w809109 ^ 2 ≤ E.sc.T := by
    rcases le_total |E.w.w809109| 1 with h | h
    · have : E.w.w809109 ^ 2 ≤ 1 := by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h
      linarith
    · calc E.w.w809109 ^ 2 = |E.w.w809109| ^ 2 := (sq_abs _).symm
        _ ≤ |E.w.w809109| ^ 10 := pow_le_pow_right₀ h (by norm_num)
        _ = E.w.w809109 ^ 10 := by rw [pow_abs, abs_of_nonneg (by positivity)]
        _ ≤ E.sc.T := w916902
  set r : ℝ := E.w.w809109 ^ 2 * Fintype.card E.w.D * E.sc.T ^ 62 * q y with hr
  have hr0 : 0 ≤ r := by positivity
  have hB : ∀ o, w154501 (E.w.v072991 1) (u * E.w.w623945 1 (X y) o) ≤ ⌈r⌉₊ := by
    intro o
    unfold w154501
    refine Finset.sup_le fun i _ => ?_
    have h := w022412.w500003.w696227 E.w u hu (X y o) i
    have h' : (((E.w.v072991 1).repr (u * E.w.w623945 1 (X y) o) i).natAbs : ℝ) ≤ r := by
      rw [Nat.cast_natAbs, Int.cast_abs]; exact h
    exact_mod_cast h'.trans (Nat.le_ceil r)
  have h : w369767 (v908891 (X x) fun o => ((fun γ : w130799 x y => X γ.1 o), X y o)) := w263571 hX hxy
  have hi : w357961.w080701.Indep (X x) fun o => u * E.w.w623945 1 (X y) o := by
    refine v724198.w667195 h.v255836 fun o o' w882716 => ?_
    have h1 : X y o = X y o' := congrArg Prod.snd w882716
    simp only [w178017.w623945, h1]
  have w137697 := w155340 (E.w.v072991 1) h.v206528 hi hB
  refine le_trans (le_of_eq ?_) (w137697.trans ?_)
  · rfl
  have w094685 : (1 : ℝ) ≤ q y := by
    have : 0 < q y := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  have w190203 : (0 : ℝ) ≤ q y := by linarith
  have hceil : (⌈r⌉₊ : ℝ) ≤ r + 1 := (Nat.ceil_lt_add_one hr0).le
  have hr' : r ≤ E.sc.T ^ 65 * q y := by
    calc r = E.w.w809109 ^ 2 * Fintype.card E.w.D * E.sc.T ^ 62 * q y := hr
      _ ≤ E.sc.T * E.sc.T * E.sc.T ^ 62 * q y := by gcongr
      _ ≤ E.sc.T * E.sc.T * E.sc.T ^ 62 * q y * E.sc.T := le_mul_of_one_le_right (by positivity) w857782
      _ = E.sc.T ^ 65 * q y := by ring
  have w081660 : (1 : ℝ) ≤ E.sc.T ^ 65 * q y := one_le_mul_of_one_le_of_one_le (one_le_pow₀ w857782) w094685
  have hnum : (Fintype.card E.w.D : ℝ) * (⌈r⌉₊ : ℝ) ≤ 2 * E.sc.T ^ 66 * q y := by
    calc (Fintype.card E.w.D : ℝ) * (⌈r⌉₊ : ℝ) ≤ E.sc.T * (E.sc.T ^ 65 * q y + E.sc.T ^ 65 * q y) := by
          gcongr
          linarith
      _ = 2 * E.sc.T ^ 66 * q y := by ring
  have w814361 : 0 < E.g.β := E.g.w751549
  have w607208 : E.g.β⁻¹ ≤ E.sc.τ := E.w654594.1.1.2
  have hQx : (0 : ℝ) < q x := by
    have : 0 < q x := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  rw [div_le_iff₀ hQx]
  have w551961 : 0 ≤ E.sc.τ / 4 := by linarith [E.sc.w282656]
  calc (Fintype.card E.w.D : ℝ) * (⌈r⌉₊ : ℝ) ≤ 2 * E.sc.T ^ 66 * q y := hnum
    _ = E.g.β⁻¹ / 4 * (q y * (8 * E.sc.T ^ 66 * E.g.β)) := by
        field_simp
        ring
    _ ≤ E.sc.τ / 4 * (q y * (8 * E.sc.T ^ 66 * E.g.β)) := by
        gcongr
    _ ≤ E.sc.τ / 4 * q x := mul_le_mul_of_nonneg_left hq w551961

end w920300.w665938

end
