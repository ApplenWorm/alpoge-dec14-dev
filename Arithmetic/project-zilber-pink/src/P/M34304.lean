module
public import P.M68006
public import P.M87003
public import P.M97003

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace w883580.Field.v690086.w993584.w022412.w500003

open w357961 w357961.w080701 w903466 w904492 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584 w883580.Field.v690086.w993584.w323032

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w996386 {D O : Type} [CommRing O] [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ O) {q : ℕ}
    (x : w778835 D q) (i : D) : b.repr (w136914 b x) i = ((x i).val : ℤ) := by
  rw [w136914, b.repr_sum_self]

theorem w696227 (w : w178017 L) {q : ℕ} [NeZero q] (u : 𝓞 L) {H : ℝ}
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
      rw [hy, w996386]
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

variable {w : w178017 L} {c cF : ℕ} {sc : w816080} {g : w566519} {w465045 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : v921748 L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : w446630 w c cF sc g w465045 σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {w340002 : ν → ℕ} [∀ γ, NeZero (w340002 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {w257478 : ℝ} {Λ : w.w889322 sc ν w340002 a w257478}
  {X : ∀ γ, w131897 → w778835 w.D (w340002 γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : w413662 K w340002 a w257478 Λ X x y lo hi pos α₀ lo' hi'} {w788604 : L ≃ₐ[ℚ] L} (w488775 : w022412 I w788604)

theorem w752310 (v : w488775.C) :
    v780494 (fun o => w.w623945 1 (w488775.D.w248530 v) o ≠ w.w623945 1 (X x) o + w488775.D.ul v * w.w623945 1 (X y) o) ≤ sc.τ / 4 := by
  obtain ⟨-, -, hDX, -, -, w060523, -, -⟩ := w488775.hD
  rw [← hDX, ← w060523]
  have hc := w488775.D.w587033
  have hR := w488775.D.w654594
  have hu := w488775.D.w671160 v
  set u : 𝓞 L := w488775.D.ul v with w657862
  have hT := sc.w487912
  have w857782 : 1 ≤ sc.T := by linarith
  have w916902 : w.w809109 ^ 10 ≤ sc.T := hR.2.2.2
  have hD : (Fintype.card w.D : ℝ) ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ Fintype.card (Option (w130799 x y ⊕ Unit)) := Nat.one_le_cast.mpr Fintype.card_pos
    have h2 := w488775.D.w696289.card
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
  set q : ℕ := w340002 y with hq
  set r : ℝ := w.w809109 ^ 2 * Fintype.card w.D * sc.T ^ 62 * q with hr
  have hr0 : 0 ≤ r := by positivity
  have hB : ∀ o, w154501 (w.v072991 1) (u * w.w623945 1 (w488775.D.w696289.U (.inr ())) o) ≤ ⌈r⌉₊ := by
    intro o
    unfold w154501
    refine Finset.sup_le fun i _ => ?_
    have h := w696227 w u hu (w488775.D.w696289.U (.inr ()) o) i
    have h' : (((w.v072991 1).repr (u * w.w623945 1 (w488775.D.w696289.U (.inr ())) o) i).natAbs : ℝ) ≤ r := by
      rw [Nat.cast_natAbs, Int.cast_abs]; exact h
    exact_mod_cast h'.trans (Nat.le_ceil r)
  have h : w369767 (v908891 w488775.D.w696289.X fun o => (w488775.D.w696289.T₀ o, w488775.D.w696289.T₁ o)) := w488775.D.w696289.w405995
  have hi : Indep w488775.D.w696289.X fun o => u * w.w623945 1 (w488775.D.w696289.U (.inr ())) o := by
    refine v724198.w667195 h.v255836 fun o o' w882716 => ?_
    have h1 : w488775.D.w696289.T₁ o = w488775.D.w696289.T₁ o' := congrArg Prod.snd w882716
    have h2 := w488775.D.w696289.w380393 () o o' h1
    simp only [w178017.w623945, h2]
  have w137697 := w155340 (w.v072991 1) h.v206528 hi hB
  refine le_trans (le_of_eq ?_) (w137697.trans ?_)
  · rfl
  have w190203 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hceil : (⌈r⌉₊ : ℝ) ≤ r + 1 := (Nat.ceil_lt_add_one hr0).le
  have w094685 : (1 : ℝ) ≤ q := by
    have : 0 < q := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  have hr' : r ≤ sc.T ^ 65 * q := by
    calc r = w.w809109 ^ 2 * Fintype.card w.D * sc.T ^ 62 * q := hr
      _ ≤ sc.T * sc.T * sc.T ^ 62 * q := by gcongr
      _ ≤ sc.T * sc.T * sc.T ^ 62 * q * sc.T := le_mul_of_one_le_right (by positivity) w857782
      _ = sc.T ^ 65 * q := by ring
  have w081660 : (1 : ℝ) ≤ sc.T ^ 65 * q := one_le_mul_of_one_le_of_one_le (one_le_pow₀ w857782) w094685
  have hnum : (Fintype.card w.D : ℝ) * (⌈r⌉₊ : ℝ) ≤ 2 * sc.T ^ 66 * q := by
    calc (Fintype.card w.D : ℝ) * (⌈r⌉₊ : ℝ) ≤ sc.T * (sc.T ^ 65 * q + sc.T ^ 65 * q) := by
          gcongr
          linarith
      _ = 2 * sc.T ^ 66 * q := by ring
  have w814361 : 0 < g.β := g.w751549
  have w874779 : sc.T ^ c ≤ g.β := hR.1.2.2.2.1
  have w607208 : g.β⁻¹ ≤ sc.τ := hR.1.1.2
  have w813904 : sc.T ^ 1000 ≤ g.β := (pow_le_pow_right₀ w857782 hc).trans w874779
  have w376869 : 8 * sc.T ^ 66 ≤ g.β ^ 2 := by
    have w195375 : 1 ≤ g.β := (one_le_pow₀ w857782).trans w813904
    have w785676 : (8 : ℝ) ≤ sc.T ^ 934 := by
      calc (8 : ℝ) ≤ sc.T := by linarith
        _ = sc.T ^ 1 := (pow_one _).symm
        _ ≤ sc.T ^ 934 := pow_le_pow_right₀ w857782 (by norm_num)
    calc 8 * sc.T ^ 66 ≤ sc.T ^ 934 * sc.T ^ 66 := by gcongr
      _ = sc.T ^ 1000 := by ring
      _ ≤ g.β := w813904
      _ = g.β * 1 := (mul_one _).symm
      _ ≤ g.β * g.β := by gcongr
      _ = g.β ^ 2 := (_root_.sq _).symm
  have hΓ : g.β ^ 3 ≤ (K.Γ : ℝ) := by
    have w132871 : 1 ≤ w465045 := by linarith [K.w509209]
    calc g.β ^ 3 = (g.β * 1) ^ 3 := by ring
      _ ≤ (g.β * w465045) ^ 3 := by gcongr
      _ ≤ K.Γ := K.w950682
  have w502249 : (q : ℝ) * K.Γ ≤ w340002 x := I.ratio
  have hQx : (0 : ℝ) < w340002 x := by
    have : 0 < w340002 x := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  rw [div_le_iff₀ hQx]
  calc (Fintype.card w.D : ℝ) * (⌈r⌉₊ : ℝ) ≤ 2 * sc.T ^ 66 * q := hnum
    _ ≤ q * g.β ^ 2 / 4 := by
        have := mul_le_mul_of_nonneg_left w376869 w190203
        linarith
    _ = g.β⁻¹ / 4 * (q * g.β ^ 3) := by
        field_simp
    _ ≤ sc.τ / 4 * (q * K.Γ) := by
        have w551961 : 0 ≤ sc.τ / 4 := by linarith [sc.w282656]
        exact mul_le_mul (div_le_div_of_nonneg_right w607208 (by norm_num)) (mul_le_mul_of_nonneg_left hΓ w190203)
          (by positivity) w551961
    _ ≤ sc.τ / 4 * w340002 x := by
        have w551961 : 0 ≤ sc.τ / 4 := by linarith [sc.w282656]
        exact mul_le_mul_of_nonneg_left w502249 w551961

end w883580.Field.v690086.w993584.w022412.w500003
