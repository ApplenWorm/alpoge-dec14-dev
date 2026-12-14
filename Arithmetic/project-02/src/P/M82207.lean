module
public import P.M87273

@[expose] public section

noncomputable section
namespace w439130.V.w121505.v126221
open MvPolynomial w439130.V.w618655
open w439130.w966260.w930355 (v721114 w526300)
open Fintype (card)

namespace w263537

theorem w666759 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

theorem w086153 {ι : Type} {N N' m m' : ℕ} {J : ℝ} {y : ι → ℚ} (hN : N ≤ N') (hm : m ≤ m')
    (h : w603520 N' m J y) : w603520 N m' J y := by
  intro H hH hs
  refine h H hH ⟨hs.1.trans hN, fun b => ?_⟩
  have h0 : 0 ≤ w439130.v023688 (H.coeff b) := Real.log_nonneg (le_max_left _ _)
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) h0).trans (hs.2 b)

theorem w141330 {P X Y : ℕ} {J : ℝ} (hP : 0 < P) (hX : 2 ≤ X)
    (w513829 : 4 * (P : ℝ) * Real.log X ≤ J) (hY : Y ≤ max X ⌈Real.exp (J / ((2 * P : ℕ) : ℝ))⌉₊) :
    (P : ℝ) * Real.log Y ≤ J := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hX2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have w667311 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have w769764 : 0 ≤ (P : ℝ) * Real.log X := mul_nonneg hP'.le (w667311.le.trans hX2)
  have w632629 : 0 ≤ J := by linarith
  rcases Nat.eq_zero_or_pos Y with rfl | w597482
  · simpa using w632629
  have w939600 : (0 : ℝ) < Y := by exact_mod_cast w597482
  rcases le_max_iff.1 hY with h | h
  · have h1 : Real.log Y ≤ Real.log X := Real.log_le_log w939600 (by exact_mod_cast h)
    nlinarith [mul_le_mul_of_nonneg_left h1 hP'.le]
  · set t := J / ((2 * P : ℕ) : ℝ) with ht
    have w846707 : 0 ≤ t := div_nonneg w632629 (by positivity)
    have hE : (Y : ℝ) ≤ 2 * Real.exp t := by
      have h1 : (Y : ℝ) ≤ ⌈Real.exp t⌉₊ := by exact_mod_cast h
      have h2 := Nat.ceil_lt_add_one (Real.exp_pos t).le
      have h3 : 1 ≤ Real.exp t := Real.one_le_exp w846707
      linarith
    have w463900 : Real.log Y ≤ Real.log 2 + t := by
      calc Real.log Y ≤ Real.log (2 * Real.exp t) := Real.log_le_log w939600 hE
        _ = Real.log 2 + t := by rw [Real.log_mul (by norm_num) (Real.exp_pos t).ne', Real.log_exp]
    have w462405 : (P : ℝ) * t = J / 2 := by
      rw [ht]; push_cast; field_simp
    nlinarith [mul_le_mul_of_nonneg_left w463900 hP'.le, mul_le_mul_of_nonneg_left hX2 hP'.le]

theorem w342384 {σ τ : Type} [Fintype τ] (X L : ℕ) (p : σ → ℚ) (ω : τ → ℚ) :
    System X L p ω Finset.univ :=
  ⟨0, fun _ => ⟨by simp, by simp [w526300]⟩,
    ⟨fun i hi => absurd (Finset.mem_univ i) hi, fun v w573381 _ => funext fun l => w573381 l (Finset.mem_univ l)⟩⟩

theorem v791119 (w878374 : v155653) (w397415 : w625484) (w890316 : w902614) {s : ℕ} {τ : Type} [Fintype τ]
    [DecidableEq τ] {a X L A m : ℕ} {J : ℝ} {p : Fin s → ℚ} {ω : τ → ℚ} (hs : s + card τ ≤ a)
    (hA : w353121 a 3 ≤ A) (w073567 : a ≤ L) (hL : 0 < L) (hX : 2 ≤ X)
    (w513829 : ((m + 2) ^ size (A ^ (2 * card τ + 2) * L) : ℕ) * Real.log X ≤ J)
    (hp : w603520 (size (A ^ (2 * card τ + 2) * L)) m J p) {i Y : ℕ} {U : Finset τ}
    (hU : U.card + i ≤ card τ) (hXY : X ≤ Y)
    (hY : Y ≤ max X ⌈Real.exp (J / ((2 * (v455516 a A L m (card τ) i + 2) ^
      size (A * (v538031 a A L i + w353121 a 1)) : ℕ) : ℝ))⌉₊)
    (w317217 : System Y (v538031 a A L i) p ω U) :
    (∃ (U : Finset τ) (X' L' m' : ℕ), X ≤ X' ∧ L ≤ L' ∧ L' + w353121 a 1 ≤ A ^ (2 * card τ + 1) * L ∧
      System X' L' p ω U ∧ ((m' + 2) ^ size (A * (L' + w353121 a 1)) : ℕ) * Real.log X' ≤ J ∧
      w603520 (size (A * (L' + w353121 a 1))) m' J (Sum.elim p (ω ∘ Subtype.val : U → ℚ))) ∨
    ∃ (U' : Finset τ) (Y' : ℕ), U'.card + (i + 1) ≤ card τ ∧ X ≤ Y' ∧
      Y' ≤ max X ⌈Real.exp (J / ((2 * (v455516 a A L m (card τ) (i + 1) + 2) ^
        size (A * (v538031 a A L (i + 1) + w353121 a 1)) : ℕ) : ℝ))⌉₊ ∧
      System Y' (v538031 a A L (i + 1)) p ω U' := by
  have hi : i ≤ card τ := by omega
  have w128125 : 0 < w353121 a 3 := by unfold w353121; positivity
  have hA1 : 0 < A := by omega
  obtain ⟨hr0, w670618, w807921, hrec⟩ := w890316 a A L m (card τ) X J hA hL hX (by omega) w513829 i hi
  obtain ⟨w467514, -, hli⟩ := w397415 a A L i hA hL
  have w764872 : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have w632629 : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _) w764872) w513829
  have w462571 : A ^ (2 * i + 1) * L ≤ A ^ (2 * card τ + 1) * L :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hA1 (by omega))
  have hℓ : A * (v538031 a A L i + w353121 a 1) ≤ A ^ (2 * card τ + 2) * L :=
    calc A * (v538031 a A L i + w353121 a 1) ≤ A * (A ^ (2 * card τ + 1) * L) :=
          Nat.mul_le_mul_left _ (hli.trans w462571)
      _ = A ^ (2 * card τ + 2) * L := by ring
  have w788399 : v538031 a A L i + w353121 a 1 ≤ A * (v538031 a A L i + w353121 a 1) := Nat.le_mul_of_pos_left _ hA1
  by_cases hno : w603520 (size (A * (v538031 a A L i + w353121 a 1))) (v455516 a A L m (card τ) i) J
      (Sum.elim p (ω ∘ Subtype.val : U → ℚ))
  · refine Or.inl ⟨U, Y, v538031 a A L i, v455516 a A L m (card τ) i, hXY, w467514, hli.trans w462571, w317217, ?_, hno⟩
    have hP : 0 < (v455516 a A L m (card τ) i + 2) ^ size (A * (v538031 a A L i + w353121 a 1)) := by positivity
    exact w263537.w141330 hP hX w807921 hY
  rcases w878374 s τ a Y (v538031 a A L i) (A * (v538031 a A L i + w353121 a 1)) (v455516 a A L m (card τ) i) J p ω U hs
      (by omega) (by omega) hr0 (hX.trans hXY) w317217 hno with hd | ⟨j, hj, w619238⟩
  · exact absurd (w263537.w086153 (w263537.w666759 hℓ) w670618 hp) hd
  have hcard := Finset.card_erase_of_mem hj
  have hpos := Finset.card_pos.2 ⟨j, hj⟩
  have hr := hrec (by omega)
  set P := (v455516 a A L m (card τ) i + 2) ^ size (A * (v538031 a A L i + w353121 a 1)) with w799076
  set Q := (v455516 a A L m (card τ) (i + 1) + 2) ^ size (A * (v538031 a A L (i + 1) + w353121 a 1)) with w880091
  have hQP : 2 * Q ≤ 2 * P := by
    have : v455516 a A L m (card τ) i + 2 ≤ P :=
      Nat.le_self_pow (by unfold size; positivity) _
    omega
  have hQ : 0 < 2 * Q := by positivity
  have hmono : ⌈Real.exp (J / ((2 * P : ℕ) : ℝ))⌉₊ ≤ ⌈Real.exp (J / ((2 * Q : ℕ) : ℝ))⌉₊ :=
    Nat.ceil_mono (Real.exp_le_exp.2 (div_le_div_of_nonneg_left w632629 (by exact_mod_cast hQ)
      (by exact_mod_cast hQP)))
  refine Or.inr ⟨U.erase j, max Y ⌈Real.exp (J / (v455516 a A L m (card τ) i : ℝ))⌉₊, by omega,
    le_max_of_le_left hXY, ?_, w619238⟩
  rw [hr]
  exact max_le (hY.trans (max_le_max le_rfl hmono)) (le_max_right _ _)

end w263537

theorem w090934 : w263537 := by
  intro w878374 w397415 w890316 s τ _ _ a X L A m J p ω hs hA w073567 hL hX w513829 hp
  by_contra w713276
  have key : ∀ i, ∃ (U : Finset τ) (Y : ℕ), U.card + i ≤ card τ ∧ X ≤ Y ∧
      Y ≤ max X ⌈Real.exp (J / ((2 * (v455516 a A L m (card τ) i + 2) ^
        size (A * (v538031 a A L i + w353121 a 1)) : ℕ) : ℝ))⌉₊ ∧ System Y (v538031 a A L i) p ω U := by
    intro i
    induction i with
    | zero => exact ⟨Finset.univ, X, by simp, le_rfl, le_max_left _ _, w263537.w342384 X L p ω⟩
    | succ i ih =>
      obtain ⟨U, Y, hU, hXY, hY, w317217⟩ := ih
      exact (w263537.v791119 w878374 w397415 w890316 hs hA w073567 hL hX w513829 hp hU hXY hY w317217).resolve_left w713276
  obtain ⟨U, Y, hU, -⟩ := key (card τ + 1)
  omega

end w439130.V.w121505.v126221
