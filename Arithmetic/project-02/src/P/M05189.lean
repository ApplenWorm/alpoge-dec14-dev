import P.M89658
import P.M40766
import P.M77512

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959
open w439130.E (v936915 w931289 w932892 w060389)
open w439130.E.w816080 (v987712)
open w439130.G (w036615 w536022)

namespace w969002

variable {A : v166225} {q : Nat.Primes}

theorem w536976 (m : ℕ) (y y' : A.M.F) :
    dist ((A.v132842 q).v885041 ((m : ℝ≥0) • y)) ((A.v132842 q).v885041 ((m : ℝ≥0) • y')) ≤ m * dist y y' := by
  refine ((A.v132842 q).w453492 _ _).1.trans ?_
  rw [w560912.w500733, w560912.w500733, w903466.v039638, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (w560912.w473092 (A.v132842 q).w136977 y y') (Nat.cast_nonneg m)

theorem w713155 (g : w354531) (m : ℕ) (y : A.M.F) :
    dist (g • (A.v132842 q).v885041 ((m : ℝ≥0) • y)) ((A.v132842 q).v885041 ((m : ℝ≥0) • y)) ≤ m * dist (g • y) y := by
  have h : g • (A.v132842 q).v885041 ((m : ℝ≥0) • y) = (A.v132842 q).v885041 ((m : ℝ≥0) • (g • y)) :=
    (A.w504797 q g ((m : ℝ≥0) • y) y ((A.v132842 q).v885041 y)).1.symm.trans
      (congrArg (A.v132842 q).v885041 (A.tow058570.w527087 g (m : ℝ≥0) y))
  rw [h]
  exact w536976 m (g • y) y

end w969002

open w969002 in
theorem w907385 : w728719 := by
  intro w850199 w514295 w806775 w676694 w400779 w345452 w572488 A n ι _ _ K dep τ hK hS R q m hG
  have w803123 := w850199 K dep τ hK hS
  have w501723 := w514295 K dep τ hK hS
  have hloc : ∀ α, Loc (R.Z α) := R.w024166.1
  have w619423 : ∀ α, K.w922789 ≤ v115716 K dep τ α := fun α => (w803123.size α).2
  have w887369 : K.S.w889322 R.Z ((10 : ℕ) * K.π) :=
    ((w676694 K hK).2 R.Z (v115716 K dep τ) R.w024166 w803123.card.1).1 w619423 10 (by norm_num)
  have hc : (1 : ℕ) + 1 ≤ K.Q ^ 59 := by
    have h := hK.w695891 (i := 0) (j := 59) (by norm_num)
    rw [pow_zero, mul_one] at h
    linarith
  have w219450 : 1 ≤ K.w485201 60 := hK.w829988 le_rfl
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨?_, ?_, ?_⟩
  ·
    have hL := w572488 K dep τ hK hS q R.Z ((A.v132842 q).v885041 ((m : ℝ≥0) • R.yp)) (((q : ℕ) : ℤ) ^ m)
      (K.π / (K.Q : ℝ) ^ 20) (m * K.w485201 59) hloc (div_nonneg hK.w987722.1.le (hK.w654653 20).le)
      (mul_nonneg hm (hK.w317451 59).le) hG.step
    have hB := (w345452 R.Z ((A.v132842 q).v885041 ((m : ℝ≥0) • R.yp)) hloc).2.2.2 _ _ _ (R.v749107 q m) hL
    have h5 := w400779 K hK R.Z (K.w581994 _) (v604374 K dep τ) (w656684 K dep τ) R.y₀ R.yp (K.w485201 60) (K.w485201 60)
      100 100 1 1 w887369 R.w595336 R.w377796.2 (by norm_num) (by norm_num) hc
    have hdist : dist R.yp R.y₀ ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.w485201 60 + K.w485201 60 + 1) := by
      rw [dist_comm]
      linarith [(abs_le.1 h5.1).2, w501723.w076362]
    have hd : dist ((A.v132842 q).v885041 ((m : ℝ≥0) • R.yp)) (R.v749107 q m) ≤
        m * (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.w485201 60 + K.w485201 60 + 1)) :=
      (w536976 m R.yp R.y₀).trans (mul_le_mul_of_nonneg_left hdist hm)
    have e1 : (K.Q : ℝ) ^ 15 * (m * K.w485201 59) = m * K.w485201 44 := by
      rw [mul_left_comm, hK.w576254 (a := 15) (i := 44) (j := 59) (by norm_num)]
    have w376242 : 100 ≤ (K.Q : ℝ) ^ 2 := by
      have h := hK.w189020 (i := 0) (j := 2) (by norm_num)
      rwa [pow_zero, mul_one] at h
    have hunit : K.w485201 44 + 2 * (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.w485201 60 + K.w485201 60 + 1)) ≤
        2 * (K.Q : ℝ) ^ 2 * K.lam := by
      have w360717 : K.w485201 44 ≤ K.lam :=
        (hK.w841343 (i := 0) (j := 44) (by norm_num)).trans_eq v479324.w306008.w962076
      have w264636 : K.w485201 60 ≤ K.lam :=
        (hK.w841343 (i := 0) (j := 60) (by norm_num)).trans_eq v479324.w306008.w962076
      have hQl : 100 * K.lam ≤ (K.Q : ℝ) ^ 2 * K.lam := mul_le_mul_of_nonneg_right w376242 hK.w885716.le
      linarith [hK.w582702]
    have hp : (K.Q : ℝ) ^ 15 * (K.π / (K.Q : ℝ) ^ 20) ≤ K.π / 4 := by
      rw [hK.w628091 K.π (a := 15) (i := 5) (j := 20) (by norm_num)]
      have h := hK.w189020 (i := 0) (j := 5) (by norm_num)
      rw [pow_zero, mul_one] at h
      exact div_le_div_of_nonneg_left hK.w987722.1.le (by norm_num) (by linarith)
    refine (w345452 R.Z (R.v749107 q m) hloc).2.1 _ _ _ _ _ hB hp ?_
    rw [e1]
    have w952903 := mul_le_mul_of_nonneg_left hunit hm
    nlinarith [hd, w952903]
  ·
    intro g hoff
    have w923137 : w931289 (R.Z ∘ Prod.map Sum.inl id) (K.v687841 (v115716 K dep τ ∘ Sum.inl)) 0 :=
      w439130.E.w730737.1 R.Z _ 0 R.w024166
        ⟨Prod.map Sum.inl id, Sum.inl_injective.prodMap Function.injective_id⟩
    have w343753 : K.S.w889322 (R.Z ∘ Prod.map Sum.inl id) ((10 : ℕ) * K.π) :=
      ((w676694 K hK).2 _ (v115716 K dep τ ∘ Sum.inl) w923137 w803123.card.2.1).1 (fun α => w619423 _) 10
        (by norm_num)
    have w275348 : w673423 id (K.w581994 (w001217 K dep)) (K.w581994 (w001217 K dep)) :=
      ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
    have w325487 : w932892 (w060389 g (R.Z ∘ Prod.map Sum.inl id)) (v987712 id (R.Z ∘ Prod.map Sum.inl id))
        ((1 : ℕ) * K.π) := by
      rw [Nat.cast_one, one_mul]
      exact hoff
    have h2 := (w806775 K hK (R.Z ∘ Prod.map Sum.inl id) (K.w581994 (w001217 K dep))).carry
      (R.Z ∘ Prod.map Sum.inl id) id (K.w581994 (w001217 K dep)) g (w959806 K dep τ) R.y₀ (K.w485201 60) 99 1 1
      (fun α => hloc _) w325487 w275348 R.w370594
    have h3 := w400779 K hK (R.Z ∘ Prod.map Sum.inl id) (K.w581994 (w001217 K dep)) (w959806 K dep τ) (w959806 K dep τ)
      (g • R.y₀) R.y₀ (K.w485201 60) (K.w485201 60) 99 100 1 1 w343753 h2 R.w370594 (by norm_num) (by norm_num) hc
    have hy : dist (g • R.y₀) R.y₀ ≤ 3 * K.w485201 60 := by
      linarith [(abs_le.1 h3.1).2, h3.2.2.2.2]
    exact (w713155 g m R.y₀).trans (mul_le_mul_of_nonneg_left hy hm)
  ·
    have h4 := w400779 K hK R.Z (K.w581994 _) (v604374 K dep τ) (v604374 K dep τ) R.y₀ R.y₀ (K.w485201 60) (K.w485201 60)
      100 100 1 1 w887369 R.w595336 R.w595336 (by norm_num) (by norm_num) hc
    have hN : 0 ≤ w225675 R.y₀.w219048 := by
      have h := dist_nonneg (x := (A.v132842 q).v885041 R.y₀) (y := v887503.o)
      rwa [w877358.w128974] at h
    have hlu : m * Real.log (q : ℕ) ≤ K.L := by linarith [hG.hi, hK.w846178.1]
    unfold w108645 v162585.v749107
    rw [w877358.w128974, w560912.w500733, w889675, NNReal.coe_natCast]
    calc Real.log (q : ℕ) * (m * w225675 R.y₀.w219048) = (m * Real.log (q : ℕ)) * w225675 R.y₀.w219048 := by ring
      _ ≤ K.L * w225675 R.y₀.w219048 := mul_le_mul_of_nonneg_right hlu hN
      _ ≤ K.L * (w113447 K.S (v604374 K dep τ) 0 + K.w485201 60) :=
          mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 h4.2.2.1).2]) hK.w848826.le
      _ = K.L * w113447 K.S (v604374 K dep τ) 0 + K.w485201 73 * K.J := by rw [mul_add, v479324.w306008.w905924]
      _ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J := by
          have w153027 : K.w485201 73 ≤ K.lam :=
            (hK.w841343 (i := 0) (j := 73) (by norm_num)).trans_eq v479324.w306008.w962076
          have w376869 := hK.w189020 (i := 0) (j := 8) (by norm_num)
          rw [pow_zero, mul_one] at w376869
          have w308795 : K.w485201 73 * K.J ≤ (K.Q : ℝ) ^ 8 * K.lam / 2 * K.J :=
            mul_le_mul_of_nonneg_right (by nlinarith [hK.w885716]) hK.w705503.le
          linarith [w501723.all]

end w439130.w906888.w682013.v992012
