import P.M74246
import P.M66878
import P.M10674
import P.M03773
import P.M78089
import P.M35644

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w816080
open w357961 w357961.w075803 w903466 w439130.E.v208099 w439130.E.v307400
open w439130.G (w036615 w536022)
open w357961.w560388 (w689164)
open w357961.w560388.w779380 (w756867)

theorem w824376 {F' : Type} [Field F'] (B : w058570 F') (g : w354531) {S : B.M.Sub Unit}
    (hS : (B.act.hom g).app Unit S = S) : B.v481252 g (w560912.v777704 S) = w560912.v777704 S := by
  refine w560912.ext (funext fun c => ?_)
  rw [w058570.w372066, w560912.w340612]
  split_ifs
  · simp
  · exact hS
  · simp

theorem w551276 {A : v746865} {d : v622112 A} {n : ℕ} {K : v479324 d n} (hK : K.w306008) {α : Type}
    (x : w689164 α) (w240261 : w756867 x ≤ K.Q) :
    (w756867 x : ℝ) * (1 / (K.Q : ℝ) ^ 32 + 1 / (K.Q : ℝ) ^ 60) ≤ (1 / (K.Q : ℝ) ^ 15) ^ 2 := by
  have hsz' : (w756867 x : ℝ) ≤ K.Q := by exact_mod_cast w240261
  have e₁ : (1 : ℝ) / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 32 :=
    one_div_le_one_div_of_le (hK.w654653 32) (hK.v321964 (by norm_num))
  have w038244 : (0 : ℝ) < 1 / (K.Q : ℝ) ^ 32 := one_div_pos.2 (hK.w654653 32)
  have w573903 : (0 : ℝ) < 1 / (K.Q : ℝ) ^ 31 := one_div_pos.2 (hK.w654653 31)
  have e₂ : (w756867 x : ℝ) * (1 / (K.Q : ℝ) ^ 32 + 1 / (K.Q : ℝ) ^ 60) ≤ (K.Q : ℝ) ^ 1 * (2 / (K.Q : ℝ) ^ 32) := by
    calc (w756867 x : ℝ) * (1 / (K.Q : ℝ) ^ 32 + 1 / (K.Q : ℝ) ^ 60) ≤ (w756867 x : ℝ) * (2 / (K.Q : ℝ) ^ 32) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          rw [show (2 : ℝ) / (K.Q : ℝ) ^ 32 = 1 / (K.Q : ℝ) ^ 32 + 1 / (K.Q : ℝ) ^ 32 by ring]
          linarith
      _ ≤ (K.Q : ℝ) ^ 1 * (2 / (K.Q : ℝ) ^ 32) := by
          rw [pow_one]
          exact mul_le_mul_of_nonneg_right hsz' (by positivity)
  have e₃ : (K.Q : ℝ) ^ 1 * (2 / (K.Q : ℝ) ^ 32) = 2 / (K.Q : ℝ) ^ 31 := hK.w628091 2 rfl
  have e₄ : 100 * (1 / (K.Q : ℝ) ^ 31) ≤ 1 / (K.Q : ℝ) ^ 30 := hK.v170258 zero_le_one (by norm_num)
  have e₅ : (1 / (K.Q : ℝ) ^ 15) ^ 2 = 1 / (K.Q : ℝ) ^ 30 := by
    rw [div_pow, one_pow, ← pow_mul]
  have e₆ : (2 : ℝ) / (K.Q : ℝ) ^ 31 = 2 * (1 / (K.Q : ℝ) ^ 31) := by ring
  rw [e₅]
  linarith

theorem w565616 : w289169 := by
  intro _ fix w855470 w791201 A d n ι _ _ K dep τ a hK hS V x hx w240261
  have hat : x.v783589 fun i => a.w059462 (V.val i) (V.w253013 i) (1 / (K.Q : ℝ) ^ 32) 3 :=
    w689164.v783589.mono (fun i hi => ((w791201 a hK hS V).2 i hi).1) hx
  have hc : w756867 x * (3 + 1) ≤ K.Q ^ 9 := by
    have h₁ := hK.w695891 (i := 1) (j := 9) (by norm_num)
    rw [pow_one] at h₁
    generalize K.Q ^ 9 = M at h₁ ⊢
    omega
  have hc' : ((w756867 x * (3 + 1) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hc
  obtain ⟨w601594, w795580, B, hB, w892596⟩ := (w855470 a hK hS).1 V.val V.w253013 _ _ x hat hc
  have hfix : a.w021609 fun P E => x.eval fun i => V.w253013 i P E :=
    (fix a).2 V.w253013 x fun i => (fix a).1 _ _ _ _
  refine ⟨w601594, ?_, fun N => ⟨B, hB.trans (mul_le_mul_of_nonneg_right hc' hK.w837146), fun P hP w982678 E hE => ?_⟩⟩
  · have := mul_le_mul_of_nonneg_right hc' hK.w578368.le
    linarith
  obtain ⟨w158248, hd⟩ := w892596 P hP w982678
  refine ⟨(N : ℝ≥0) • w560912.v777704 (x.eval fun i => V.w253013 i P E), fun h hh => ?_, ?_⟩
  · show (A.res P).v481252 h _ = _
    rw [w058570.w527087, w824376 _ h (hfix P hP w158248 E hE.1 h hh)]
  · rw [v746865.w817772, w357961.w903466.v039638, v746865.w006805, NNReal.coe_natCast, div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)
    have key : dist (w560912.v777704 (A.red P (x.eval V.val))) (w560912.v777704 (x.eval fun i => V.w253013 i P E)) ^ 2 ≤
        (1 / (K.Q : ℝ) ^ 15) ^ 2 := by
      rw [w357961.w560912.w047084.w403311]
      exact (hd E hE).trans (w551276 hK x w240261)
    have h₀ : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 15 := (one_div_pos.2 (hK.w654653 15)).le
    have h₁ := dist_nonneg (x := w560912.v777704 (A.red P (x.eval V.val))) (y := w560912.v777704 (x.eval fun i => V.w253013 i P E))
    generalize (1 : ℝ) / (K.Q : ℝ) ^ 15 = r at key h₀ ⊢
    generalize dist (w560912.v777704 (A.red P (x.eval V.val))) (w560912.v777704 (x.eval fun i => V.w253013 i P E)) = δ at key h₁ ⊢
    nlinarith

end w439130.E.w816080
