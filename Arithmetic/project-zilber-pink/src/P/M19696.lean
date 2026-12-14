module
public import P.M21044

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : w131897 → ZMod (p ^ n)} {m : ℕ}

theorem w674874 (hW : w356041) {U : Set ℝ} (hU : IsOpen U) (hUI : U ⊆ v383305 p) (hm : m < n)
    (hk : 3 ≤ N.card) (hE : w369767 (v908891 E₁ E₂)) (s : OnePoint (ZMod p)) :
    w225675 ((N.card : ℝ≥0) • w662844 S n m (N.card : ℝ≥0)⁻¹ (w868153 U) E₁ E₂ s) ^ 2 ≤
      w530770 (v812354 p N (w118096 S n m (w868153 U) E₁ E₂) s) ((N.card : ℝ≥0) • w662844 S n m (N.card : ℝ≥0)⁻¹ (w868153 U) E₁ E₂ s) := by
  have h3 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have w532320 : (0 : ℝ) < (N.card : ℝ≥0) := by push_cast; linarith
  have hε2 : (N.card : ℝ≥0)⁻¹ + (N.card : ℝ≥0)⁻¹ ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [← two_mul, mul_inv_le_iff₀ (by linarith)]
    linarith
  have hε : (N.card : ℝ≥0)⁻¹ ≤ 1 - (N.card : ℝ≥0)⁻¹ := le_tsub_of_add_le_left hε2
  have w316566 : (N.card : ℝ≥0)⁻¹ ≤ 1 := le_trans le_self_add hε2
  have hε0 : (0 : ℝ) < ((N.card : ℝ≥0)⁻¹ : ℝ≥0) := by
    rw [NNReal.coe_inv]; exact inv_pos.mpr w532320
  have ha : (0 : ℝ) < ((1 - (N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) :=
    lt_of_lt_of_le hε0 (NNReal.coe_le_coe.mpr hε)
  set k : ℝ≥0 := (N.card : ℝ≥0)
  set ε : ℝ≥0 := k⁻¹
  set c : ℝ := 2 * m + ((1 - ε : ℝ≥0) : ℝ) ^ 2 + (ε : ℝ) ^ 2
  have hc : 0 < c := by
    have h1 := sq_pos_of_pos ha
    have h2 : (0 : ℝ) ≤ 2 * m := by positivity
    have h4 := sq_nonneg (ε : ℝ)
    linarith
  have w262958 : MeasurableSet U := hU.measurableSet
  have w654338 : w818276 p (w868153 U) := w894523 hW w262958 hUI
  set ξ := v812354 p N (w118096 S n m (w868153 U) E₁ E₂) s with hξ
  set A : ℝ := 12 * w225675 ξ + 8 with hA
  apply w265864.w618728 (max ((k : ℝ) * √c) (A / ((k : ℝ) ^ 2 * c)))
  intro t w846707 w038255
  obtain ⟨η, Λ, hη, w603770, hsub, w855330⟩ := w111322 S.w868376 hU hUI (pow_pos w846707 2)
  have hI : ∀ l ∈ Λ, w247121 η l ⊆ v383305 p := fun l hl => (hsub l hl).trans hUI
  have hPl : ∀ l ∈ Λ, w818276 p (w265864.w158275 η l) := fun l hl => w029823 (hI l hl)
  have w077374 : w818276 p (∑ l ∈ Λ, w265864.w158275 η l) := w818276.v078602 (t := Λ) hPl
  have w332455 : w629832 p (w868153 U) (∑ l ∈ Λ, w265864.w158275 η l) < t ^ 2 := w855330
  have hP0 : ∀ l, 0 ≤ w025060 p (w265864.w158275 η l) (w265864.w158275 η l) := fun l =>
    integral_nonneg fun μ => by positivity
  have w294159 : ∀ l ∈ Λ, (k : ℝ) ^ 2 * c * w025060 p (w265864.w158275 η l) (w265864.w158275 η l) -
      A * t * w025060 p (w265864.w158275 η l) (w265864.w158275 η l) ≤
      w530770 ξ (k • w662844 S n m ε (w265864.w158275 η l) E₁ E₂ s) := by
    intro l hl
    have w484628 := w603770.par l hl
    have hle : w265864.w158275 η l ≤ w868153 U := w265864.w722576 (hsub l hl)
    have w895930 : w818276 p (w868153 U - w265864.w158275 η l) := w818276.v121055 w654338 (hPl l hl).1
    have hsplit : w118096 S n m (w868153 U) E₁ E₂ = fun v =>
        w118096 S n m (w265864.w158275 η l) E₁ E₂ v ⊞₂ w118096 S n m (w868153 U - w265864.w158275 η l) E₁ E₂ v := by
      funext v
      rw [← w962149 S (hPl l hl) w895930 hm hE v, add_tsub_cancel_of_le hle]
    have w132038 := w227803 N (w118096 S n m (w265864.w158275 η l) E₁ E₂)
      (w118096 S n m (w868153 U - w265864.w158275 η l) E₁ E₂) s
    rw [← hsplit, ← hξ] at w132038
    have w022392 : 0 ≤ ∑ v ∈ N, ∑ w ∈ N,
        w530770 (w118096 S n m (w265864.w158275 η l) E₁ E₂ w) (w118096 S n m (w868153 U - w265864.w158275 η l) E₁ E₂ v) :=
      Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun w _ => w453031 S (hPl l hl) w895930 hm hE w v
    have w752278 : dist (v812354 p N (w118096 S n m (w265864.w158275 η l) E₁ E₂) s)
        (k • w662844 S n m ε (w265864.w158275 η l) E₁ E₂ s) ≤ lo η l * (η * √(2 * v489123 η)) :=
      w852406 S w484628 (hI l hl) hm hk hE s
    have key := w265864.w031620 (u := ξ) (by linarith) w752278
    have w032394 := w265864.w455672 w484628 w846707 w038255 hη.le
    have w721472 : 0 ≤ v489123 η := by
      rw [← w484628.w172837.1]
      exact integral_nonneg fun μ => by positivity
    have w971163 : 0 ≤ lo η l := by
      unfold lo
      exact mul_nonneg (by linarith [w484628.v596482]) (by linarith [w484628.w173977])
    have w396782 : lo η l ≤ l := by
      unfold lo
      nlinarith [w484628.v596482, w484628.w512593]
    have w522544 : 0 ≤ lo η l * (η * √(2 * v489123 η)) :=
      mul_nonneg w971163 (mul_nonneg w484628.w512593.le (Real.sqrt_nonneg _))
    have w384177 : lo η l ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ w971163 w396782 2
    have w888741 : (lo η l * (η * √(2 * v489123 η))) ^ 2 ≤ 2 * (η * l) ^ 2 * v489123 η := by
      calc (lo η l * (η * √(2 * v489123 η))) ^ 2 = lo η l ^ 2 * (η ^ 2 * (2 * v489123 η)) := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
        _ ≤ l ^ 2 * (η ^ 2 * (2 * v489123 η)) :=
            mul_le_mul_of_nonneg_right w384177 (mul_nonneg (sq_nonneg _) (by linarith))
        _ = 2 * (η * l) ^ 2 * v489123 η := by ring
    have hδ : lo η l * (η * √(2 * v489123 η)) ≤ 4 * t * w025060 p (w265864.w158275 η l) (w265864.w158275 η l) :=
      ((le_abs_self _).trans (Real.abs_le_sqrt w888741)).trans w032394.1
    have hδ2 := w888741.trans w032394.2
    have h1 := mul_le_mul_of_nonneg_left hδ (w603083 ξ)
    have w254702 : w225675 (k • w662844 S n m ε (w265864.w158275 η l) E₁ E₂ s) ^ 2 =
        (k : ℝ) ^ 2 * c * w025060 p (w265864.w158275 η l) (w265864.w158275 η l) := by
      rw [w889675, mul_pow, ← w206583, w073905 S (hPl l hl) (hPl l hl) hm hε hE s]
      ring
    rw [hA]
    linarith
  have w600187 : ∑ l ∈ Λ, w530770 ξ (k • w662844 S n m ε (w265864.w158275 η l) E₁ E₂ s) ≤
      w530770 ξ (k • w662844 S n m ε (∑ l ∈ Λ, w265864.w158275 η l) E₁ E₂ s) := by
    simp_rw [w659468]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (w508900 S Λ (γ := fun l => w265864.w158275 η l) hPl hm w316566 hE ξ s) (NNReal.coe_nonneg k)
  have w870783 : w225675 (k • w662844 S n m ε (∑ l ∈ Λ, w265864.w158275 η l) E₁ E₂ s) ^ 2 =
      (k : ℝ) ^ 2 * c * ∑ l ∈ Λ, w025060 p (w265864.w158275 η l) (w265864.w158275 η l) := by
    rw [w889675, mul_pow, ← w206583, w073905 S w077374 w077374 hm hε hE s, w265864.w544810 w603770 hI]
    ring
  have w800715 : ((k : ℝ) ^ 2 * c - A * t) * ∑ l ∈ Λ, w025060 p (w265864.w158275 η l) (w265864.w158275 η l) ≤
      w530770 ξ (k • w662844 S n m ε (∑ l ∈ Λ, w265864.w158275 η l) E₁ E₂ s) := by
    refine le_trans (le_of_eq ?_) ((Finset.sum_le_sum w294159).trans w600187)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hS0 : 0 ≤ ∑ l ∈ Λ, w025060 p (w265864.w158275 η l) (w265864.w158275 η l) :=
    Finset.sum_nonneg fun l _ => hP0 l
  refine ⟨k • w662844 S n m ε (∑ l ∈ Λ, w265864.w158275 η l) E₁ E₂ s, ?_, ?_⟩
  ·
    rw [w903466.v039638]
    have w469865 := w802601 S w654338 w077374 hm w316566 hE s
    have hsq := Real.sq_sqrt hc.le
    have hs0 := Real.sqrt_nonneg c
    have hd : dist (w662844 S n m ε (∑ l ∈ Λ, w265864.w158275 η l) E₁ E₂ s)
        (w662844 S n m ε (w868153 U) E₁ E₂ s) ≤ √c * t := by
      rw [dist_comm]
      by_contra hlt
      push_neg at hlt
      have hst : 0 ≤ √c * t := mul_nonneg hs0 w846707.le
      have hmul := mul_lt_mul'' hlt hlt hst hst
      have hct : c * w629832 p (w868153 U) (∑ l ∈ Λ, w265864.w158275 η l) < c * t ^ 2 :=
        mul_lt_mul_of_pos_left w332455 hc
      nlinarith
    calc (k : ℝ) * dist (w662844 S n m ε (∑ l ∈ Λ, w265864.w158275 η l) E₁ E₂ s)
          (w662844 S n m ε (w868153 U) E₁ E₂ s) ≤ k * (√c * t) := mul_le_mul_of_nonneg_left hd (NNReal.coe_nonneg k)
      _ = (k * √c) * t := by ring
      _ ≤ max ((k : ℝ) * √c) (A / ((k : ℝ) ^ 2 * c)) * t := mul_le_mul_of_nonneg_right (le_max_left _ _) w846707.le
  ·
    rw [w870783]
    refine le_trans ?_ w800715
    have w860707 : 0 < (k : ℝ) ^ 2 * c := by positivity
    have hC : A / ((k : ℝ) ^ 2 * c) ≤ max ((k : ℝ) * √c) (A / ((k : ℝ) ^ 2 * c)) := le_max_right _ _
    rw [div_le_iff₀ w860707] at hC
    have w039145 := mul_le_mul_of_nonneg_right hC w846707.le
    have hCS := mul_le_mul_of_nonneg_right w039145 hS0
    nlinarith

end w883580.Cone
