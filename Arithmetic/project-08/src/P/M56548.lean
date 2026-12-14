module
public import P.M32373

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388.w265864
open w903466 w080701
variable {p m : ℕ} [Fact p.Prime] {W : w630197 p} {D : v873289 W} {X Y : w131897 → ZMod (p ^ (m + 1))}
  (hE : w369767 (v908891 X Y))
include hE

theorem w819469 {x x' y y' : w583508 W (m + 1)} (hx : ∀ E, w369767 E → x E = x' E) (hy : ∀ E, w369767 E → y E = y' E) :
    w027680 x y X Y = w027680 x' y' X Y ∧ w646496 x y X Y = w646496 x' y' X Y ∧ ∀ s, w910430 x y X Y s = w910430 x' y' X Y s := by
  obtain ⟨hX, hY, -⟩ := w250976.1 hE
  have hS := (w250976.1 (w082672 hE)).1
  refine ⟨?_, ?_, fun s => ?_⟩
  · rw [w027680, w027680, hx X hX, hx Y hY, hy Y hY, hx _ hS]
  · rw [w646496, w646496, hx X hX, hx Y hY, hy Y hY, hx _ hS]
  · rw [w910430, w910430, hx X hX, hx Y hY, hy Y hY, hx _ (w250976.1 (w695525.w089268 hE _)).1]

variable [W.IsDense] (S : w911996 D) {η l : ℝ}

theorem w072178 (h : w080701.w478944 p η l) (hI : w247121 η l ⊆ v383305 p) :
    v090231 p (w592841 p) (w470140 S (w158275 η l) X Y) = v090231 p (w592841 p) (w332852 S (w158275 η l) X Y) ∧
      ∀ s : ZMod p, dist (w926984 p (w592841 p) (w470140 S (w158275 η l) X Y) (v343061 p s)) (w704305 S (w158275 η l) X Y s) ^ 2 ≤
        2 * (η * l) ^ 2 * v489123 η := by
  obtain ⟨L⟩ := w481693 (D := D) h
  have top : ∀ E, w369767 E → S.G (w158275 η l) (m + 1) (m + 1) E = w583508.mul (lo η l).toNNReal (L.G (m + 1)) E :=
    fun E hE => by rw [S.w501587 (w516697 hI) _ le_rfl hE, S.w951578, S.link η l h hI L _ E hE]
  have low : ∀ E, w369767 E → S.G (w158275 η l) (m + 1) m E = w583508.mul (lo η l).toNNReal ((L.G m).up (m + 1)) E :=
    fun E hE => (S.w501587 (w516697 hI) _ m.le_succ hE).trans
      (congrArg _ (S.link η l h hI L m _ (hE.comp (w884073 m.le_succ))))
  obtain ⟨eA, eB, w951878⟩ := w819469 hE top low
  simp only [w470140, w332852, w704305, eA, eB, w951878]
  exact w138567 h L m hE

variable {ξ : w250134 p W.M} (s : ZMod p)

theorem w800233 (h : w080701.w478944 p η l) (hI : w247121 η l ⊆ v383305 p) {t : ℝ} (ht : 0 < t) (w038255 : t ≤ 1) (hη : η ≤ t ^ 2)
    (test : w225675 (v090231 p (w592841 p) (w470140 S (w158275 η l) X Y)) ^ 2 ≤ w530770 (v090231 p (w592841 p) (w470140 S (w158275 η l) X Y)) ξ) :
    (8 * m + 5 - (12 * w225675 ξ + 8) * t) * w025060 p (w158275 η l) (w158275 η l) ≤
      w530770 (ξ.v892529 (v343061 p s)) (w704305 S (w158275 η l) X Y s) := by
  have fib := test.trans (w904492.w628217.w024730 _ _ (v343061 p s))
  rw [w722065 p _ _ (v343061 p s), w865830] at fib
  have w305471 := (w072178 hE S h hI).2 s
  obtain ⟨e₁, e₂⟩ := w455672 h ht w038255 hη
  have key := w031620 fib le_rfl (y := w704305 S (w158275 η l) X Y s)
  rw [w311569 S hE ((w516697 hI).smul _), w904492.w628217.w528274] at key
  have lin := mul_le_mul_of_nonneg_left ((Real.le_sqrt_of_sq_le w305471).trans e₁) (w603083 ξ)
  linarith

theorem w239418 {U : Set ℝ} (hU : IsOpen U) (hI : U ⊆ v383305 p)
    (test : ∀ η l, w080701.w478944 p η l → w247121 η l ⊆ U →
      w225675 (v090231 p (w592841 p) (w470140 S (w158275 η l) X Y)) ^ 2 ≤ w530770 (v090231 p (w592841 p) (w470140 S (w158275 η l) X Y)) ξ) :
    (8 * m + 5) * w025060 p (w868153 U) (w868153 U) ≤ w530770 (ξ.v892529 (v343061 p s)) (w704305 S (w868153 U) X Y s) := by
  have pf := w018765 hU.measurableSet hI
  have one : (1 : ℝ) ≤ 8 * m + 5 := by linarith [m.cast_nonneg (α := ℝ)]
  have w988070 := w603083 ξ
  rw [← w311569 S hE pf s]
  refine w618728 (8 * m + 5 + (12 * w225675 ξ + 8)) fun t ht w038255 => ?_
  obtain ⟨η, Λ, hη, w643579, sub, w305471⟩ := w111322 S.w868376 hU hI (pow_pos ht 2)
  have w591693 : ∀ l ∈ Λ, w727035 p (w158275 η l) := fun l hl => (w516697 ((sub l hl).trans hI)).smul _
  refine ⟨w704305 S (∑ l ∈ Λ, w158275 η l) X Y s, ?_, ?_⟩
  · refine le_trans (b := (8 * m + 5) * t) (abs_le_of_sq_le_sq' ?_ (by positivity)).2
      (mul_le_mul_of_nonneg_right (by linarith) ht.le)
    rw [dist_comm, w444880 S hE pf (w727035.v078602 w591693), mul_pow]
    exact mul_le_mul (le_self_pow₀ one two_ne_zero) w305471.le
      (MeasureTheory.integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
  · have sum := (Finset.sum_le_sum fun l hl => w800233 hE S s (w643579.par l hl) ((sub l hl).trans hI) ht w038255 hη.le
      (test η l (w643579.par l hl) (sub l hl))).trans (w433627 S hE w591693 s _)
    rw [← Finset.mul_sum, ← w544810 w643579 fun l hl => (sub l hl).trans hI] at sum
    rw [w311569 S hE (w727035.v078602 w591693), ← mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (MeasureTheory.integral_nonneg fun _ => by positivity)) sum
    have : 0 ≤ (12 * w225675 ξ + 8) * t := by positivity
    nlinarith [mul_le_mul_of_nonneg_left one this, mul_nonneg (sq_nonneg (8 * m + 5 : ℝ)) ht.le]

end w357961.w560388.w265864
