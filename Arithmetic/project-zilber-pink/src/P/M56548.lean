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

theorem w819469 {x x' y y' : w583508 W (m + 1)} (hx : ∀ E, w369767 E → x E = x' E)
    (hy : ∀ E, w369767 E → y E = y' E) : w027680 x y X Y = w027680 x' y' X Y ∧
      w646496 x y X Y = w646496 x' y' X Y ∧ ∀ s, w910430 x y X Y s = w910430 x' y' X Y s := by
  obtain ⟨hX, hY, -⟩ := w250976.1 hE
  simp [w027680, w646496, w910430, hx X hX, hx Y hY, hx _ (w250976.1 (w082672 hE)).1, hy Y hY,
    fun c => hx _ (w250976.1 (w695525.w089268 hE c)).1]

variable [W.IsDense] (S : w911996 D) {η l : ℝ}

theorem w072178 (h : w080701.w478944 p η l) (hI : w247121 η l ⊆ v383305 p) :
    v090231 p (w592841 p) (w470140 S (w158275 η l) X Y) = v090231 p (w592841 p) (w332852 S (w158275 η l) X Y) ∧
      ∀ s : ZMod p, dist (w926984 p (w592841 p) (w470140 S (w158275 η l) X Y) (v343061 p s))
        (w704305 S (w158275 η l) X Y s) ^ 2 ≤ 2 * (η * l) ^ 2 * v489123 η := by
  obtain ⟨L⟩ := w481693 (D := D) h
  have G := fun j (hj : j ≤ m + 1) E (w745764 : w369767 E) =>
    (S.w501587 (w516697 hI) (lo η l).toNNReal hj w745764).trans
    (congrArg _ (S.link η l h hI L j _ (w745764.comp (w884073 hj))))
  obtain ⟨a, b, c⟩ := w819469 hE (fun E w745764 => (G _ le_rfl E w745764).trans (by
    rw [show v040221 p (m + 1) ∘ E = E from funext fun _ => w517652 _])) (G m m.le_succ)
  simpa only [w470140, w332852, w704305, a, b, c] using w138567 h L m hE

variable {ξ : w250134 p W.M} (s : ZMod p)

theorem w800233 (h : w080701.w478944 p η l) (hI : w247121 η l ⊆ v383305 p) {t : ℝ} (ht : 0 < t)
    (w038255 : t ≤ 1) (hη : η ≤ t ^ 2) (test : w225675 (v090231 p (w592841 p) (w470140 S (w158275 η l) X Y)) ^ 2 ≤
      w530770 (v090231 p (w592841 p) (w470140 S (w158275 η l) X Y)) ξ) :
    (8 * m + 5 - (12 * w225675 ξ + 8) * t) * w025060 p (w158275 η l) (w158275 η l) ≤
      w530770 (ξ.v892529 (v343061 p s)) (w704305 S (w158275 η l) X Y s) := by
  have n := (w072178 hE S h hI).2 s
  have e := w455672 h ht w038255 hη
  have k := w031620 (u := ξ.v892529 (v343061 p s)) (by
    rw [← w865830, w904492.w628217.w528274]; exact test.trans (w904492.w628217.w024730 _ _ _))
    ((le_abs_self _).trans (Real.abs_le_sqrt n))
  rw [w904492.w628217.w528274, w311569 S hE ((w516697 hI).smul _), Real.sq_sqrt ((sq_nonneg _).trans n)] at k
  nlinarith [mul_le_mul_of_nonneg_left e.1 (w603083 ξ), e.2]

theorem w239418 {U : Set ℝ} (hU : IsOpen U) (hI : U ⊆ v383305 p)
    (test : ∀ η l, w080701.w478944 p η l → w247121 η l ⊆ U → w225675 (v090231 p (w592841 p)
      (w470140 S (w158275 η l) X Y)) ^ 2 ≤ w530770 (v090231 p (w592841 p) (w470140 S (w158275 η l) X Y)) ξ) :
    (8 * m + 5) * w025060 p (w868153 U) (w868153 U) ≤ w530770 (ξ.v892529 (v343061 p s)) (w704305 S (w868153 U) X Y s) := by
  have w605533 := w018765 hU.measurableSet hI
  have hm : (1 : ℝ) ≤ 8 * m + 5 := by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
  have c1 : 1 ≤ 12 * w225675 ξ + 8 := by linarith [w603083 ξ]
  rw [← w311569 S hE w605533 s]
  refine w618728 (12 * w225675 ξ + 8) fun t ht w038255 => ?_
  obtain ⟨η, Λ, e, hΛ, hW, hd⟩ := w111322 S.w868376 hU hI (ε := t ^ 2 / (8 * m + 5)) (by positivity)
  have hI' := fun l hl => (hW l hl).trans hI
  have pf : ∀ l ∈ Λ, w727035 p (w158275 η l) := fun l hl => (w516697 (hI' l hl)).smul _
  refine ⟨w704305 S (∑ l ∈ Λ, w158275 η l) X Y s,
    (lt_of_pow_lt_pow_left₀ 2 ht.le ?_).le.trans (le_mul_of_one_le_left ht.le c1), ?_⟩
  · rw [dist_comm, w444880 S hE w605533 (w727035.v078602 pf) s]
    exact (mul_lt_mul_of_pos_left hd (by positivity)).trans_eq (by field_simp)
  · rw [w311569 S hE (w727035.v078602 pf), w544810 hΛ hI']
    have sum := (Finset.sum_le_sum fun l hl => w800233 hE S s (hΛ.par l hl) (hI' l hl) ht w038255
      (e.le.trans (div_le_self (sq_nonneg t) hm)) (test η l (hΛ.par l hl) (hW l hl))).trans
      (w433627 S hE pf s _)
    rw [← Finset.mul_sum] at sum
    have P0 : 0 ≤ ∑ l ∈ Λ, w025060 p (w158275 η l) (w158275 η l) :=
      Finset.sum_nonneg fun l _ => MeasureTheory.integral_nonneg fun _ => by positivity
    nlinarith [mul_nonneg (mul_nonneg (zero_le_one.trans c1) ht.le) P0]

end w357961.w560388.w265864
