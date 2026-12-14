module

public import P.M81167

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w560912.w047084
open w903466
variable {L : Type*} [w694147 L]

private theorem w039507 {M : Type*} [Lattice M] [w919496 M] {a b : M} (h : a ≤ b) : val a ≤ val b :=
  w919496.strict.monotone h

section w554195
variable {L' : Type*} [w694147 L'] (f : L →o L') (w573381 : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)

include w573381 in
private theorem w336322 (S : L) (y : w560912 L) (b : ℝ) :
    val (S ⊓ y.step b) - (if b ≤ 0 then val S else 0) ≤
    val (f S ⊓ f (y.step b)) - if b ≤ 0 then val (f S) else 0 := by
  have := w039507 (le_inf (f.mono inf_le_left) (f.mono inf_le_right) : f (S ⊓ y.step b) ≤ _)
  split_ifs <;> linarith [w573381 S, w573381 (S ⊓ y.step b)]

private theorem w274516 (y : w560912 L) : (v470658 f w573381 ht y).v463997 = y.v463997 := by
  have htop : val (⊤ : L') = val (⊤ : L) := by rw [← ht, w573381]
  rw [← w259590, ← w259590, w881173, w881173]
  simp only [w040377, top_inf_eq, w573381, htop]

private theorem w798419 (x y : w560912 L) (a : ℝ) :
    w530770 (v777704 (x.step a)) y - (if a ≤ 0 then y.v463997 else 0) ≤
    w530770 (v777704 (f (x.step a))) (v470658 f w573381 ht y) - if a ≤ 0 then (v470658 f w573381 ht y).v463997 else 0 := by
  have : w530770 (v777704 (x.step a)) y ≤ w530770 (v777704 (f (x.step a))) (v470658 f w573381 ht y) := by
    rw [w881173, w881173]
    refine integral_mono (w164374 _ _) (w164374 _ _) fun b => ?_
    exact w336322 f w573381 _ y b
  rw [w274516]
  split_ifs <;> linarith

include w573381 in
private theorem w942425 (x : w560912 L) (a b : ℝ) :
    val (f (x.step a) ⊓ f (x.step b)) = val (x.step a ⊓ x.step b) := by
  rcases le_total a b with h | h <;> simp [x.anti h, f.mono (x.anti h), w573381]

theorem w023146 (x y : w560912 L) :
    w530770 x y ≤ w530770 (v470658 f w573381 ht x) (v470658 f w573381 ht y) ∧ w225675 (v470658 f w573381 ht x) = w225675 x := by
  refine ⟨?_, ?_⟩
  · rw [w447700 x y, w447700 (v470658 f w573381 ht x)]
    refine integral_mono (w527455 _ _) (w527455 _ _) fun a => ?_
    exact w798419 f w573381 ht x y a
  · have w547274 : w530770 (v470658 f w573381 ht x) (v470658 f w573381 ht x) = w530770 x x := by
      rw [w447700, w447700 x x]
      simp only [w881173, w040377, w274516, w942425 f w573381 x, w573381]
    simpa [w206583, w603083] using w547274

private theorem w303282 {S : L} {y : w560912 L}
    (h : w530770 (v777704 (f S)) (v470658 f w573381 ht y) ≤ w530770 (v777704 S) y) (b : ℝ) :
    val (S ⊓ y.step b) = val (f S ⊓ f (y.step b)) := by
  rw [w881173, w881173] at h
  have hae := w852331 (w164374 S y)
    (w164374 (f S) (v470658 f w573381 ht y))
    (Eventually.of_forall fun b => w336322 f w573381 S y b) h
  have w047237 : (fun b => val (S ⊓ y.step b)) =ᵐ[volume]
      fun b => val (f S ⊓ (v470658 f w573381 ht y).step b) := by
    filter_upwards [hae] with c hc
    rw [w573381] at hc
    split_ifs at hc <;> linarith
  exact w304750 w047237 (w351559 S y b)
    (w351559 (f S) (v470658 f w573381 ht y) b)

theorem w202104 {x y : w560912 L} (h : w530770 (v470658 f w573381 ht x) (v470658 f w573381 ht y) ≤ w530770 x y) :
    w663959 (v470658 f w573381 ht x) (v470658 f w573381 ht y) = w663959 x y := by
  rw [w447700 x y, w447700 (v470658 f w573381 ht x)] at h
  have hae := w852331 (w527455 x y) (w527455 _ _)
    (Eventually.of_forall fun a => by simpa only [w040377] using w798419 f w573381 ht x y a) h
  have w047237 : (fun a => w530770 (v777704 (x.step a)) y) =ᵐ[volume]
      fun a => w530770 (v777704 ((v470658 f w573381 ht x).step a)) (v470658 f w573381 ht y) := by
    filter_upwards [hae] with a ha
    rw [w274516] at ha
    split_ifs at ha <;> linarith
  refine (w562734 x y fun a b => ?_).symm
  rw [w076839]
  exact (w303282 f w573381 ht (w304750 w047237 (w937969 x y a)
    (w937969 _ _ a)).ge b).symm

variable (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
include hi in
theorem w652631 : range (v470658 f w573381 ht) = {y | ∀ a, y.step a ∈ range f} := by
  refine Set.ext fun y => ⟨fun ⟨x, hx⟩ a => ⟨x.step a, by rw [← hx, w040377]⟩, fun hy => ?_⟩
  choose g hg using hy
  have w107972 : ∀ a, val (g a) = val (y.step a) := fun a => by rw [← hg, w573381]
  have anti : Antitone g := fun a b hab => inf_eq_left.1 <| w919496.w088851 inf_le_left
    (by rw [w107972, ← w573381 (g b ⊓ g a), hi, hg, hg, inf_eq_left.2 (y.anti hab)])
  have w749115 : v296260 L = v296260 L' := by rw [v296260, v296260, ← ht, w573381]
  refine ⟨w560912.v376620 g ⟨anti, fun a => ?_, ?_, ?_, ?_, ?_⟩, w560912.ext (funext hg)⟩
  · refine w919496.w088851 (le_iInf₂ fun b hb => anti hb.le) ?_
    rw [w107972]
    exact ge_of_tendsto (w945007 y a)
      (eventually_nhdsWithin_of_forall fun b hb => w107972 b ▸ w039507 (iInf₂_le b hb))
  · refine w694147.w614521 (w749115 ▸ le_of_tendsto (w389876 y) (.of_forall fun n => ?_))
    exact w107972 (-n) ▸ w039507 (le_iSup g _)
  · have hlim := w694147.w630051 y.anti
    rw [y.bot, w694147.val_bot] at hlim
    exact w694147.w974805 <|
      ge_of_tendsto hlim (.of_forall fun c => w107972 c ▸ w039507 (iInf_le g c))
  · simpa only [w107972] using y.w143785
  · simpa only [w107972, w749115] using y.w394606
end w554195

section w094486
variable {L' : Type*} [w694147 L'] (f : L →o L') (C : ℝ)
  (w573381 : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ C * (val a - val b)) (ht : f ⊤ = ⊤) (hb : f ⊥ = ⊥)

include w573381 in
private theorem w112482 (S T : L) : w919496.rel (f S) (f T) ≤ C * w919496.rel S T := by
  unfold w919496.rel
  linarith [w039507 (le_inf (f.mono inf_le_left) (f.mono inf_le_right) : f (S ⊓ T) ≤ _),
    w573381 S (S ⊓ T) inf_le_left]

private theorem w697321 (x y : w560912 L) {r : ℝ} (hr : 0 ≤ r) :
    w282760 (w134097 f C w573381 ht hb x) (w134097 f C w573381 ht hb y) r ≤ C * w282760 x y r := by
  unfold w282760
  rw [← integral_const_mul]
  exact integral_mono (w560912.w170618 _ _ r hr) ((w560912.w170618 x y r hr).const_mul C)
    fun a => w112482 f C w573381 (x.step a) (y.step (a - r))

theorem w219764 (x y : w560912 L) :
    dist (w134097 f C w573381 ht hb x) (w134097 f C w573381 ht hb y) ≤ √C * dist x y := by
  have hI0 : 0 ≤ ∫ r in Ioi (0:ℝ), (w282760 x y r + w282760 y x r) :=
    setIntegral_nonneg measurableSet_Ioi fun r _ =>
      add_nonneg (integral_nonneg fun _ => w919496.w858848 _ _)
        (integral_nonneg fun _ => w919496.w858848 _ _)
  rw [w299754, w299754, ← Real.sqrt_mul' C (by positivity), mul_left_comm C,
    ← integral_const_mul C]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (setIntegral_mono_on
    ((w119537 _ _).add (w119537 _ _))
    (((w119537 x y).add (w119537 y x)).const_mul C) measurableSet_Ioi
    fun r hr => ?_) zero_le_two)
  linarith [w697321 f C w573381 ht hb x y hr.le, w697321 f C w573381 ht hb y x hr.le]

end w094486

end w357961.w560912.w047084
