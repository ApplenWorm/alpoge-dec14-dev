module

public import P.M81167

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w560912.w047084
open w903466
variable {L : Type*} [w694147 L]

section w554195
variable {L' : Type*} [w694147 L'] (f : L →o L') (w573381 : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)

include w573381 in
private theorem w103737 (S T : L) : val (S ⊓ T) ≤ val (f S ⊓ f T) :=
  (w573381 _).ge.trans (w472769 (f.mono.map_inf_le S T))

include w573381 in
private theorem w336322 (S : L) (y : w560912 L) (b : ℝ) : val (S ⊓ y.step b) - (if b ≤ 0 then val S else 0) ≤
    val (f S ⊓ f (y.step b)) - if b ≤ 0 then val (f S) else 0 := by
  rw [w573381 S]
  exact sub_le_sub_right (w103737 f w573381 _ _) _

private theorem w466033 (S : L) (y : w560912 L) : w530770 (v777704 S) y ≤ w530770 (v777704 (f S)) (v470658 f w573381 ht y) := by
  rw [w881173, w881173]
  exact integral_mono (w164374 _ _) (w164374 _ _) (w336322 f w573381 S y)

private theorem w798419 (x y : w560912 L) (a : ℝ) : w530770 (v777704 (x.step a)) y - (if a ≤ 0 then y.v463997 else 0) ≤
    w530770 (v777704 (f (x.step a))) (v470658 f w573381 ht y) - if a ≤ 0 then (v470658 f w573381 ht y).v463997 else 0 := by
  rw [w274516]
  exact sub_le_sub_right (w466033 f w573381 ht _ y) _

theorem w023146 (x y : w560912 L) :
    w530770 x y ≤ w530770 (v470658 f w573381 ht x) (v470658 f w573381 ht y) ∧ w225675 (v470658 f w573381 ht x) = w225675 x := by
  refine ⟨?_, (sq_eq_sq₀ (w603083 _) (w603083 _)).1 (by rw [w748461, w748461, w311355])⟩
  rw [w447700, w447700]
  exact integral_mono (w527455 _ _) (w527455 _ _) (w798419 f w573381 ht x y)

private theorem w303282 {S : L} {y : w560912 L} (h : w530770 (v777704 (f S)) (v470658 f w573381 ht y) ≤ w530770 (v777704 S) y) (b : ℝ) :
    val (S ⊓ y.step b) = val (f S ⊓ f (y.step b)) := by
  rw [w881173, w881173] at h
  have ae := w852331 (w164374 S y) (w164374 (f S) (v470658 f w573381 ht y))
    (.of_forall (w336322 f w573381 S y)) h
  refine w304750 (ae.mono fun c hc => ?_) (w351559 S y b)
    (w351559 (f S) (v470658 f w573381 ht y) b)
  simpa only [w573381 S, sub_left_inj] using hc

theorem w202104 {x y : w560912 L} (h : w530770 (v470658 f w573381 ht x) (v470658 f w573381 ht y) ≤ w530770 x y) :
    w663959 (v470658 f w573381 ht x) (v470658 f w573381 ht y) = w663959 x y := by
  rw [w447700, w447700] at h
  have ae := w852331 (w527455 x y) (w527455 (v470658 f w573381 ht x) (v470658 f w573381 ht y))
    (.of_forall (w798419 f w573381 ht x y)) h
  refine w562734 _ _ fun a b => ?_
  rw [w076839]
  refine w303282 f w573381 ht (w304750 (ae.mono fun c hc => ?_) (w937969 x y a)
    (w937969 (v470658 f w573381 ht x) (v470658 f w573381 ht y) a)).ge b
  simpa only [w274516, sub_left_inj] using hc

variable (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
include w573381 hi in
private theorem w425940 {a b : L} (h : f a ≤ f b) : a ≤ b :=
  w919496.w427529 (by rw [w919496.rel, ← w573381, ← w573381 (a ⊓ b), hi, inf_eq_left.2 h, sub_self])

include hi in
theorem w652631 : range (v470658 f w573381 ht) = {y | ∀ a, y.step a ∈ range f} := by
  refine Subset.antisymm (by rintro _ ⟨x, rfl⟩ a; exact ⟨_, rfl⟩) fun y hy => ?_
  choose s hs using hy
  have inj : Function.Injective f := fun a b e => (w425940 f w573381 hi e.le).antisymm (w425940 f w573381 hi e.ge)
  have anti : Antitone s := fun a b hab => w425940 f w573381 hi (by rw [hs, hs]; exact y.anti hab)
  have w994276 : ∀ A B : L, B ≤ A → val (f A) - val (f B) ≤ 1 * (val A - val B) :=
    fun A B _ => by rw [w573381, w573381, one_mul]
  have w883994 : ∀ a, val (s a) = val (y.step a) := fun a => by rw [← hs, w573381]
  have w948958 : v296260 L = v296260 L' := by rw [v296260, v296260, ← w573381, ht]
  refine ⟨⟨s, anti, fun a => inj ?_, inj ?_, inj ?_, ?_, ?_⟩, w560912.ext (funext hs)⟩
  · have : Nonempty (Iio a) := ⟨⟨a - 1, by simp⟩⟩
    have dir : Directed (· ≥ ·) fun b : Iio a => s b := (anti.comp_monotone (Subtype.mono_coe _)).directed_ge
    rw [hs, y.left, iInf_subtype', iInf_subtype', w694147.w195941 f.mono w994276 dir]
    simp only [hs]
  · rw [w694147.w285800 f.mono w994276 anti.directed_le, ht]
    simpa only [hs] using y.top
  · rw [w694147.w195941 f.mono w994276 anti.directed_ge, w309117 f w573381]
    simpa only [hs] using y.bot
  · simpa only [w883994] using y.w143785
  · simpa only [w883994, w948958] using y.w394606
end w554195

section w094486
variable {L' : Type*} [w694147 L'] (f : L →o L') (C : ℝ)
  (w573381 : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ C * (val a - val b)) (ht : f ⊤ = ⊤) (hb : f ⊥ = ⊥)

private theorem w697321 (x y : w560912 L) {r : ℝ} (hr : 0 ≤ r) :
    w282760 (w134097 f C w573381 ht hb x) (w134097 f C w573381 ht hb y) r ≤ C * w282760 x y r := by
  rw [w282760, w282760, ← integral_const_mul]
  refine integral_mono (w170618 _ _ r hr) ((w170618 x y r hr).const_mul C) fun a => ?_
  exact (sub_le_sub_left (w472769 (f.mono.map_inf_le _ _)) _).trans (w573381 _ _ inf_le_left)

theorem w219764 (x y : w560912 L) : dist (w134097 f C w573381 ht hb x) (w134097 f C w573381 ht hb y) ≤ √C * dist x y := by
  have pos : 0 ≤ 2 * ∫ r in Ioi (0 : ℝ), (w282760 x y r + w282760 y x r) :=
    mul_nonneg zero_le_two (integral_nonneg fun r => add_nonneg
      (integral_nonneg fun _ => w919496.w858848 _ _) (integral_nonneg fun _ => w919496.w858848 _ _))
  rw [w299754, w299754, ← Real.sqrt_mul' _ pos, mul_left_comm, ← integral_const_mul C]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  refine setIntegral_mono_on ((w119537 _ _).add (w119537 _ _))
    (((w119537 x y).add (w119537 y x)).const_mul C) measurableSet_Ioi fun r hr => ?_
  rw [mul_add]
  exact add_le_add (w697321 f C w573381 ht hb x y (le_of_lt hr)) (w697321 f C w573381 ht hb y x (le_of_lt hr))

end w094486

end w357961.w560912.w047084
