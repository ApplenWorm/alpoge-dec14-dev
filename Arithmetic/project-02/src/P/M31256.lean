module

public import P.M24947
public import P.M09622

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w936444
open w903466

variable {K : Type} [Field K] {M : w322504.{0} K}

theorem w420380 (s : K) : ((s, 1) : K × K) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)

theorem w772621 (𝔟 : w904492.w657597 M) (h : 𝔟.w015542) : 0 ≤ 𝔟.v201174 := by
  refine le_ciSup_of_le h 0 ?_
  have top : w322504.w553964 (⊤ : M.Sub (Fin 0)) = 0 := by simp [w322504.w038050]
  have := w322504.w367611.monotone (le_top : 𝔟.b 0 ≤ ⊤)
  simp only [Nat.cast_zero, zero_mul]
  linarith

theorem w523666 (c : w904492.w569116 M) : 0 ≤ c.v201174 := integral_nonneg fun a => w772621 _ (c.deg a)

theorem w253190 : w904492.w327685 (0 : M.F) 0 := by
  refine ⟨fun a => ?_, w560912.w747297 (by norm_num), w560912.w185575 (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [← Int.ceil_nonpos (a := a)]; norm_cast
  simp only [w560912.w767154, h₀]

variable [Infinite K] (hM : M.v296260 = 1) {k : ℕ} {c : Fin k → K} (hc : Function.Injective c) (U : Fin k → M.Sub Unit)

theorem w416022 (D : w904492.v999155 M k) : D.w943908 (D.h hM) = (D.h hM).w545985 (D.h hM) ∧ ∀ p ≠ 0,
    w904492.w327685 ((D.h hM).v892529 p) D.w492462 ∧ ((D.h hM).v892529 p).v463997 = ∑ v, (D.z v).v463997 ∧
      w225675 ((D.h hM).v892529 p) ^ 2 = (D.h hM).w545985 (D.h hM) :=
  ⟨D.w264937, fun _ hp => ⟨D.w093978 hp, D.w818702 hp, (D.v565840.w439138 hp).symm⟩⟩

abbrev v539520 : w904492.w569116 M := (w609962 c hc U).h hM

theorem w636762 (s : K) : ((v539520 hM hc U).v892529 (s, 1)).v463997 = ∑ v, val (U v) := by
  refine (((w416022 hM (w609962 c hc U)).2 _ (w420380 s)).2.1).trans ?_
  exact Finset.sum_congr rfl fun v _ => w560912.w489059 (U v)

theorem w427783 (s : K) : w225675 ((v539520 hM hc U).v892529 (s, 1)) ^ 2 = (v539520 hM hc U).w545985 (v539520 hM hc U) :=
  ((w416022 hM (w609962 c hc U)).2 _ (w420380 s)).2.2

theorem w368312 (s : K) : ((v539520 hM hc U).v892529 (s, 1)).step 0 = ⊤ := by
  let D₀ : w904492.v999155 M k := { w609962 c hc U with z := fun _ => 0, R := fun _ => 0, int := fun _ => w253190 }
  have top : ((D₀.h hM).v892529 (s, 1)).step (-(D₀.w492462 : ℝ)) = ⊤ :=
    ((w416022 hM D₀).2 _ (w420380 s)).1.2.1
  have w492462 : D₀.w492462 = 0 := Finset.sum_const_zero
  rw [w492462, Nat.cast_zero, neg_zero] at top
  rw [eq_top_iff, ← top]
  refine w904492.w657597.v422210 (w904492.w471612 D₀ (w609962 c hc U) rfl (fun v a => ?_) 0) _
  change (0 : M.F).step a ≤ (w560912.v777704 (U v)).step a
  rw [w560912.w767154, w560912.w340612]
  split_ifs <;> simp

theorem w566821 (s : K) {a : ℝ} (ha : (k : ℝ) < a) : ((v539520 hM hc U).v892529 (s, 1)).step a = ⊥ := by
  have w501155 : w904492.w327685 ((v539520 hM hc U).v892529 (s, 1)) (w609962 c hc U).w492462 :=
    ((w416022 hM (w609962 c hc U)).2 _ (w420380 s)).1
  have w492462 : (w609962 c hc U).w492462 = k := by simp [w904492.v999155.w492462, w609962]
  rw [w492462] at w501155
  rw [w501155.1, eq_bot_iff, ← w501155.2.2]
  refine w560912.anti _ ?_
  have : (k : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  exact_mod_cast this

theorem w513293 (s : K) : w225675 ((v539520 hM hc U).v892529 (s, 1)) ^ 2 + (v539520 hM hc U).v201174 ≤
    ∑ v, w530770 (w560912.v777704 (U v)) ((v539520 hM hc U).v892529 (c v, 1)) := by
  have deg : (w609962 c hc U).w943908 (v539520 hM hc U) = (v539520 hM hc U).w545985 (v539520 hM hc U) :=
    (w416022 hM (w609962 c hc U)).1
  rw [w427783, ← deg, w904492.v999155.w943908, sub_add_cancel]
  refine Finset.sum_le_sum fun v _ => ?_
  simpa [w609962, w555958] using
    (w904492.w072233 (w734484 (c v)) (v539520 hM hc U) (w560912.v777704 (U v)) 1 (w211319 (U v))).2

theorem w476408 (v : Fin k) (s : K) :
    dist ((v539520 hM hc U).v892529 (s, 1)) ((v539520 hM hc (Function.update U v ⊥)).v892529 (s, 1)) ≤ 1 := by
  refine (w904492.w477901 (w609962 c hc U) (w609962 c hc (Function.update U v ⊥)) rfl _ (w420380 s)).trans ?_
  rw [Finset.sum_eq_single v (fun w _ hw => by simp [w609962, Function.update_of_ne hw]) (by simp)]
  simpa [w609962, w560912.w390320, w225675] using w345654 (L := M.Sub Unit) hM (U v)

theorem w816349 {k : ℕ} {c : Fin (k + 1) → K} (hc : Function.Injective c) (U : Fin (k + 1) → M.Sub Unit)
    (v : Fin (k + 1)) (s : K) : (v539520 hM hc (Function.update U v ⊥)).v892529 (s, 1) =
      (v539520 hM (hc.comp v.succAbove_right_injective) (U ∘ v.succAbove)).v892529 (s, 1) := by
  have := w904492.w519466 (w609962 _ (hc.comp v.succAbove_right_injective) (U ∘ v.succAbove))
    (w609962 c hc (Function.update U v ⊥)) v.succAboveEmb 0 (fun w => ⟨1, (one_smul _ _).symm⟩)
    (fun w => by simp [w609962]) (fun w hw => ?_) (s, 1) 1 one_ne_zero
  · simpa using this
  · obtain rfl : w = v := by simpa using hw
    simp [w609962, w560912.w390320]

theorem w757304 {c' : Fin k → K} (hc' : Function.Injective c') (U' : Fin k → M.Sub Unit) (v : Fin k)
    (h : ∀ w ≠ v, c w = c' w ∧ U w = U' w) (s : K) :
    dist ((v539520 hM hc U).v892529 (s, 1)) ((v539520 hM hc' U').v892529 (s, 1)) ≤ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := v.pos; omega⟩
  have h₁ := w476408 hM hc U v s
  have h₂ := w476408 hM hc' U' v s
  have w382967 : c' ∘ v.succAbove = c ∘ v.succAbove := funext fun w => (h _ (v.succAbove_ne w)).1.symm
  have w094317 : U' ∘ v.succAbove = U ∘ v.succAbove := funext fun w => (h _ (v.succAbove_ne w)).2.symm
  rw [w816349] at h₁ h₂
  simp only [w382967, w094317] at h₂
  linarith [dist_triangle_right ((v539520 hM hc U).v892529 (s, 1)) ((v539520 hM hc' U').v892529 (s, 1))
    ((v539520 hM (hc.comp v.succAbove_right_injective) (U ∘ v.succAbove)).v892529 (s, 1))]

end w357961.w080701.w936444
