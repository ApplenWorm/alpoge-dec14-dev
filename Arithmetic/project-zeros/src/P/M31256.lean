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

theorem w772621 (𝔟 : w904492.w657597 M) (h : 𝔟.w015542) : 0 ≤ 𝔟.v201174 := 𝔟.w609642

theorem w523666 (c : w904492.w569116 M) : 0 ≤ c.v201174 := c.w609642

theorem w253190 : w904492.w327685 (0 : M.F) 0 := w904492.w327685.v665726

variable [Infinite K] (hM : M.v296260 = 1) {k : ℕ} {c : Fin k → K} (hc : Function.Injective c)
  (U : Fin k → M.Sub Unit)

theorem w416022 (D : w904492.v999155 M k) : D.w943908 (D.h hM) = (D.h hM).w545985 (D.h hM) ∧ ∀ p ≠ 0,
    w904492.w327685 ((D.h hM).v892529 p) D.w492462 ∧ ((D.h hM).v892529 p).v463997 = ∑ v, (D.z v).v463997 ∧
      w225675 ((D.h hM).v892529 p) ^ 2 = (D.h hM).w545985 (D.h hM) :=
  ⟨D.w264937, fun _ hp => ⟨D.w093978 hp, D.w818702 hp, (D.v565840.w439138 hp).symm⟩⟩

abbrev v539520 : w904492.w569116 M := (w609962 c hc U).h hM

theorem w636762 (s : K) : ((v539520 hM hc U).v892529 (s, 1)).v463997 = ∑ v, val (U v) := by
  exact ((w416022 hM (w609962 c hc U)).2 _ (w420380 s)).2.1.trans
    (by simp [w609962, w560912.w489059])

theorem w427783 (s : K) :
    w225675 ((v539520 hM hc U).v892529 (s, 1)) ^ 2 = (v539520 hM hc U).w545985 (v539520 hM hc U) :=
  ((w416022 hM _).2 _ (w420380 s)).2.2

theorem w368312 (s : K) : ((v539520 hM hc U).v892529 (s, 1)).step 0 = ⊤ := by
  let E := w609962 c hc fun _ => (⊥ : M.Sub Unit)
  let E₀ := w609962 (c ∘ Fin.castLE k.zero_le) (hc.comp (Fin.castLE_injective _))
    fun _ => (⊥ : M.Sub Unit)
  have zero : E.v565840.v892529 (s, 1) = 0 := by
    have := w904492.w519466 E₀ E (Fin.castLEEmb k.zero_le) 0 (fun v => v.elim0) (fun v => v.elim0)
      (fun _ _ => w560912.w390320) (s, 1) 1 one_ne_zero
    simpa [w904492.w867930 E₀ _ (w420380 s)] using this
  have le : (E.v565840.v892529 (s, 1)).step 0 ≤ ((v539520 hM hc U).v892529 (s, 1)).step 0 :=
    w904492.w657597.v422210 (w904492.w471612 E (w609962 c hc U) rfl (fun v a => by
      simp only [E, w609962, w560912.w340612]; split_ifs <;> simp) 0) (s, 1)
  rw [zero, w560912.w767154] at le
  exact top_le_iff.1 (by simpa using le)

theorem w566821 (s : K) {a : ℝ} (ha : (k : ℝ) < a) :
    ((v539520 hM hc U).v892529 (s, 1)).step a = ⊥ := by
  have hI := (w609962 c hc U).w093978 (w420380 s)
  have hR : (w609962 c hc U).w492462 = k := by simp [w904492.v999155.w492462, w609962]
  rw [hR] at hI
  have hk : (k : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  rw [hI.1 a]
  exact eq_bot_iff.2 ((w560912.anti _ (by exact_mod_cast hk)).trans hI.2.2.le)

theorem w513293 (s : K) : w225675 ((v539520 hM hc U).v892529 (s, 1)) ^ 2 + (v539520 hM hc U).v201174 ≤
    ∑ v, w530770 (w560912.v777704 (U v)) ((v539520 hM hc U).v892529 (c v, 1)) := by
  have w795580 : (v539520 hM hc U).w545985 (v539520 hM hc U) = ∑ v, (v539520 hM hc U).w625229
      (w904492.w004295 (c v : OnePoint K)) (w560912.v777704 (U v)) 1 - (v539520 hM hc U).v201174 :=
    (w609962 c hc U).w264937.symm
  have node : ∀ v, (v539520 hM hc U).w625229 (w904492.w004295 (c v : OnePoint K)) (w560912.v777704 (U v)) 1 ≤
      w530770 (w560912.v777704 (U v)) ((v539520 hM hc U).v892529 (c v, 1)) := fun v => by
    simpa [w555958] using
      (w904492.w072233 (w734484 (c v)) (v539520 hM hc U) _ 1 (w211319 (U v))).2
  linarith [w427783 hM hc U s,
    Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => node v]

theorem w476408 (v : Fin k) (s : K) :
    dist ((v539520 hM hc U).v892529 (s, 1)) ((v539520 hM hc (Function.update U v ⊥)).v892529 (s, 1)) ≤ 1 := by
  refine (w904492.w477901 (w609962 c hc U) (w609962 c hc (Function.update U v ⊥)) rfl _
    (w420380 s)).trans ?_
  rw [Finset.sum_eq_single v (fun w _ hw => by simp [w609962, Function.update_of_ne hw])
    (by simp)]
  simp only [w609962, Function.update_self]
  have sq : dist (w560912.v777704 (U v)) (w560912.v777704 ⊥) ^ 2 ≤ 1 := by
    rw [v758105, w560912.w626534, w560912.w626534, w560912.w229852, inf_bot_eq, w694147.val_bot, ← hM]
    have w573381 : val (U v) ≤ M.v296260 := w560912.w021539 (U v)
    linarith
  nlinarith [dist_nonneg (x := w560912.v777704 (U v)) (y := w560912.v777704 ⊥)]

theorem w816349 {k : ℕ} {c : Fin (k + 1) → K} (hc : Function.Injective c)
    (U : Fin (k + 1) → M.Sub Unit) (v : Fin (k + 1)) (s : K) :
    (v539520 hM hc (Function.update U v ⊥)).v892529 (s, 1) =
      (v539520 hM (hc.comp v.succAbove_right_injective) (U ∘ v.succAbove)).v892529 (s, 1) := by
  have := w904492.w519466 (w609962 _ (hc.comp v.succAbove_right_injective) (U ∘ v.succAbove))
    (w609962 c hc (Function.update U v ⊥)) v.succAboveEmb 0 (fun _ => ⟨1, by simp [w609962]⟩)
    (fun w => by simp [w609962]) (fun w hw => ?_)
    (s, 1) 1 one_ne_zero
  · simpa using this
  · obtain rfl : w = v := by_contra fun h => hw (Fin.exists_succAbove_eq h)
    simp [w609962, w560912.w390320]

theorem w757304 {c' : Fin k → K} (hc' : Function.Injective c') (U' : Fin k → M.Sub Unit)
    (v : Fin k) (h : ∀ w ≠ v, c w = c' w ∧ U w = U' w) (s : K) :
    dist ((v539520 hM hc U).v892529 (s, 1)) ((v539520 hM hc' U').v892529 (s, 1)) ≤ 2 := by
  cases k with
  | zero => exact v.elim0
  | succ n =>
    have w118672 : (v539520 hM hc (Function.update U v ⊥)).v892529 (s, 1) =
        (v539520 hM hc' (Function.update U' v ⊥)).v892529 (s, 1) := by
      rw [w816349, w816349]
      congr 2 <;> funext w
      exacts [(h _ (v.succAbove_ne w)).1, (h _ (v.succAbove_ne w)).2]
    have w278090 : dist ((v539520 hM hc (Function.update U v ⊥)).v892529 (s, 1)) ((v539520 hM hc' U').v892529 (s, 1))
        ≤ 1 := by
      rw [w118672, dist_comm]
      exact w476408 hM hc' U' v s
    exact (dist_triangle _ _ _).trans (by linarith [w476408 hM hc U v s])

end w357961.w080701.w936444
