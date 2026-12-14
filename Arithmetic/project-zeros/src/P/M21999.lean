module
public import P.M89238
import P.M36620

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560 w081155
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {K : Type} [Field K] {M : w322504.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem w694990 {N : Type} [w855532 N] [DecidableEq N] (F : w142571 N → M.F) (s : w911996 N ρ κ) :
    w445076 F s = w083718 s.v (fun i => F (s.x i)) s.β := by
  have e : Fintype.ofFinite ρ = ‹Fintype ρ› := Subsingleton.elim _ _
  unfold w445076
  rw [dif_pos (Finite.of_fintype ρ), e]
  rfl

private theorem w872269 (U : M.Sub Unit) : v747052.Sub.v345744 (fun _ : Unit => (1 : K)) U = U :=
  Subtype.ext <| Submodule.ext fun x => by
    rw [v747052.Sub.w972515]
    refine ⟨fun ⟨w, hw, e⟩ => ?_, fun h => ⟨x (), h, funext fun _ => (one_smul _ _).symm⟩⟩
    rw [e]; simpa using hw

section
variable [DecidableEq ρ] {v : Matrix ρ κ ℤ} (hm : M.v296260 = 1) (w573381 : w803745 v)
include hm w573381
theorem w356496 (y : κ → M.F) (β : κ → ℝ) : Integrable (w704412 v y β) := by
  rw [w619263 hm w573381]; exact w560912.w038903 _
theorem w754730 (y : κ → M.F) (β : κ → ℝ) : w083718 v y β = w083718 v (fun i => (y i).v933416 (β i)) 0 := by
  simp only [w083718, w704412, w560912.w328518, Pi.zero_apply, sub_zero]
theorem w292165 (y y' : κ → M.F) (β : κ → ℝ) : |w083718 v y β - w083718 v y' β| ≤ ∑ i, dist (y i) (y' i) := by
  have key : ∀ z z' : κ → M.F, w083718 v z 0 - w083718 v z' 0 ≤ ∑ i, dist (z i) (z' i) := fun z z' => by
    have int := fun i (_ : i ∈ Finset.univ) => w560912.w685910 (z i) (z' i)
    rw [w083718, w083718, ← integral_sub (w356496 hm w573381 z 0) (w356496 hm w573381 z' 0)]
    calc _ ≤ ∫ b, ∑ i, w919496.rel ((z i).step b) ((z' i).step b) :=
          integral_mono ((w356496 hm w573381 z 0).sub (w356496 hm w573381 z' 0))
            (integrable_finsetSum _ int) fun b => by
              simpa [w704412] using
                w665935 v (fun i => (z i).step b) fun i => (z' i).step b
      _ = ∑ i, ∫ b, w919496.rel ((z i).step b) ((z' i).step b) := integral_finsetSum _ int
      _ ≤ _ := Finset.sum_le_sum fun i _ =>
          w560912.w756970 (w322504.w948958.trans hm) (z i) (z' i)
  have h := fun y y' : κ → M.F => key (fun i => (y i).v933416 (β i)) fun i => (y' i).v933416 (β i)
  simp only [w560912.w600814, ← w754730 hm w573381] at h
  exact abs_sub_le_iff.2 ⟨h y y', by simpa only [dist_comm] using h y' y⟩
theorem w564987 (ξ : ℝ≥0) (y : κ → M.F) (β : κ → ℝ) :
    w083718 v (fun i => ξ • y i) (fun i => ξ * β i) = ξ * w083718 v y β := by
  rw [w076941 hm w573381, w076941 hm w573381, w509397, w560912.w064075]
theorem w671240 (y : κ → M.F) : ConvexOn ℝ Set.univ (w083718 v y) := by
  refine ⟨convex_univ, fun β _ β' _ s t hs ht hst => ?_⟩
  rcases hs.eq_or_lt with rfl | hs
  · simp_all
  rcases ht.eq_or_lt with rfl | ht
  · simp_all
  lift s to ℝ≥0 using hs.le
  lift t to ℝ≥0 using ht.le
  have := w560912.w661957
    (w337123 w573381 y β β' (by exact_mod_cast hs.ne') (by exact_mod_cast ht.ne') hst)
  rwa [w560912.w115079, w560912.w064075, w560912.w064075, ← w076941 hm w573381, ← w076941 hm w573381,
    ← w076941 hm w573381] at this
end

theorem w636193 (hm : M.v296260 = 1) (y y' : M.F) (ϑ : ℝ) :
    w083718 (fun (_ : Unit) (_ : Bool) => 1) (fun b => if b then y' else y) (fun b => if b then ϑ else 0) =
      ∫ p, max p.1 (p.2 + ϑ) ∂w560912.w663959 y y' := by
  have w573381 : w803745 (ρ := Unit) (κ := Bool) fun _ _ => 1 := fun _ => ⟨true, fun _ => by simp⟩
  set J := w830773 w573381 (fun b => if b then y' else y) fun b => if b then ϑ else 0
  have hw : ∀ b, J.step b = y.step b ⊔ y'.step (b - ϑ) := fun b => by
    refine (w051043 w573381 _ _ b).trans ?_
    simp [w104239, iSup_bool_eq, w872269, sup_comm]
  have hmax : Measurable fun p : ℝ × ℝ => max p.1 (p.2 + ϑ) := by fun_prop
  have hl : J.v008408 = (w560912.w663959 y y').map fun p => max p.1 (p.2 + ϑ) := w560912.w556583 J fun a => by
    have e : (fun p : ℝ × ℝ => max p.1 (p.2 + ϑ)) ⁻¹' Set.Ici a =
        Set.Ici a ×ˢ Set.univ ∪ Set.univ ×ˢ Set.Ici (a - ϑ) := by
      ext p; simp [le_max_iff]
    have u := measureReal_union_add_inter (μ := w560912.w663959 y y') (s := Set.Ici a ×ˢ Set.univ)
      (t := Set.univ ×ˢ Set.Ici (a - ϑ)) (MeasurableSet.univ.prod measurableSet_Ici)
    rw [Set.prod_inter_prod, Set.inter_univ, Set.univ_inter, w560912.w076839, w560912.w229428,
      w560912.w509481] at u
    rw [map_measureReal_apply hmax measurableSet_Ici, e, hw]
    linarith [w919496.w391512 (y.step a) (y'.step (a - ϑ))]
  rw [w076941 hm w573381, w560912.v463997, hl]
  exact integral_map hmax.aemeasurable measurable_id.aestronglyMeasurable
theorem w933597 [DecidableEq ρ] (hm : M.v296260 = 1) (y : ρ → M.F) (β : ρ → ℝ) :
    w083718 (1 : Matrix ρ ρ ℤ) y β = ∑ j, ((y j).v463997 + β j) := by
  have e : ∀ j, (y j).v463997 + β j = ∫ b, (val (((y j).v933416 (β j)).step b) -
      if b < 0 then v296260 (M.Sub Unit) else 0) := fun j => by
    rw [← w560912.w740753, w560912.w669734, w322504.w948958, hm, mul_one]
  simp only [e, w083718]
  rw [← integral_finsetSum _ fun j _ => w560912.w038903 _]
  congr 1; funext b
  simp only [w704412, w788181, w560912.w328518, w322504.w230914, w322504.w948958, hm,
    Finset.sum_sub_distrib]
  split_ifs <;> simp

theorem w887277 {I : Type*} (l : Filter I) {A : Type} (M : I → w322504.{u} K) (hM : ∀ i, (M i).v296260 = 1)
    (y : ∀ i, A → (M i).F) (N : w322504.{u} K) (hN : N.v296260 = 1) (z : A → N.F) (w173738 : ∀ a b, (z a).v008408 {b} = 0)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → Option A) (β : κ → ℝ),
      w803745 v → Tendsto (fun i => w083718 v (fun k => (a k).elim 0 (y i)) β) l
        (𝓝 (w083718 v (fun k => (a k).elim 0 z) β)))
    (v : Matrix ρ κ ℤ) (a : κ → Option (A × ℝ)) :
    Tendsto (fun i => w322504.w553964 (w104239 v fun k => (a k).elim ⊤ (w137331 (y i)))) l
      (𝓝 (w322504.w553964 (w104239 v fun k => (a k).elim ⊤ (w137331 z)))) := by
  classical
  let a' : κ → Option A := fun k => (a k).map Prod.fst
  let β : κ → ℝ := fun k => (a k).elim 1 fun p => -p.2
  have e0 : ∀ {L : w322504.{u} K} (w : A → L.F),
      w322504.w553964 (w104239 v fun k => (a k).elim ⊤ (w137331 w)) =
      w917990 v (fun k => (a' k).elim 0 w) β 0 := fun w => by
    unfold w917990
    congr 2
    funext k
    simp only [a', β]
    cases a k <;> simp [w137331, w560912.w767154]
  have hI : ∀ {L : w322504.{u} K} (hL : L.v296260 = 1) (w : A → L.F) (s t : ℝ),
      ∫ r in s..t, w917990 v (fun k => (a' k).elim 0 w) β r = (t - s) * Fintype.card ρ -
        (w083718 (Matrix.fromCols v 1) (fun k => (Sum.elim a' (fun _ : ρ => none) k).elim 0 w)
                 (Sum.elim β fun _ => t) -
          w083718 (Matrix.fromCols v 1) (fun k => (Sum.elim a' (fun _ : ρ => none) k).elim 0 w)
            (Sum.elim β fun _ => s)) :=
    fun hL w s t => w561746 (y := fun k => (Sum.elim a' (fun _ : ρ => none) k).elim 0 w)
      hL v (fun _ => rfl) β s t
  simp only [e0]
  refine w041666 (g := fun i => w917990 v (fun k => (a' k).elim 0 (y i)) β)
    (G := w917990 v (fun k => (a' k).elim 0 z) β) (fun i => w168976 _ _ _) (w168976 _ _ _)
    (w143451 _ _ _ fun k => ?_) fun s t => ?_
  · simp only [a', β]
    cases a k with
    | none =>
      refine ContinuousAt.congr (f := fun _ => val (⊤ : N.Sub Unit)) continuousAt_const ?_
      filter_upwards [Iio_mem_nhds (show (0 : ℝ) - 1 < 0 by norm_num)] with c hc
      simp [w560912.w767154, (Set.mem_Iio.1 hc).le]
    | some p => simpa using w560912.w844834 (z p.1) (w173738 p.1 p.2)
  · simp only [hI (hM _), hI hN]
    have hu := w060065 (ρ := ρ) v
    exact ((h _ _ _ hu).sub (h _ _ _ hu)).const_sub _

section Laws
variable {N : Type} [w855532 N] [DecidableEq N] {M : w322504.{u} ℚ} (hm : M.v296260 = 1) (Q : w142571 N → Prop)
  (F : w142571 N → M.F)
include hm

omit hm [Fintype κ] [DecidableEq N] in
private theorem w859799 {ρ' κ' : Type} [Fintype ρ'] (t : Matrix (ρ ⊕ ρ') (κ ⊕ κ') ℤ) (s : w911996 N ρ κ)
    (s' : w911996 N ρ' κ') (b : ℝ) : w704412 t (fun i => F (Sum.elim s.x s'.x i)) (Sum.elim s.β s'.β) b =
      w704412 s.v (fun i => F (s.x i)) s.β b + w704412 s'.v (fun i => F (s'.x i)) s'.β b +
        (w322504.w553964 (w104239 t fun i => (F (Sum.elim s.x s'.x i)).step (b - Sum.elim s.β s'.β i)) -
          (w322504.w553964 (w104239 s.v fun i => (F (s.x i)).step (b - s.β i)) +
            w322504.w553964 (w104239 s'.v fun i => (F (s'.x i)).step (b - s'.β i)))) := by
  simp only [w704412, Fintype.card_sum, Nat.cast_add]
  split_ifs <;> ring

theorem w081485 {ρ' κ' : Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s : w911996 N ρ κ)
    (s' : w911996 N ρ' κ') (h : s.v225906 Q) (h' : s'.v225906 Q) :
    w445076 F (s.v078602 s') = w445076 F s + w445076 F s' := by
  simp only [w694990, w911996.v078602, w911996.v108763, w083718]
  rw [← integral_add (w356496 hm h.2 _ _) (w356496 hm h'.2 _ _)]
  congr 1; funext b
  rw [w859799, w486678]
  simp
theorem w476478 {ρ' κ' : Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s : w911996 N ρ κ)
    (s' : w911996 N ρ' κ') (p : Matrix ρ' ρ ℤ) (p' : Matrix ρ ρ' ℤ) (q : Matrix κ κ' ℤ) (h : s.v225906 Q)
    (h' : s'.v225906 Q) (e : p * p' = 1) (e' : p' * p = 1) (w573381 : s'.v = p * s.v * q)
    (hq : ∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) : w445076 F s' ≤ w445076 F s := by
  have hc : Fintype.card ρ' = Fintype.card ρ := by
    simpa using (LinearEquiv.ofLinear (Matrix.toLin' p') (Matrix.toLin' p)
      (by rw [← Matrix.toLin'_mul, e', Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, e, Matrix.toLin'_one])).finrank_eq
  have hp : w837720 ℚ p' * w837720 ℚ p = 1 := (Matrix.map_mul (f := Int.castRingHom ℚ)).symm.trans
    (by rw [e']; exact Matrix.map_one _ (map_zero _) (map_one _))
  rw [w694990, w694990]
  refine integral_mono (w356496 hm h'.2 _ _) (w356496 hm h.2 _ _) fun b => ?_
  simp only [w704412, hc]
  refine sub_le_sub_right ?_ _
  rw [w573381, Matrix.mul_assoc, ← w859312, w323175 hp]
  refine w168669 (w545366 _ _ fun i i' w713276 => ?_)
  obtain ⟨hx, hβ⟩ := hq i i' w713276
  rw [hx]; exact (F _).anti (by linarith)
theorem w290060 {ρ' κ' : Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s : w911996 N ρ κ)
    (w : Matrix ρ κ' ℤ) (s' : w911996 N ρ' κ') (h : s.v225906 Q) (h' : s'.v225906 Q) (h'' : (s.v108763 w s').v225906 Q) :
    w445076 F (s.v078602 s') ≤ w445076 F (s.v108763 w s') := by
  rw [w081485 hm Q F s s' h h']
  simp only [w694990, w911996.v108763, w083718]
  rw [← integral_add (w356496 hm h.2 _ _) (w356496 hm h'.2 _ _)]
  refine integral_mono ((w356496 hm h.2 _ _).add (w356496 hm h'.2 _ _))
    (w356496 hm h''.2 _ _) fun b => ?_
  have := w651768 s.v w s'.v fun i =>
    (F (Sum.elim s.x s'.x i)).step (b - Sum.elim s.β s'.β i)
  simp only [Sum.elim_inl, Sum.elim_inr] at this
  simp only [w859799]
  linarith
theorem w521938 [DecidableEq ρ] (s : w911996 N ρ κ) (c : ℝ) (h : s.v225906 Q) :
    w445076 F (s.w232864 fun i => s.β i + c) = w445076 F s + Fintype.card ρ * c := by
  have w573381 : w803745 s.v := h.2
  rw [w694990, w694990]
  simp only [w911996.w232864]
  rw [w076941 hm w573381, w076941 hm w573381, w432903, w560912.w669734, w322504.w414012, hm]
  ring
theorem w208576 [DecidableEq κ] (s : w911996 N ρ κ) (i : κ) (q : ℤ) (hq : q ≠ 0) :
    w445076 F (s.w680292 i q 0) = w445076 F s := by
  have e : ∀ U : κ → M.Sub Unit, w104239 (s.w680292 i q 0).v U = w104239 s.v U := fun U => by
    unfold w104239
    refine iSup_congr fun k => ?_
    by_cases hk : k = i
    · subst hk
      simpa [w911996.w680292] using w842269 (Int.cast_ne_zero.2 hq) (fun j => (s.v j k : ℚ)) (U k)
    · simp [w911996.w680292, hk]
  simp only [w694990, w083718, w704412, e]
  simp [w911996.w680292]
end Laws

end w357961
