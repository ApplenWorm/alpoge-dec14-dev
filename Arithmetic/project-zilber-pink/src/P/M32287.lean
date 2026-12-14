module
public import P.M80470

@[expose] public section

noncomputable section
namespace w883580.Field
open w357961 w903466 w904492

theorem w910747 {K : Type} [Field K] (V : Finset (OnePoint K)) : Pairwise fun v w : Fin V.card =>
    w004295 (V.equivFin.symm v).1 0 0 * w004295 (V.equivFin.symm w).1 0 1 ≠
      w004295 (V.equivFin.symm v).1 0 1 * w004295 (V.equivFin.symm w).1 0 0 := by
  intro v w hvw
  have w713276 : (V.equivFin.symm v).1 ≠ (V.equivFin.symm w).1 := fun h =>
    hvw (V.equivFin.symm.injective (Subtype.ext h))
  generalize (V.equivFin.symm v).1 = s at w713276 ⊢
  generalize (V.equivFin.symm w).1 = t at w713276 ⊢
  induction s using OnePoint.rec <;> induction t using OnePoint.rec <;> simp_all [w004295, eq_comm]

theorem w681649 {𝔽 : Type} [Field 𝔽] {M : w322504.{0} 𝔽} (c : w569116 M) (f : w657597 M → ℝ)
    (htop : f (w657597.const ⊤) = 0) (hbot : f (w657597.const ⊥) = 0) : MeasureTheory.Integrable fun a => f (c.step a) := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  have w602219 : ∀ 𝔟 : w657597 M, 𝔟 ≤ w657597.const ⊤ := fun 𝔟 =>
    w657597.v186788.2 fun e => by rw [w657597.w951173]; exact le_top
  have w840731 : ∀ 𝔟 : w657597 M, w657597.const ⊥ ≤ 𝔟 := fun 𝔟 =>
    w657597.v186788.2 fun e => by rw [w657597.w068711]; exact bot_le
  have w579418 : ∀ a, a ∉ Set.Icc lo hi → f (c.step a) = 0 := by
    intro a ha
    rcases not_and_or.1 ha with h | h
    · have : c.step a = w657597.const ⊤ :=
        le_antisymm (w602219 _) (hlo ▸ c.anti (le_of_lt (not_le.1 h)))
      rw [this, htop]
    · have : c.step a = w657597.const ⊥ :=
        le_antisymm (hhi ▸ c.anti (le_of_lt (not_le.1 h))) (w840731 _)
      rw [this, hbot]
  have hmeas : Measurable fun a => f (c.step a) := by
    intro s _
    have hpre : (fun a => f (c.step a)) ⁻¹' s =
        ⋃ 𝔟 ∈ Set.range c.step ∩ f ⁻¹' s, c.step ⁻¹' {𝔟} := by
      ext a
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_range, Set.mem_singleton_iff,
        exists_prop]
      exact ⟨fun h => ⟨c.step a, ⟨⟨a, rfl⟩, h⟩, rfl⟩, fun ⟨_, ⟨_, h⟩, rfl⟩ => h⟩
    rw [hpre]
    refine Set.Finite.measurableSet_biUnion (c.fin.subset Set.inter_subset_left) fun 𝔟 _ => ?_
    refine Set.OrdConnected.measurableSet ⟨fun x hx y hy z hz => ?_⟩
    exact le_antisymm (hx ▸ c.anti hz.1) (hy ▸ c.anti hz.2)
  obtain ⟨C, hC⟩ := ((c.fin.image fun 𝔟 => |f 𝔟|).bddAbove)
  have hbound : ∀ a, |f (c.step a)| ≤ C := fun a => hC ⟨c.step a, ⟨a, rfl⟩, rfl⟩
  have hg : MeasureTheory.Integrable ((Set.Icc lo hi).indicator fun _ => C) :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  refine hg.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun a => ?_)
  by_cases ha : a ∈ Set.Icc lo hi
  · rw [Set.indicator_of_mem ha, Real.norm_eq_abs]
    exact hbound a
  · rw [Set.indicator_of_notMem ha, w579418 a ha, norm_zero]

namespace w507421
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : w322504.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : v640539 𝔽 O M P 𝔓} {ι : O →+* w637941 P} {R : w322504.{0} (w637941 P)}
  (Z : w507421 B ι R)

theorem w319290 {𝔟 : w657597 M} (h : 𝔟.w015542) (V : Finset (OnePoint (w637941 P))) (q : ℕ) :
    (Z.w692982 𝔟).v201174 + ∑ x ∈ V, Z.v121985 𝔟 x q ≤ 𝔟.v201174 := by
  classical
  obtain ⟨hfd, hrk, -, hsub⟩ := Z.w516638 h
  have w557112 : ∀ s : OnePoint (w637941 P), (w004295 s).det ≠ 0 := fun s => by
    rw [w554659]; exact one_ne_zero
  set Q : ℕ := ∑ _i : Fin V.card, q with hQ
  have hK := (Z.w692982 𝔟).w363276 (fun i : Fin V.card => w004295 (V.equivFin.symm i).1)
    (fun _ => w557112 _) (w910747 V) (fun _ => q)
    (fun i => Z.w331390 𝔟 (V.equivFin.symm i).1 q)
  have hL : ∑ i : Fin V.card, w322504.w553964 (M := R) ((Z.w692982 𝔟).w324956 (w004295 (V.equivFin.symm i).1) q ⊓
      Z.w331390 𝔟 (V.equivFin.symm i).1 q) = Q * 𝔟.v857391 - ∑ x ∈ V, Z.v121985 𝔟 x q := by
    have hs : ∑ i : Fin V.card, Z.v121985 𝔟 (V.equivFin.symm i).1 q = ∑ x ∈ V, Z.v121985 𝔟 x q := by
      rw [← Finset.sum_coe_sort V (fun x => Z.v121985 𝔟 x q)]
      exact Equiv.sum_comp V.equivFin.symm (fun x => Z.v121985 𝔟 x.1 q)
    rw [← hs, hQ, Nat.cast_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inf_eq_right.2 (Z.w910015 h _ q), v121985]
    ring
  rw [hL] at hK
  have hle : ∀ e : ℕ, w322504.w553964 (M := M) (𝔟.b (e + Q)) ≤ w322504.w553964 (M := R) ((Z.w692982 𝔟).b (e + Q) ⊓
      ⨅ i : Fin V.card, (Z.w331390 𝔟 (V.equivFin.symm i).1 q).v663963
        (w194193 (w004295 (V.equivFin.symm i).1) q (e + Q))) := by
    intro e
    refine (Z.w884336 _).symm.le.trans (w322504.w367611.monotone (le_inf (hsub (e + Q)) (le_iInf fun i => ?_)))
    rw [← v747052.Sub.w122697]
    exact le_iSup (fun m => (Z.w682873 𝔟 m).map (w194193 (w004295 (V.equivFin.symm i).1) q m)) (e + Q)
  have hX := h.v840176.comp (Filter.tendsto_add_atTop_nat Q)
  have hY : Filter.Tendsto (fun e : ℕ => e * 𝔟.v857391 - w322504.w553964 (M := R) ((Z.w692982 𝔟).b e)) Filter.atTop
      (nhds (Z.w692982 𝔟).v201174) := by
    have := hfd.v840176
    rwa [hrk] at this
  have hlim := le_of_tendsto_of_tendsto' (hY.sub hX) (hK.sub_const ((Q : ℝ) * 𝔟.v857391)) fun e => by
    have := hle e
    simp only [Function.comp]
    push_cast
    linarith
  linarith

theorem w279984 (c : w569116 M) (V : Finset (OnePoint (w637941 P))) (q : ℕ) :
    (Z.w369857 c).v201174 + ∑ x ∈ V, Z.v166931 c x q ≤ c.v201174 := by
  have w418967 : MeasureTheory.Integrable fun a => (Z.w692982 (c.step a)).v201174 :=
    w681649 (Z.w369857 c) w657597.v201174 (w657597.w079396 _).2 (w657597.w079396 _).2
  have hc : MeasureTheory.Integrable fun a => (c.step a).v201174 :=
    w681649 c w657597.v201174 (w657597.w079396 _).2 (w657597.w079396 _).2
  have hs : MeasureTheory.Integrable fun a => ∑ x ∈ V, Z.v121985 (c.step a) x q :=
    MeasureTheory.integrable_finsetSum V fun x _ => Z.w899436 c x q
  unfold w569116.v201174 v166931
  change (∫ a, (Z.w692982 (c.step a)).v201174) + _ ≤ _
  rw [← MeasureTheory.integral_finsetSum V fun x _ => Z.w899436 c x q,
    ← MeasureTheory.integral_add w418967 hs]
  exact MeasureTheory.integral_mono (w418967.add hs) hc fun a => Z.w319290 (c.deg a) V q

end w507421

end w883580.Field
