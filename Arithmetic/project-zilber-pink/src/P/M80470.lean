module
public import P.M07124

@[expose] public section

noncomputable section
namespace w883580.Field
open w357961 w903466 w904492

theorem w517048 {𝔽 : Type} [Field 𝔽] {M : w322504.{0} 𝔽} (c : w569116 M) (f : w657597 M → ℝ) (htop : f (w657597.const ⊤) = 0)
    (hbot : f (w657597.const ⊥) = 0) : MeasureTheory.Integrable fun a => f (c.step a) := by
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

theorem w899436 (c : w569116 M) (x : OnePoint (w637941 P)) (q : ℕ) :
    MeasureTheory.Integrable fun a => Z.v121985 (c.step a) x q :=
  w517048 c (fun 𝔟 => Z.v121985 𝔟 x q) (Z.w816792 x q) (Z.w265139 x q)

theorem w914768 (c : w569116 M) (x : OnePoint (w637941 P)) (q : ℕ) : 0 ≤ Z.v166931 c x q :=
  MeasureTheory.integral_nonneg fun a => Z.w866371 (c.deg a) x q

theorem w275926 (c : w569116 M) (x : OnePoint (w637941 P)) : Monotone fun q => Z.v166931 c x q := fun _ _ w724704 =>
  MeasureTheory.integral_mono (Z.w899436 c x _) (Z.w899436 c x _)
    fun a => Z.v289214 (c.deg a) x w724704

end w507421

end w883580.Field
