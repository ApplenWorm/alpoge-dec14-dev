import P.M69025

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

variable {g : ℕ} {R R' : Type} [CommRing R] [CommRing R'] {C : w569116 R g}

theorem w438820 (hC : C.v225906) {x z : R⸨X⸩} (hx : x ∈ Submodule.span R (range C.f))
    (hz : z ∈ Submodule.span R (range C.f)) : x * z ∈ Submodule.span R (range C.f) := by
  induction hx, hz using Submodule.span_induction₂ with
  | mem_mem x z hx hz =>
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hz
    exact hC.mul i j
  | zero_left => rw [zero_mul]; exact Submodule.zero_mem _
  | zero_right => rw [mul_zero]; exact Submodule.zero_mem _
  | add_left x x' z _ _ _ h h' => rw [add_mul]; exact Submodule.add_mem _ h h'
  | add_right x z z' _ _ _ h h' => rw [mul_add]; exact Submodule.add_mem _ h h'
  | smul_left r x z _ _ h => rw [w442611]; exact Submodule.smul_mem _ _ h
  | smul_right r x z _ _ h => rw [w192255]; exact Submodule.smul_mem _ _ h

theorem w769753 (hC : C.v225906) (y : R⸨X⸩) : y ∈ C.ring ↔ y ∈ Submodule.span R (range C.f) := by
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · induction hy using Algebra.adjoin_induction with
    | mem x hx => exact Submodule.subset_span hx
    | algebraMap r =>
      rw [← mul_one (algebraMap R _ r), w509540, ← hC.one]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    | add x z _ _ hx hz => exact Submodule.add_mem _ hx hz
    | mul x z _ _ hx hz => exact w438820 hC hx hz
  · induction hy using Submodule.span_induction with
    | mem x hx => exact Algebra.subset_adjoin hx
    | zero => exact C.ring.zero_mem
    | add x z _ _ hx hz => exact C.ring.add_mem hx hz
    | smul r x _ hx => exact v944768 r hx

theorem w916021 (hC : C.v225906) {y : R⸨X⸩} (hy : y ∈ Submodule.span R (range C.f)) :
    ∀ᶠ N in atTop, y = ∑ j ∈ Finset.range N, y.coeff (-(j : ℤ)) • C.f j := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    by_cases hi : i ∈ C.w658876
    · simp [hC.zero i hi]
    · filter_upwards [eventually_gt_atTop i] with N hN
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.2 hN), hC.w730648 i hi i hi, ite_eq_left rfl, one_smul]
      intro j _ w713276
      by_cases hj : j ∈ C.w658876
      · rw [hC.zero j hj, smul_zero]
      · rw [hC.w730648 i hi j hj, ite_eq_right w713276, zero_smul]
  | zero => simp
  | add x z _ _ hx hz =>
    filter_upwards [hx, hz] with N hx hz
    simp only [HahnSeries.coeff_add, add_smul, Finset.sum_add_distrib, ← hx, ← hz]
  | smul r x _ hx =>
    filter_upwards [hx] with N hx
    simp only [HahnSeries.coeff_smul, smul_eq_mul, mul_smul, ← Finset.smul_sum, ← hx]

theorem w388891 (hC : C.v225906) {y : R⸨X⸩} (hy : y ∈ C.ring) {m : ℕ} (hm : w523920 m y) :
    y = ∑ j ∈ Finset.range (m + 1), y.coeff (-(j : ℤ)) • C.f j := by
  obtain ⟨N, h, hN⟩ := ((w916021 hC ((w769753 hC y).1 hy)).and
    (eventually_ge_atTop (m + 1))).exists
  refine h.trans (Finset.sum_subset (Finset.range_mono hN) fun j _ hj => ?_).symm
  rw [hm _ (by have := Finset.mem_range.not.1 hj; omega), zero_smul]

theorem w672114 (hC : C.v225906) (j : ℕ) (n : ℤ) (hj : n < -(j : ℤ)) (hg : n ≤ -(2 * g : ℕ)) :
    (C.f j).coeff n = 0 := by
  obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n by omega)
  obtain rfl : n = -(i : ℤ) := by omega
  by_cases h : j ∈ C.w658876
  · rw [hC.zero j h, HahnSeries.coeff_zero]
  · rw [hC.w730648 j h i fun h' => by have := (hC.range i h').2; omega, ite_eq_right (by omega)]

theorem w121438 (hC : C.v225906) {k : ℕ} (hk : 2 * g ≤ k) (y : R⸨X⸩) :
    (y ∈ C.ring ∧ w371391 k y) ↔ ∃ a, y = shift C k a := by
  have hf : ∀ j, C.f j ∈ C.ring := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  refine ⟨fun ⟨hy, hm⟩ => ⟨fun j => y.coeff (-(j : ℕ)), ?_⟩, ?_⟩
  · refine (w388891 hC hy hm.w552923).trans ?_
    rw [Finset.sum_range_succ, hm.1, one_smul, add_comm, Finset.sum_range]
    rfl
  · rintro ⟨a, rfl⟩
    have hk' : k ∉ C.w658876 := fun h => by have := (hC.range k h).2; omega
    refine ⟨C.ring.add_mem (hf k) (C.ring.sum_mem fun j _ => v944768 _ (hf j)), w371391.w011910
      ⟨by rw [hC.w730648 k hk' k hk', ite_eq_left rfl], fun n hn => w672114 hC k n hn (by omega)⟩
      (w523920.v078602 fun j _ => w523920.smul _ fun n hn => w672114 hC j n ?_ (by omega))⟩
    have := j.2
    omega

theorem w563119 (ρ : R →+* R') {y : R⸨X⸩} (hy : y ∈ Submodule.span R (range C.f)) :
    v878620 ρ y ∈ Submodule.span R' (range (C.map ρ).f) := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact Submodule.subset_span ⟨i, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x z _ _ hx hz => rw [map_add]; exact Submodule.add_mem _ hx hz
  | smul r x _ hx => rw [w244130]; exact Submodule.smul_mem _ _ hx

theorem w121456 (hC : C.v225906) (ρ : R →+* R') : (C.map ρ).v225906 where
  card := hC.card
  range := hC.range
  one := (congrArg (v878620 ρ) hC.one).trans (map_one _)
  zero j hj := (congrArg (v878620 ρ) (hC.zero j hj)).trans (map_zero _)
  w730648 j hj i hi := by
    refine (HahnSeries.map_coeff (C.f j) ρ _).trans ?_
    rw [hC.w730648 j hj i hi, apply_ite ρ, map_one, map_zero]
  mul i j := (map_mul (v878620 ρ) (C.f i) (C.f j)) ▸ w563119 ρ (hC.mul i j)

theorem w922485 : w325526 := by
  intro g R _ C hC
  exact ⟨w769753 hC, fun _ hy _ hm => w388891 hC hy hm, w672114 hC,
    fun _ hk => w121438 hC hk, fun _ _ ρ => ⟨w121456 hC ρ, fun y hy =>
      (w769753 (w121456 hC ρ) _).2 (w563119 ρ ((w769753 hC y).1 hy))⟩⟩

end w439130.w705092.w742786
