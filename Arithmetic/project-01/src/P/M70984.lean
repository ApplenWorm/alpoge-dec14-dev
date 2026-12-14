module
public import P.M79652

@[expose] public section

noncomputable section
namespace w439130.v875870
open NumberField Module

namespace w789753

private def w119826 {k : Type} [Field k] [NumberField k] : w877358 k → ℕ
  | .inl _ => 1
  | .inr v => Ideal.absNorm v.maximalIdeal.asIdeal

private lemma w705762 {k : Type} [Field k] [NumberField k] (v : w877358 k) : 0 < w119826 v := by
  cases v with
  | inl _ => exact one_pos
  | inr v => exact one_pos.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal)

private lemma w280859 {a : ℝ} (ha : a < 1) : max a a⁻¹ ≠ 1 := by
  rcases le_or_gt a 0 with h | h
  · exact ne_of_lt (max_lt (by linarith) (by linarith [inv_nonpos.mpr h]))
  · exact ne_of_gt (lt_max_of_lt_right ((one_lt_inv₀ h).mpr ha))

private lemma w479527 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (n : ℕ) :
    w (n : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq, ← map_natCast (algebraMap (𝓞 F) F) n]
  exact FinitePlace.norm_le_one F _ _

private lemma v649053 {k : Type} [Field k] [NumberField k] (S : Finset (w877358 k)) (v : FinitePlace k)
    (w573381 : (.inr v : w877358 k) ∈ S) : w877358.norm (.inr v) ((∏ u ∈ S, w119826 u : ℕ) : k) < 1 := by
  obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem w119826 w573381
  change v _ < 1
  rw [← FinitePlace.norm_embedding_eq, ← map_natCast (algebraMap (𝓞 k) k), FinitePlace.norm_lt_one_iff_mem, hm,
    Nat.cast_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)

private lemma w276583 {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    (w : FinitePlace F) (v : InfinitePlace k) : ¬ w877358.v367619 (.inr w) (.inl v) := by
  intro h
  have w573381 : w877358.norm (.inl v) ((2 : ℕ) : k)⁻¹ < 1 := by
    change v _ ^ v.mult < 1
    rw [map_inv₀, InfinitePlace.map_natCast]
    exact pow_lt_one₀ (by positivity) (by norm_num) InfinitePlace.mult_ne_zero
  have hw := (h _).mpr w573381
  change w _ < 1 at hw
  rw [map_inv₀, map_natCast, map_inv₀] at hw
  have h2 : 0 < w ((2 : ℕ) : F) := FinitePlace.pos_iff.mpr (by norm_num)
  have := w479527 w 2
  rw [inv_lt_one₀ h2] at hw
  linarith

end w789753

open w789753 in
theorem w441279 : w789753 := by
  classical
  intro hL k _ _ S
  let R : ℕ+ := ⟨∏ v ∈ S, w119826 v, Finset.prod_pos fun v _ => w705762 v⟩
  refine ⟨2 * finrank ℚ k * Real.log ((R : ℕ) : ℝ), fun F _ _ _ T hT => ?_⟩
  obtain ⟨-, w700477, hfin, hsum, -⟩ := hL F
  have w201631 : ∀ w : w877358 F, 0 ≤ Real.log (w.bound R) := fun w => Real.log_nonneg (w700477 w R R).1
  have w220495 : ∀ w ∈ T, w.w370835 ≤ Real.log (w.bound R) := by
    intro w hw
    cases w with
    | inl w => exact w201631 _
    | inr w =>
      refine (w700477 _ R R).2.2.2 ?_
      obtain ⟨v, w651042, w573381⟩ := hT _ hw
      cases v with
      | inl v => exact absurd w573381 (w276583 w v)
      | inr v =>
        have hlt := (w573381 _).mpr (v649053 S v w651042)
        rw [map_natCast] at hlt
        exact w280859 hlt
  have hR : ((R : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr R.ne_zero
  have hsupp : (fun w : w877358 F => Real.log (w.bound R)).support ⊆ ↑((hfin _ hR).1.toFinset ∪ T) := by
    intro w hw
    refine Finset.mem_coe.mpr (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr ?_))
    intro h1
    apply hw
    simp [w877358.bound, h1]
  calc ∑ w ∈ T, w.w370835 ≤ ∑ w ∈ T, Real.log (w.bound R) := Finset.sum_le_sum w220495
    _ ≤ ∑ w ∈ (hfin _ hR).1.toFinset ∪ T, Real.log (w.bound R) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun w _ _ => w201631 w
    _ = ∑ᶠ w : w877358 F, Real.log (w.bound R) := (finsum_eq_sum_of_support_subset _ hsupp).symm
    _ = 2 * finrank ℚ k * Real.log ((R : ℕ) : ℝ) * finrank k F := by
        rw [hsum, ← Module.finrank_mul_finrank ℚ k F]
        push_cast
        ring

end w439130.v875870
