import P.M14858
import P.M50120
import P.M44677

noncomputable section

namespace w439130.w902588.w526801

open Module Finset
open scoped NNReal Classical

namespace w866574

theorem w129929 (x : ℝ≥0) (m : ℤ) : w553964 (x ^ m) = m * w553964 x := by
  simp [w553964, NNReal.coe_zpow, Real.log_zpow]

end w866574

theorem w071108 : w034986 := by
  intro hC hA hB L Ω F _ _ _ _ _ _ t hb hg C b r hr
  obtain ⟨w902375, -, ⟨r', e, w477261, hli, hinv, w775088, -⟩, -, -⟩ := hB L Ω F t hb hg C 2 le_rfl
  have : FiniteDimensional Ω (C.X.R 2 0) := hC.w581873 Ω F _
  have w795580 : ((2 : ℤ) • C.X.K + 0 : v211053 Ω F).v957260 = 4 * (w236986 Ω F : ℤ) - 4 := by
    rw [add_zero, v211053.w276862, hC.w350606 Ω F C.X]; ring
  have hdim : finrank Ω (C.X.R 2 0) = r := by
    have h1 := hC.w556807 Ω F ((2 : ℤ) • C.X.K + 0) (by rw [w795580]; omega)
    rw [w795580] at h1
    show finrank Ω (w169090 Ω ((2 : ℤ) • C.X.K + 0)) = r
    omega
  have hr' : r' = r := by
    rw [← hdim, ← w477261, finrank_span_eq_card hli, Fintype.card_fin]
  subst hr'
  obtain ⟨g, c, w469849, hon⟩ := (hA.degree L Ω t hb F F F).w691511 C.N (C.ν 2) r' e b hli w775088
    (by rw [w477261]; exact w902375.1 b)
  obtain ⟨hu, ⟨w, w627839, w815067⟩, -⟩ := (hA.mean L Ω t hb).w405995 C.N b
  have hw0 : w ≠ 0 := by rintro rfl; rw [map_zero, w299637] at w815067; linarith
  have w193654 : ∀ k, e k ∈ C.X.R 2 0 := fun k => w477261 ▸ Submodule.subset_span ⟨k, rfl⟩
  set S : Fin r' → F := fun i => ∑ k, g i k • e k with hS
  have w609939 : ∀ i, S i ∈ C.X.R 2 0 := fun i =>
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (w193654 k)
  have hc0 : ∀ i, c i ≠ 0 := by
    intro i h
    have h1 := hon.apply i
    rw [h, zero_smul, hon.v558892] at h1
    exact zero_ne_one h1
  set n : Fin r' → ℤ := fun i => ⌊w553964 (b.1 (c i)) / b.v791575 C.N⌋ with hn
  have hcs : ∀ i, (c i * w ^ (-n i)) • (w ^ n i • S i) = c i • S i := fun i => by
    rw [smul_smul, mul_assoc, ← zpow_add₀ hw0, neg_add_cancel, zpow_zero, mul_one]
  refine ⟨fun i => (w ^ n i) • S i, fun i => c i * w ^ (-n i), ?_, ?_, ?_, ?_⟩
  · apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact Submodule.smul_mem _ _ (w609939 i)
    · have w991175 := hon.v548843
      have hle : Submodule.span Ω (Set.range fun i => c i • S i) ≤ C.X.R 2 0 := by
        rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact Submodule.smul_mem _ _ (w609939 i)
      have heq := Submodule.eq_of_le_of_finrank_eq hle
        (by rw [finrank_span_eq_card w991175, Fintype.card_fin, hdim])
      rw [← heq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      show c i • S i ∈ _
      rw [← hcs i]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro γ i
    have hfix : ∀ a ∈ C.N.1, γ a = a := fun a ha => γ.commutes ⟨a, ha⟩
    have w691115 : ∀ (a : Ω) (f : F), C.ρ γ (a • f) = γ a • C.ρ γ f := fun a f => by
      rw [Algebra.smul_def, map_mul, C.w144029, ← Algebra.smul_def]
    show C.ρ γ (w ^ n i • ∑ k, g i k • e k) = w ^ n i • ∑ k, g i k • e k
    rw [w691115, map_zpow₀, hfix w w627839, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [w691115, hfix _ (w469849 i k), hinv γ k]
  · have h3 : (fun i => (c i * w ^ (-n i)) • (w ^ n i • S i)) = fun i => c i • S i := funext hcs
    rw [h3]; exact hon
  · intro i
    have hbc : b.1 (c i) ≠ 0 := (Valuation.ne_zero_iff _).2 (hc0 i)
    have hbw : b.1 w ≠ 0 := (Valuation.ne_zero_iff _).2 hw0
    rw [map_mul, map_zpow₀, w309752 hbc (zpow_ne_zero _ hbw), w866574.w129929, w815067]
    have h1 := Int.floor_le (w553964 (b.1 (c i)) / b.v791575 C.N)
    have h2 := Int.lt_floor_add_one (w553964 (b.1 (c i)) / b.v791575 C.N)
    rw [le_div_iff₀ hu] at h1
    rw [div_lt_iff₀ hu] at h2
    simp only [hn]
    push_cast
    constructor <;> nlinarith

end w439130.w902588.w526801
