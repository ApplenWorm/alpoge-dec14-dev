import P.M65371

noncomputable section

namespace w439130.w285463

open w705092

namespace w746031

open IsLocalRing

theorem w283887 (M : v827334) (Γ : w233111 M) :
    Γ.ρ '' {f | f.1 ∈ (algebraMap M.F M.K).range} ⊆ (algebraMap M.v760515 Γ.L).range := by
  rintro _ ⟨f, ⟨a, ha⟩, rfl⟩
  have hO : ∀ b : M.O, algebraMap M.F M.K (algebraMap M.O M.F b) = algebraMap M.O M.K b :=
    fun b => (IsScalarTower.algebraMap_apply M.O M.F M.K b).symm
  have w418967 : ∀ (b : M.O) (f : Γ.V), f.1 = algebraMap M.O M.K b →
      Γ.ρ f = algebraMap M.v760515 Γ.L (residue M.O b) := by
    intro b f hf
    rw [← Γ.const b]
    exact congrArg Γ.ρ (Subtype.ext hf)
  by_cases ha0 : a = 0
  · exact ⟨residue M.O 0, (w418967 0 f (by rw [← ha, ha0, map_zero, map_zero])).symm⟩
  have hV : ValuationRing M.O := inferInstance
  rcases ValuationRing.isInteger_or_isInteger M.O a with ⟨b, hb⟩ | ⟨b, hb⟩
  · exact ⟨residue M.O b, (w418967 b f (by rw [← ha, ← hb, hO])).symm⟩
  · by_cases hu : IsUnit b
    · refine ⟨residue M.O ↑hu.unit⁻¹, (w418967 _ f ?_).symm⟩
      rw [← ha, ← hO]
      congr 1
      rw [map_units_inv, IsUnit.unit_spec, hb, inv_inv]
    · exfalso
      have hm : residue M.O b = 0 := (residue_eq_zero_iff b).2 hu
      let f' : Γ.V := ⟨algebraMap M.O M.K b, Γ.base b⟩
      have h1 : f * f' = 1 := by
        apply Subtype.ext
        change f.1 * algebraMap M.O M.K b = 1
        rw [← ha, ← hO, hb, ← map_mul, mul_inv_cancel₀ ha0, map_one]
      have h2 := congrArg Γ.ρ h1
      rw [map_mul, map_one, w418967 b f' rfl, hm, map_zero, mul_zero] at h2
      exact zero_ne_one h2

end w746031

theorem w233827 : w741831 := by
  intro _ hFG w203611 w883164 hDL w178182 w647901 w291187 w807590 w932139 M Γ g hg
  have w013189 := w807590 M Γ
  obtain ⟨g', hg'⟩ : ∃ g', w782387 M.v760515 Γ.L g' :=
    ⟨_, ((hFG M.v760515 Γ.L).1 _).2 ⟨w013189, rfl⟩⟩
  have hle := w932139 M Γ g g' hg hg'
  have w773680 : v510282 M.v760515 Γ.L := w013189.1
  have w124315 : v510282 M.F M.K := M.function.1
  have hnr : ∀ {k L : Type} [Field k] [Field L] [Algebra k L] (x : L), Transcendental k x →
      x ∉ (algebraMap k L).range := fun x hx ⟨c, hc⟩ => hx (hc ▸ isAlgebraic_algebraMap c)
  obtain ⟨⟨ψ, hψ⟩, w333139⟩ := hg
  obtain ⟨w032352, w112403, w747953⟩ := w333139 ψ hψ
  obtain ⟨Z⟩ := w647901 M Γ ψ w032352
  obtain ⟨hsum, w937357⟩ := w291187 M Γ ψ Z w032352
  have := w112403
  have hn : 0 < Module.finrank (IntermediateField.adjoin M.F {ψ}) M.K := Module.finrank_pos
  set n := Module.finrank (IntermediateField.adjoin M.F {ψ}) M.K with w910356
  have hS : Z.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro h
    rw [h, Finset.sum_empty] at hsum
    omega
  obtain ⟨e, y, he, w500833, w590547, w754174⟩ := w203611 M.v760515 Γ.L w773680 w013189 _ _ Z.divisor hS
  rw [hsum] at w590547
  obtain ⟨w966260, hN1⟩ := Filter.eventually_atTop.1 w747953
  obtain ⟨-, -, w556797⟩ := hg'.2 y (hnr y w500833)
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.1 w556797
  set d := Module.finrank (IntermediateField.adjoin M.v760515 {y}) Γ.L with w760176
  set m := w966260 + N2 + 1 with hm
  have hm0 : 0 < m := by omega
  have hA := hN1 (e * m) (by nlinarith)
  have hB := hN2 m (by omega)
  obtain ⟨w425961, -, -⟩ := w883164 M.F M.K w124315 ψ (e * m) w032352
  obtain ⟨w525555, w208471, -⟩ := w883164 M.v760515 Γ.L w773680 y m w500833
  obtain ⟨E', w995898, w013780⟩ := w178182 M Γ _ w425961
  have w894626 : E' ≤ w146028 M.v760515 y m := by
    intro x hx
    have hx' : x ∈ (E' : Set Γ.L) := hx
    rw [w995898] at hx'
    obtain ⟨f, hf, rfl⟩ := hx'
    rw [w754174]
    exact w937357 (e * m) f hf
  have hAB := Submodule.finrank_mono w894626
  have hd : m * d ≤ e * m * n := by
    calc m * d ≤ m * (e * n) := Nat.mul_le_mul_left _ w590547
      _ = e * m * n := by ring
  have hgg : g = g' := by omega
  have w223204 : m * d = e * m * n := by omega
  refine ⟨hgg ▸ hg', ?_⟩
  have w214820 : E' = w146028 M.v760515 y m := Submodule.eq_of_le_of_finrank_eq w894626 (by omega)
  have w895458 : y ^ m ∈ w146028 M.v760515 y m := by
    refine Submodule.subset_span ⟨?_, ?_⟩
    · have hmem : y ^ m ∈ Algebra.adjoin M.v760515 {y} :=
        Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton y)) m
      exact isIntegral_algebraMap (R := Algebra.adjoin M.v760515 {y}) (A := Γ.L)
        (x := ⟨y ^ m, hmem⟩)
    · rw [div_self (pow_ne_zero _ w500833.ne_zero)]
      exact isIntegral_one
  rw [← w214820] at w895458
  have w292763 : y ^ m ∈ (E' : Set Γ.L) := w895458
  rw [w995898] at w292763
  obtain ⟨φ, w905221, hφ⟩ := w292763
  have hφt : Transcendental M.v760515 (Γ.ρ φ) := hφ ▸ w500833.pow hm0
  obtain ⟨w285175, hfd⟩ := hDL M.F M.K M.v760515 Γ.L Γ.V Γ.ρ φ Γ.w069986 (w746031.w283887 M Γ) hφt
  obtain ⟨-, w680594, -⟩ := w333139 φ.1 (hnr _ w285175)
  have h1 := (hfd w680594).2
  have h2 := (w883164 M.F M.K w124315 ψ (e * m) w032352).2.2 φ.1 w905221 w285175
  have h3 := w208471 hm0
  rw [← hφ] at h3
  rw [← w910356] at h2
  exact ⟨φ, hφt, le_antisymm h1 (h2.trans (h3.trans w223204).ge)⟩

end w439130.w285463
