module
public import P.M39924
public import P.M80836

@[expose] public section

namespace w387988.v622112


open UpperHalfPlane Filter

theorem w327602 {f : ℂ → ℂ} {τ : ℍ} (hf : AnalyticAt ℂ f τ)
    (h0 : w949631 τ ≠ 0) (h1728 : w949631 τ ≠ 1728) (e : ℕ) (he : (e : ℕ∞) ≤ analyticOrderAt f τ) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H τ ∧
      (∀ᶠ z in nhds (τ : ℂ), f z = (w949631 (ofComplex z) - w949631 τ) ^ e * H z) ∧
      (analyticOrderAt f τ = e → H τ ≠ 0) := by
  set u : ℂ → ℂ := fun z => w949631 (ofComplex z) - w949631 τ with w428303
  have hu1 : analyticOrderAt u τ = 1 := by
    simpa [h0, h1728] using w327330 τ
  have hua : AnalyticAt ℂ u τ := (analyticOrderAt_ne_zero.1 (by rw [hu1]; exact one_ne_zero)).1
  obtain ⟨v, hva, w961853, hvu⟩ := (hua.analyticOrderAt_eq_natCast (n := 1)).1 (by exact_mod_cast hu1)
  by_cases htop : analyticOrderAt f τ = ⊤
  · refine ⟨0, analyticAt_const, ?_, fun h => absurd (htop.symm.trans h) (ENat.top_ne_natCast e)⟩
    filter_upwards [analyticOrderAt_eq_top.1 htop] with z hz
    simp [hz]
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 htop
    have w759457 : e ≤ k := by exact_mod_cast (hk ▸ he)
    obtain ⟨g, hga, hg0, hfg⟩ := (hf.analyticOrderAt_eq_natCast (n := k)).1 hk.symm
    have hvc : ContinuousAt v τ := hva.continuousAt
    have w879684 : ∀ᶠ z in nhds (τ : ℂ), v z ≠ 0 := hvc.eventually_ne w961853
    refine ⟨fun z => (z - τ) ^ (k - e) * g z / v z ^ e, ?_, ?_, ?_⟩
    · exact (((analyticAt_id.sub analyticAt_const).pow _).mul hga).div (hva.pow e)
        (pow_ne_zero e w961853)
    · filter_upwards [hfg, hvu, w879684] with z hfz w769121 w483633
      have w804511 : w949631 (ofComplex z) - w949631 τ = (z - τ) * v z := by
        simpa [w428303] using w769121
      rw [hfz, w804511, smul_eq_mul, mul_pow]
      have hk' : k = e + (k - e) := (Nat.add_sub_cancel' w759457).symm
      conv_lhs => rw [hk', pow_add]
      field_simp
    · intro hfe
      have w953911 : k = e := by exact_mod_cast hk.trans hfe
      subst w953911
      simp [hg0, w961853]

end w387988.v622112
