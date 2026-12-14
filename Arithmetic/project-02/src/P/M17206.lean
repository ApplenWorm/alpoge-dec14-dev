import P.M47192

noncomputable section

open scoped LaurentSeries

namespace w439130.w705092.w494574.v211053

private theorem w321259 {K M : Type} [Field K] [Field M] (φ : K →+* M) (x : K⸨X⸩) :
    (x.map φ).order = x.order ∧ (x.map φ).leadingCoeff = φ x.leadingCoeff := by
  by_cases hx : x = 0
  · subst hx
    have h0 : (0 : K⸨X⸩).map φ = 0 := by ext; simp
    simp [h0]
  have hc : ∀ m, (x.map φ).coeff m = φ (x.coeff m) := fun _ => rfl
  have w713276 : x.map φ ≠ 0 := by
    intro h
    apply hx
    ext m
    have hm := congrArg (fun y => HahnSeries.coeff y m) h
    simpa [hc] using hm
  have w472461 : (x.map φ).order = x.order := by
    apply le_antisymm
    · apply HahnSeries.order_le_of_coeff_ne_zero
      rw [hc]
      exact (map_ne_zero φ).2 (mt HahnSeries.coeff_order_eq_zero.1 hx)
    · apply HahnSeries.order_le_of_coeff_ne_zero
      intro h
      apply mt HahnSeries.coeff_order_eq_zero.1 w713276
      rw [hc, h, map_zero]
  refine ⟨w472461, ?_⟩
  rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, w472461, hc]

private theorem w374565 {L E A A' M : Type} [Field L] [Field E] [Algebra L E] [AddCommGroup A']
    [Module L A'] [AddCommGroup M] [Module E M] (j : A → A') (d : A' → A →₀ L)
    (hd : ∀ a, ((d a).sum fun b l => l • j b) = a) (T : A' →+ M) (hT : ∀ (l : L) x, T (l • x) = algebraMap L E l • T x)
    (c : A' →₀ E) :
    ((Finsupp.linearCombination E (fun a => (d a).mapRange (algebraMap L E) (map_zero _)) c).sum
      fun b e => e • T (j b)) = c.sum fun a e => e • T a := by
  rw [← Finsupp.linearCombination_apply, ← Finsupp.linearCombination_apply]
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | single a e =>
    rw [Finsupp.linearCombination_single, map_smul, Finsupp.linearCombination_single]
    congr 1
    rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp)]
    conv_rhs => rw [← hd a]
    rw [map_finsuppSum]
    simp [hT]

theorem w976264 : w634705 := by
  intro F L E _ _ _ _ _ _ _ g n A A' j χ χ' v ι' μ hj hχ hdisc
  obtain ⟨hcoe, w477261⟩ := hj
  have w346052 : ∀ c : F, j (algebraMap F A c) = algebraMap L A' (algebraMap F L c) := by
    intro c
    apply Subtype.ext
    rw [hcoe]
    simp only [Subalgebra.coe_algebraMap, HahnSeries.algebraMap_apply']
    ext m
    by_cases h : m = 0 <;> simp [h]
  let ι : A →ₐ[F] E⸨X⸩ := AlgHom.mk ((ι' : A' →+* E⸨X⸩).comp j) (fun c => by
    change ι' (j (algebraMap F A c)) = _
    rw [w346052, AlgHom.commutes]
    simp [HahnSeries.algebraMap_apply', ← IsScalarTower.algebraMap_apply])
  have hι : ∀ f, ι f = ι' (j f) := fun _ => rfl
  have hrep : ∀ a : A', ∃ d : A →₀ L, (d.sum fun b l => l • j b) = a := fun a =>
    Finsupp.mem_span_range_iff_exists_finsupp.1 (w477261 ▸ Submodule.mem_top)
  choose d hd using hrep
  obtain ⟨hμ, w472461, hk⟩ := hdisc
  refine ⟨ι, hμ, fun f => ?_, fun k hk' => ?_⟩
  · obtain ⟨h1, h2⟩ := w472461 (j f)
    obtain ⟨w802905, w538570⟩ := w321259 (algebraMap F L) f.1
    rw [hcoe] at h1 h2
    exact ⟨by rw [hι, h1, w802905], by rw [hι, h2, w802905, w538570, ← IsScalarTower.algebraMap_apply]⟩
  · obtain ⟨c, f, hf, ho, hl, w573381, hc⟩ := hk k hk'
    refine ⟨Finsupp.linearCombination E (fun a => (d a).mapRange (algebraMap L E) (map_zero _)) c, f, ?_, ho, hl,
      w573381, fun i => ?_⟩
    · rw [hf]
      refine (w374565 j d hd (ι' : A' →+* E⸨X⸩).toAddMonoidHom (fun l x => ?_) c).symm
      change ι' (l • x) = algebraMap L E l • ι' x
      rw [Algebra.smul_def, map_mul, AlgHom.commutes, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
        HahnSeries.ofPowerSeries_C, HahnSeries.C_mul_eq_smul]
    · have h := w374565 j d hd ((algebraMap L E : L →+* E).toAddMonoidHom.comp
        (χ' i : A' →+* L).toAddMonoidHom) (fun l x => by simp [Algebra.smul_def]) c
      simp only [AddMonoidHom.comp_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, RingHom.coe_coe,
        smul_eq_mul] at h
      simp only [hχ]
      rw [h]
      exact hc i

end w439130.w705092.w494574.v211053
