import P.M65371

noncomputable section

namespace w439130.w285463

open w705092

namespace w264294

theorem v485645 {K Ω : Type} [Field K] [Field Ω] (C : Subring K) (χ : C →+* Ω)
    (hχ : Function.Surjective χ) (w : ValuationSubring Ω) (hC : w358198) :
    ∃ P W : ValuationSubring K, (∀ b : C, b.1 ∈ P) ∧
      (∀ b : C, P.valuation b.1 < 1 ↔ χ b = 0) ∧
      (∀ f ∈ P, ∀ b : C, P.valuation (b.1 - f) < 1 → χ b ∈ w → f ∈ W) ∧
      ∀ f ∈ P, ∀ b : C, P.valuation (b.1 - f) < 1 → w.valuation (χ b) < 1 →
        W.valuation f < 1 := by
  obtain ⟨P, w095606, hI⟩ := Ideal.image_subset_nonunits_valuationSubring (RingHom.ker χ)
    (RingHom.ker_ne_top χ)
  have w441061 : ∀ b : C, χ b = 0 → P.valuation b.1 < 1 := fun b hb =>
    (ValuationSubring.mem_nonunits_iff P).1 (hI ⟨b, RingHom.mem_ker.2 hb, rfl⟩)
  let w039903 : C →+* IsLocalRing.ResidueField P :=
    (IsLocalRing.residue P).comp (Subring.inclusion w095606)
  have w749410 : RingHom.ker χ ≤ RingHom.ker w039903 := by
    intro b hb
    rw [RingHom.mem_ker] at hb ⊢
    simp only [w039903, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff]
    exact (ValuationSubring.valuation_lt_one_iff P _).2 (w441061 b hb)
  let ι : Ω →+* IsLocalRing.ResidueField P := χ.liftOfSurjective hχ ⟨w039903, w749410⟩
  have hι : ∀ b : C, ι (χ b) = IsLocalRing.residue P ⟨b.1, w095606 b.2⟩ := fun b =>
    χ.liftOfRightInverse_comp_apply _ _ ⟨w039903, w749410⟩ b
  obtain ⟨Q, hQ, hloc⟩ := IsLocalRing.exists_factor_valuationRing (ι.comp w.subtype)
  obtain ⟨h0, W, -, hW⟩ :=
    hC K _ P (IsLocalRing.residue P) Q IsLocalRing.residue_surjective
  have hres : ∀ f (hf : f ∈ P) (b : C), P.valuation (b.1 - f) < 1 →
      IsLocalRing.residue P ⟨f, hf⟩ = ι (χ b) := by
    intro f hf b hbf
    rw [hι, ← sub_eq_zero, ← map_sub, h0]
    show P.valuation (f - b.1) < 1
    rwa [Valuation.map_sub_swap]
  refine ⟨P, W, fun b => w095606 b.2, fun b => ⟨fun h => ?_, w441061 b⟩, ?_, ?_⟩
  · have h1 : ι (χ b) = 0 := by
      rw [hι, h0]
      exact h
    exact (map_eq_zero ι).1 h1
  · intro f hf b hbf hb
    refine (hW ⟨f, hf⟩).1.2 ?_
    rw [hres f hf b hbf]
    exact hQ ⟨χ b, hb⟩
  · intro f hf b hbf hb
    have hb' : χ b ∈ w := (ValuationSubring.valuation_le_one_iff w _).1 hb.le
    have w784762 : f ∈ W := (hW ⟨f, hf⟩).1.2 (by rw [hres f hf b hbf]; exact hQ ⟨χ b, hb'⟩)
    refine lt_of_le_of_ne ((W.valuation_le_one_iff f).2 w784762) fun h1 => ?_
    have h2 := (hW ⟨f, hf⟩).2.1 h1
    rw [hres f hf b hbf] at h2
    have hu : IsUnit ((ι.comp w.subtype).codRestrict Q.toSubring hQ ⟨χ b, hb'⟩) :=
      (ValuationSubring.valuation_eq_one_iff Q _).2 h2
    have h3 := (ValuationSubring.valuation_eq_one_iff w _).1 (IsLocalHom.map_nonunit _ hu)
    exact (ne_of_lt hb) h3

end w264294

theorem w264294 : w955533 := by
  intro _ _ hComp w143018 w289747 w566207 M Γ Γ' Q Q' A A' ψ Ω _ χ w hA hA' hψ hχ w986078 hπ hw hw'
  obtain ⟨P, W, w095606, w441061, hmem, hlt⟩ :=
    w264294.v485645 (v911682 M.F ψ⁻¹).toSubring χ hχ w hComp
  have w807590 : ∀ c : M.F, algebraMap M.F M.K c ∈ v911682 M.F ψ⁻¹ := fun c =>
    (v911682 M.F ψ⁻¹).algebraMap_mem c
  have w699183 : ∀ a : M.O, algebraMap M.O M.K a ∈ v911682 M.F ψ⁻¹ := fun a => by
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K]
    exact w807590 _
  have w190408 : Over M.F P := fun c => w095606 ⟨_, w807590 c⟩
  have w203848 : ψ⁻¹ ∈ v911682 M.F ψ⁻¹ := by
    show IsIntegral (Algebra.adjoin M.F {ψ⁻¹}) ψ⁻¹
    exact isIntegral_algebraMap (R := Algebra.adjoin M.F {ψ⁻¹}) (A := M.K)
      (x := ⟨ψ⁻¹, Algebra.subset_adjoin (Set.mem_singleton _)⟩)
  have w774950 : ψ ≠ 0 := fun h => hψ (h ▸ isAlgebraic_zero)
  have hPi : P.valuation ψ⁻¹ < 1 := (w441061 ⟨ψ⁻¹, w203848⟩).2 (w986078 ⟨ψ⁻¹, w203848⟩ rfl)
  have hL : ∀ x, ψ * x ∈ P → P.valuation x < 1 := fun x hx => by
    have e : x = ψ⁻¹ * (ψ * x) := by rw [inv_mul_cancel_left₀ w774950]
    rw [e, map_mul]
    exact mul_lt_one_of_lt_of_le hPi ((P.valuation_le_one_iff _).2 hx)
  have w524576 : ψ ∉ P := fun h => by
    have h1 := mul_lt_one_of_lt_of_le hPi ((P.valuation_le_one_iff _).2 h)
    rw [← map_mul, inv_mul_cancel₀ w774950, map_one] at h1
    exact lt_irrefl _ h1
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible M.O
  have w169334 : ϖ ∈ IsLocalRing.maximalIdeal M.O := by
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ]
    exact Ideal.mem_span_singleton_self ϖ
  have w865442 : algebraMap M.O M.F ϖ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective M.O M.F)).2 hϖ.ne_zero
  have key : ∀ (Γ₀ : w233111 M) Q₀ (B : Subalgebra M.O M.K), w214054 Γ₀ Q₀ B →
      (∀ b, ∀ a ∈ B, w138053 ψ B (b.1 - a) → χ b ∈ w) →
        w685947 W (B : Set M.K) := by
    intro Γ₀ Q₀ B hB w573568
    have w638418 : (B : Set M.K) ⊆ P := by
      intro f hf
      by_contra hfP
      have hsub : ¬ (B : Set M.K) ⊆ P := fun h => hfP (h hf)
      obtain ⟨b, w532205, w307406, hout⟩ := (w566207 M Γ₀ Q₀ B ψ hB hψ).2 0 1
        (algebraMap M.O M.F ϖ)⁻¹ one_ne_zero (by rw [one_smul]; exact B.zero_mem)
      have h1 := hL _ (hout P w190408 hsub w524576)
      have h2 := w573568 ⟨b, w532205⟩ 0 B.zero_mem w307406
      let w436532 : v911682 M.F ψ⁻¹ := ⟨_, w807590 (algebraMap M.O M.F ϖ)⁻¹⟩
      let w919333 : v911682 M.F ψ⁻¹ := ⟨_, w699183 ϖ⟩
      have h3 : χ (⟨b, w532205⟩ - w436532) = 0 := (w441061 (⟨b, w532205⟩ - w436532)).1 h1
      rw [map_sub, sub_eq_zero] at h3
      have h5 : w.valuation (χ w919333) < 1 := hπ w919333 ϖ w169334 rfl
      have w911673 : w919333 * w436532 = 1 := by
        apply Subtype.ext
        show algebraMap M.O M.K ϖ * algebraMap M.F M.K (algebraMap M.O M.F ϖ)⁻¹ = 1
        rw [IsScalarTower.algebraMap_apply M.O M.F M.K, ← map_mul, mul_inv_cancel₀ w865442,
          map_one]
      have h7 := mul_lt_one_of_lt_of_le h5 ((w.valuation_le_one_iff _).2 (h3 ▸ h2))
      rw [← map_mul, ← map_mul, w911673, map_one, map_one] at h7
      exact lt_irrefl _ h7
    obtain ⟨⟨t, ht⟩, w012235⟩ := w289747 M Γ₀ Q₀ B ψ hB hψ
    have w739831 : (B : Set M.K) ⊆ W := by
      intro f hf
      obtain ⟨b, w532205, w307406, -⟩ := (w566207 M Γ₀ Q₀ B ψ hB hψ).2 f 1 0 one_ne_zero
        (by rw [one_smul]; exact hf)
      exact hmem f (w638418 hf) ⟨b, w532205⟩ (hL _ (w307406 P w190408 w638418 w524576)) (w573568 ⟨b, w532205⟩ f hf w307406)
    refine (w012235 t ht).2.2 W w739831 ?_ ?_
    · obtain ⟨c, hc, w536415⟩ := (ht.2 t ht.1).2 ⟨1, B.one_mem, (mul_one t).symm⟩
      have hcF : algebraMap M.O M.F c ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective M.O M.F)).2 hc
      have w880379 : ψ * t ∈ P := by
        have e : ψ * t = algebraMap M.F M.K (algebraMap M.O M.F c)⁻¹ * c • (t * ψ) := by
          rw [Algebra.smul_def, IsScalarTower.algebraMap_apply M.O M.F M.K, ← mul_assoc,
            ← map_mul, inv_mul_cancel₀ hcF, map_one, one_mul, mul_comm]
        rw [e]
        exact P.mul_mem _ _ (w190408 _) (w638418 w536415)
      refine hlt t (w638418 ht.1) 0 ?_ ?_
      · show P.valuation (0 - t) < 1
        rw [zero_sub, Valuation.map_neg]
        exact hL t w880379
      · show w.valuation (χ 0) < 1
        rw [map_zero, map_zero]
        exact zero_lt_one
    · intro a ha
      refine hlt _ (w095606 ⟨_, w699183 a⟩) ⟨_, w699183 a⟩ ?_ (hπ ⟨_, w699183 a⟩ a ha rfl)
      show P.valuation (algebraMap M.O M.K a - algebraMap M.O M.K a) < 1
      rw [sub_self, map_zero]
      exact zero_lt_one
  exact (w143018 M Γ Γ' Q Q' A A' hA hA').1 W (key Γ Q A hA hw) (key Γ' Q' A' hA' hw')

end w439130.w285463
