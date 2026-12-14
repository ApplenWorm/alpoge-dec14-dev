import P.M58392

noncomputable section

namespace w439130.w285463

open w705092

namespace w435127

theorem w350332 {F : Type} [Field F] {μ : Fˣ} {Φ : LaurentSeries F ≃ₐ[F] LaurentSeries F}
    (hΦ : w541206.w575226 μ Φ) (y : LaurentSeries F) :
    (Φ y).order = y.order ∧ (Φ y).leadingCoeff = (μ : F) ^ y.order * y.leadingCoeff := by
  by_cases hy : y = 0
  · subst hy
    simp
  have h := hΦ y.order y (fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm)
  have hc : y.coeff y.order ≠ 0 := by
    rw [← HahnSeries.leadingCoeff_eq]
    exact fun h0 => hy (HahnSeries.leadingCoeff_eq_zero.1 h0)
  have w140745 : (Φ y).coeff y.order ≠ 0 := by
    rw [h.2]
    exact mul_ne_zero (Units.ne_zero _) hc
  have w713276 : Φ y ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero w140745
  have w472461 : (Φ y).order = y.order := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero w140745) ?_
    by_contra hlt
    have h0 := h.1 _ (not_le.1 hlt)
    rw [← HahnSeries.leadingCoeff_eq] at h0
    exact w713276 (HahnSeries.leadingCoeff_eq_zero.1 h0)
  refine ⟨w472461, ?_⟩
  rw [HahnSeries.leadingCoeff_eq, w472461, h.2, HahnSeries.leadingCoeff_eq, Units.val_zpow_eq_zpow_val]

end w435127

theorem w435127 : w380475 := by
  intro hB hA hK hF F K _ _ _ _ g w O j hO hG ht T I hI hW
  obtain ⟨V, φ, hfoc, J, w513829, hfin, w916552⟩ := hW
  have w028350 : w628572 g w.1 φ := hfoc.1
  obtain ⟨μ, Φ, hΦ, w768076, hex⟩ := hA F K g w O j hO hG ht V φ w028350
  have w545639 := (hF F K g w O j hO hG ht V φ hfoc).1
  have w387345 := (hK F K g w O j hO hG ht V φ w028350 φ.1 (by simp)).1
  have hPL := (hB.w160900 F K g j hG ht).1
  have hoff : ∀ f, w439130.w705092.Field.w096939 j f → j f ∈ w801563 j :=
    fun f hf => Algebra.subset_adjoin ⟨f, hf, rfl⟩
  let e0 : v911682 O φ.1 →ₐ[O] w801563 j :=
    { toFun := fun c => ⟨j c.1, hoff _ ((w545639 c.1).1 c.2).1⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp
      commutes' := fun r => Subtype.ext (j.commutes (r : F)) }
  have he0 : ∀ c, ((e0 c : w801563 j) : LaurentSeries F) = j c.1 := fun c => rfl
  have hinj : Function.Injective e0 := fun a b h =>
    Subtype.ext ((j : K →+* LaurentSeries F).injective (show j a.1 = j b.1 by rw [← he0, ← he0, h]))
  let e := AlgEquiv.ofInjective e0 hinj
  have he : ∀ c, ((e c : w801563 j) : LaurentSeries F) = j c.1 := fun c => rfl
  let ι : w801563 j →ₐ[F] LaurentSeries F :=
    (Φ : LaurentSeries F →ₐ[F] LaurentSeries F).comp (w801563 j).val
  have hι : ∀ a, ι a = Φ a.1 := fun a => rfl
  have w236528 : ∀ a : w801563 j, a ∈ e0.range ↔ ∀ m, w.1 ((ι a).coeff m) ≤ 1 := by
    intro a
    obtain ⟨f, hf, w741467⟩ := (hPL a.1).1 a.2
    rw [AlgHom.mem_range, hι, ← w741467]
    constructor
    · rintro ⟨c, hc⟩
      have hcf : c.1 = f :=
        (j : K →+* LaurentSeries F).injective (show j c.1 = j f by rw [← he0, hc, w741467])
      exact (w768076 f hf).1 (hcf ▸ ((w545639 c.1).1 c.2).2)
    · intro hb
      exact ⟨⟨f, (w545639 f).2 ⟨hf, (w768076 f hf).2 hb⟩⟩, Subtype.ext w741467⟩

  have hIJ : I.comap e0.range.val = J.map (e : v911682 O φ.1 →+* e0.range) := by
    have key : ∀ c, e c ∈ I.comap e0.range.val ↔ c ∈ J := fun c => by
      rw [Ideal.mem_comap, w513829]
      exact hI c.1 _ (he c).symm
    refine le_antisymm (fun b hb => ?_) (Ideal.map_le_iff_le_comap.2 fun c hc => (key c).2 hc)
    have hb' : e (e.symm b) ∈ I.comap e0.range.val := by rwa [e.apply_symm_apply]
    have := Ideal.mem_map_of_mem (e : v911682 O φ.1 →+* e0.range) ((key _).1 hb')
    simpa using this
  let q := Ideal.quotientEquivAlg J (I.comap e0.range.val) e hIJ
  have w477261 : Submodule.span F (e0.range : Set (w801563 j)) = ⊤ := by
    refine eq_top_iff.2 fun a _ => ?_
    obtain ⟨f, hf, w741467⟩ := (hPL a.1).1 a.2
    by_cases w029106 : f = 0
    · have : a = 0 := Subtype.ext (by rw [← w741467, w029106, map_zero]; rfl)
      rw [this]
      exact Submodule.zero_mem _
    obtain ⟨κ, L, _, _, _, ρ, hV, w018716, hcon, hgen, hnr, hfr⟩ := w028350
    let D : w439130.w705092.Field.v760493 F K g :=
      { w := w, O := O.toSubring, V := V, κ := κ, L := L, ρ := ρ, φ := φ,
        mem := fun a => ⟨hO a, hV a⟩, w069986 := w018716, constants := hcon, w236986 := ⟨hG, hgen⟩,
        regular := ⟨hnr, hfr⟩ }
    obtain ⟨c, hc⟩ := (hB.regular F K g D).2.2.1 f
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero, map_zero, Valuation.zero_iff] at hc
      exact w029106 hc
    have hf' : w439130.w705092.Field.w096939 j (algebraMap F K c⁻¹ * f) := fun P hP hy =>
      mul_mem (hP _) (hf P hP hy)
    have hV' : algebraMap F K c⁻¹ * f ∈ V := by
      rw [← ValuationSubring.valuation_le_one_iff, map_mul]
      rw [hc, ← map_mul, ← map_mul, inv_mul_cancel₀ hc0, map_one, map_one]
    have hx : e0 ⟨algebraMap F K c⁻¹ * f, (w545639 _).2 ⟨hf', hV'⟩⟩ ∈ e0.range := ⟨_, rfl⟩
    have hax : a = c • e0 ⟨algebraMap F K c⁻¹ * f, (w545639 _).2 ⟨hf', hV'⟩⟩ := by
      rw [Algebra.smul_def]
      apply Subtype.ext
      rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, he0, map_mul, j.commutes, ← mul_assoc,
        ← map_mul, mul_inv_cancel₀ hc0, map_one, one_mul, w741467]
    rw [hax]
    exact Submodule.smul_mem _ c (Submodule.subset_span hx)
  have := w387345
  refine ⟨ι, μ, O.toSubring, e0.range, ⟨μ.ne_zero, fun f => ?_, fun k hk => ?_⟩, hO, w236528, w477261,
    Algebra.Smooth.of_equiv e, Module.Finite.equiv q.toLinearEquiv,
    Algebra.FormallyUnramified.of_equiv q⟩
  · rw [hι, (w435127.w350332 hΦ f.1).1, (w435127.w350332 hΦ f.1).2]
    simp
  · obtain ⟨f, hf, w472461, hlc, -⟩ := hex k hk.1
    exact ⟨Φ (j f.1), Submodule.subset_span ⟨⟨j f.1, hoff _ hf⟩, rfl⟩, w472461, hlc,
      (w768076 f.1 hf).1 f.2⟩

end w439130.w285463
