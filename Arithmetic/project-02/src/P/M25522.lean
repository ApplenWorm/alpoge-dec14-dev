import P.M58238

noncomputable section

namespace w439130.w285463.v861911



open scoped LaurentSeries

namespace w130317

lemma w671704 {F : Type} [Field F] (f : F⸨X⸩) (n : ℤ) :
    (LaurentSeries.derivative F f).coeff n = (n + 1) • f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Ring.choose_one_right,
    Nat.cast_one]

lemma w638457 {F : Type} [Field F] (f : F⸨X⸩) (hf : 0 ≤ f.order) :
    0 ≤ (LaurentSeries.derivative F f).order := by
  by_cases h : LaurentSeries.derivative F f = 0
  · simp [h]
  rw [HahnSeries.le_order_iff_forall h]
  intro n hn
  rw [w671704]
  rcases lt_or_eq_of_le (show n + 1 ≤ 0 by omega) with h1 | h1
  · rw [HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le h1 hf), smul_zero]
  · rw [h1, zero_smul]

lemma w556207 {F : Type} [Field F] (f : F⸨X⸩) (hf : f.order = 1) :
    LaurentSeries.derivative F f ≠ 0 ∧ (LaurentSeries.derivative F f).order = 0 := by
  have w713276 : f ≠ 0 := by
    rintro rfl
    simp at hf
  have hc : (LaurentSeries.derivative F f).coeff 0 ≠ 0 := by
    rw [w671704, zero_add, one_smul, ← hf]
    exact fun h => w713276 (HahnSeries.coeff_order_eq_zero.1 h)
  have h0 : LaurentSeries.derivative F f ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hc
  exact ⟨h0, le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hc)
    (w638457 f (by rw [hf]; norm_num))⟩

end w130317

theorem w130317 : w707287 := by
  intro g F _ _ C x τ hτ
  obtain ⟨j, hj⟩ := (g.w532696 F C).1 x
  have w472461 : (j τ).order = 1 := ((g.w720255 F C x j hj).1 τ).1 hτ
  have hff := (g.words' F C).1
  have hmem : ∀ f, f ∈ w461946 x.v903378 ↔ 0 ≤ (j f).order := fun f => (hj.2 f).symm
  have w592256 : Transcendental F τ := by
    intro halg
    obtain ⟨c, hc⟩ := hff.2 τ halg
    have h0 : (j τ).order = 0 := by
      rw [← hc, AlgHom.commutes, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply, HahnSeries.ofPowerSeries_C]
      exact HahnSeries.order_C
    omega
  refine ⟨w592256, (hmem τ).2 (by rw [w472461]; norm_num), fun f hf => ?_⟩
  obtain ⟨s, hs⟩ :=
    ((g.w438470 F C 1).2 τ w592256).1.2 (v440608 F 1 (KaehlerDifferential.D F C.field f))
  have hD :
      KaehlerDifferential.D F C.field f = s • KaehlerDifferential.D F C.field τ := by
    have h := congrArg
      (PiTensorProduct.subsingletonEquiv (R := C.field) (s := fun _ : Fin 1 => Ω[C.field⁄F]) 0) hs
    simpa [v440608] using h.symm
  refine ⟨s, ?_, hD⟩
  have hch := g.chain F C.field hff j τ 1 ⟨τ, w472461⟩ w592256 one_pos
  have hds := (hch.2 f s).1 hD
  obtain ⟨w579870, w227239⟩ := w130317.w556207 (j τ) w472461
  rw [hmem]
  by_cases hjs : j s = 0
  · rw [hjs]
    simp
  have hfd := w130317.w638457 (j f) ((hmem f).1 hf)
  rw [hds, HahnSeries.order_mul hjs w579870, w227239, add_zero] at hfd
  exact hfd

end w439130.w285463.v861911
