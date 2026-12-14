module
public import P.M32837

@[expose] public section

noncomputable section
namespace w439130.w966260.w930355
open w439130.w966260.Core MvPolynomial w304926

theorem w201744 : w151318 := by
  intro hS X b₀ b n s d F _ _ x₀ σ t 𝔽 S f R 𝓜 hF hn hP hH hδ hx hζ
  have mon : ∀ y : w658516 s, (minpoly (w222586 s) y).Monic := fun y => minpoly.monic (integralClosure.isIntegral y)
  obtain ⟨L, fin, w670872, card, root, emb⟩ := hS F ((minpoly (w222586 s) 𝔽.Θ).map (aeval t).toRingHom)
    ((mon _).map _).ne_zero
  have w086941 : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := fin }
  obtain ⟨χ₀, hχ₀⟩ : ∃ χ₀ : w222586 s →+* ℂ, χ₀ = 𝔽.χ.comp v671116 := ⟨_, rfl⟩
  have w137746 : (algebraMap ℚ ℂ).comp (aeval t).toRingHom = χ₀ :=
    MvPolynomial.ringHom_ext (fun a => by rw [eq_intCast, map_intCast, map_intCast]) fun i => by
      rw [hχ₀, RingHom.comp_apply, RingHom.comp_apply, 𝔽.hχ]
      simp
  have eL : (algebraMap L ℂ).comp (aeval fun i => (t i : L)).toRingHom = χ₀ :=
    MvPolynomial.ringHom_ext (fun a => by rw [eq_intCast, map_intCast, map_intCast]) fun i => by
      rw [hχ₀, RingHom.comp_apply, RingHom.comp_apply, 𝔽.hχ]
      simp
  have inj := (algebraMap L ℂ).injective
  have w358629 : ∀ (q : Polynomial (w222586 s)) (y : L),
      algebraMap L ℂ (q.eval₂ (aeval fun i => (t i : L)).toRingHom y) = q.eval₂ χ₀ (algebraMap L ℂ y) := fun q y => by
    rw [Polynomial.hom_eval₂, eL]
  have w868713 : ∀ q : Polynomial (w222586 s), 𝔽.χ (Polynomial.aeval 𝔽.Θ q) = q.eval₂ χ₀ (𝔽.χ 𝔽.Θ) := fun q => by
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, hχ₀]
  have w728843 : ∀ z : ℂ, (minpoly (w222586 s) 𝔽.Θ).eval₂ χ₀ z = 0 → ∃ y : L, algebraMap L ℂ y = z := fun z hz =>
    ⟨⟨z, root z (by rwa [Polynomial.aeval_def, Polynomial.eval₂_map, w137746])⟩, rfl⟩
  have w579066 : (minpoly (w222586 s) 𝔽.Θ).eval₂ χ₀ (𝔽.χ 𝔽.Θ) = 0 := by rw [← w868713, minpoly.aeval, map_zero]
  obtain ⟨ϑ, w370961⟩ := w728843 _ w579066
  have w926911 : aeval t R.dl ≠ 0 := ne_zero_of_dvd_ne_zero hδ (map_dvd _ R.ne.2)
  have ne : ∀ {P : w222586 s}, aeval t P ≠ 0 → χ₀ P ≠ 0 := fun h => w137746 ▸ (map_ne_zero (algebraMap ℚ ℂ)).2 h
  have w653921 : algebraMap L ℂ (aeval (fun i => (t i : L)) R.dl) = χ₀ R.dl := DFunLike.congr_fun eL _
  have w444354 : aeval (fun i => (t i : L)) R.dl ≠ 0 := fun h => ne w926911 (by rw [← w653921, h, map_zero])
  have sep := R.sep 𝔽.χ (by have := ne hδ; rwa [hχ₀] at this)
  rw [← hχ₀] at sep
  have w320258 : (minpoly (w222586 s) 𝔽.Θ).eval₂ (aeval fun i => (t i : L)).toRingHom ϑ = 0 :=
    inj (by rw [w358629, w370961, w579066, map_zero])
  have val : ∀ φ, aeval (fun i => (t i : L)) R.dl * 𝓜.val Empty.elim t ϑ φ =
      (R.el φ).eval₂ (aeval fun i => (t i : L)).toRingHom ϑ := fun φ => by
    rw [v827334.val, hP.el, hP.dl, w879174, w302548, mul_div_cancel₀ _ w444354]
  have w809206 : ∀ φ (y : w658516 s) (g : ℤ), (g : w384117 s) * f φ = y →
      g * algebraMap L ℂ (𝓜.val Empty.elim t ϑ φ) = 𝔽.χ y := fun φ y g h => by
    have h1 : (g : w658516 s) * Polynomial.aeval 𝔽.Θ (R.el φ) = v671116 R.dl * y := Subtype.ext (by
      rw [MulMemClass.coe_mul, MulMemClass.coe_mul, SubringClass.coe_intCast, ← R.rel, ← h, mul_left_comm])
    have h2 := congrArg 𝔽.χ h1
    have h3 : 𝔽.χ (v671116 R.dl) = χ₀ R.dl := by rw [hχ₀, RingHom.comp_apply]
    rw [map_mul, map_mul, map_intCast, w868713, ← w370961, ← w358629, ← val, map_mul, w653921, h3, mul_left_comm] at h2
    exact mul_left_cancel₀ (ne w926911) h2
  have split : ∀ q : Polynomial (w222586 s), (∀ z, (q.map χ₀).IsRoot z → ∃ y : L, algebraMap L ℂ y = z) →
      ((q.map (rename .inr).toRingHom).map (w294026 Empty.elim fun i => (t i : L))).Splits := fun q h => by
    rw [Polynomial.map_map, w872022]
    refine Polynomial.Splits.of_splits_map (algebraMap L ℂ) (IsAlgClosed.splits _) fun z hz => h z ?_
    rw [Polynomial.map_map, eL] at hz
    exact Polynomial.isRoot_of_mem_roots hz
  obtain ⟨Γ, hΓ, -, w573381⟩ := w836630 R w444354.isUnit w320258 val
  let e : (F →ₐ[ℚ] ℂ) ≃ (F →ₐ[ℚ] L) :=
    { toFun := fun τ => τ.codRestrict L.toSubalgebra (emb τ)
      invFun := fun τ => L.val.comp τ
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨L, inferInstance, w086941, w670872, σ.trans e, ϑ, Γ, ⟨hH, ?_, fun φ => ?_, ?_, ⟨?_, fun φ => ?_⟩, ?_⟩, hΓ, w573381,
    fun i => inj ?_, IsPrimitiveRoot.of_map_of_injective (f := algebraMap L ℂ) ?_ inj⟩
  · rwa [hP.dl, w302548]
  · rw [hP.mp, Polynomial.map_map, w872022, ← Polynomial.separable_map (algebraMap ℚ ℂ), Polynomial.map_map, w137746]
    exact (sep φ).1
  · refine card.trans ((Nat.factorial_le ?_).trans hn)
    exact Nat.add_le_add (Polynomial.natDegree_map_le.trans 𝔽.hΘ.2) hF.le
  · rw [hP.W]
    exact split _ fun z hz => w728843 z (by rwa [Polynomial.IsRoot, Polynomial.eval_map] at hz)
  · rw [hP.mp]
    refine split _ fun z hz => ?_
    obtain ⟨u, hu, rfl⟩ := (sep φ).2 z hz
    obtain ⟨y, rfl⟩ := w728843 u (by rwa [Polynomial.IsRoot, Polynomial.eval_map] at hu)
    exact ⟨_, w358629 _ y⟩
  · rwa [hP.W, w879174]
  · have w586492 : (𝔽.g₀ : w384117 s) ≠ 0 := Int.cast_ne_zero.2 𝔽.hg.1
    have h1 := w809206 (w132744 i) (𝔽.y i) 𝔽.g₀ (by
      rw [hx, w647568.conj]
      push_cast
      exact mul_div_cancel₀ _ w586492)
    rw [(𝔽.hy i).2.2] at h1
    exact mul_left_cancel₀ (Int.cast_ne_zero.2 𝔽.hg.1) h1
  · have h1 := w809206 w354657 𝔽.ζ 1 (by rw [hζ, Int.cast_one, one_mul]; rfl)
    rw [Int.cast_one, one_mul] at h1
    exact h1 ▸ 𝔽.hζ.2.2

end w439130.w966260.w930355
