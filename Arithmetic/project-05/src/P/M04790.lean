module
public import P.M26425

@[expose] public section

namespace w439130.V.w052580

open AlgebraicGeometry CategoryTheory

attribute [-instance] w596018.v398430

private lemma w983623 {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] (p : Ideal R) [hprime : p.IsPrime] {h : R} (h0 : h ≠ 0)
    (w062432 : (Ideal.span {h}).IsRadical) :
    ∃ (n : ℕ) (π : Fin n → R) (J : Finset (Fin n)) (g : R), g ∉ p ∧
      h = (∏ i ∈ J, π i) * g ∧ p = Ideal.span (Set.range π) ∧ p.height = n := by
  by_cases hp : p = ⊥
  · subst hp
    exact ⟨0, Fin.elim0, ∅, h, by simpa using h0, by simp, by simp,
      by simp [Ideal.height_bot]⟩
  obtain ⟨π, hπ'⟩ := Submodule.IsPrincipal.principal p
  have hπ : p = Ideal.span {π} := hπ'
  have hmax : p.IsMaximal := IsPrime.to_maximal_ideal hp
  have w581550 : ¬ IsField R := fun hf ↦ by
    let := hf.toField
    exact hp ((Ideal.eq_bot_or_top p).resolve_right hprime.ne_top)
  have w244452 : p.height = 1 := IsPrincipalIdealRing.height_eq_one_of_isMaximal p w581550
  have w452736 : π ≠ 0 := by
    rintro rfl
    exact hp (by rw [hπ]; simp)
  have w544724 : ¬ IsUnit π := fun hu ↦
    hprime.ne_top (by rw [hπ]; exact Ideal.span_singleton_eq_top.2 hu)
  have w477261 : p = Ideal.span (Set.range fun _ : Fin 1 ↦ π) := by
    rw [Set.range_const, hπ]
  by_cases hh : h ∈ p
  · rw [hπ, Ideal.mem_span_singleton] at hh
    obtain ⟨g, rfl⟩ := hh
    refine ⟨1, fun _ ↦ π, Finset.univ, g, ?_, by simp, w477261, by simp [w244452]⟩
    intro hg
    rw [hπ, Ideal.mem_span_singleton] at hg
    obtain ⟨c, rfl⟩ := hg
    have hc : c ≠ 0 := by
      rintro rfl
      simp at h0
    have hmem : π * c ∈ Ideal.span {π * (π * c)} :=
      w062432 ⟨2, Ideal.mem_span_singleton.2 ⟨c, by ring⟩⟩
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.1 hmem
    have w651705 : π * c * (π * d) = π * c * 1 := by linear_combination hd.symm
    exact w544724 (isUnit_of_dvd_one ⟨d, (mul_left_cancel₀ (mul_ne_zero w452736 hc) w651705).symm⟩)
  · exact ⟨1, fun _ ↦ π, ∅, h, hh, by simp, w477261, by simp [w244452]⟩

private lemma w631465 {X : Scheme} {U : X.Opens} (hU : IsAffineOpen U) {x : X}
    (hx : x ∈ U) (g : Γ(X, U)) :
    x ∈ X.basicOpen g ↔ g ∉ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
  let _ : Algebra Γ(X, U) (X.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hx⟩
  have := hU.isLocalization_stalk ⟨x, hx⟩
  rw [Scheme.mem_basicOpen X g x hx]
  exact IsLocalization.AtPrime.isUnit_to_map_iff (X.presheaf.stalk x) _ g

private lemma w999840 (w724196 : w552871) :
    (w097255 : w256029.functionField) ≠ 1 := by
  obtain ⟨e, he⟩ := w724196 0
  obtain ⟨⟨x, hx⟩⟩ := (inferInstance : Nonempty (w702092 0))
  intro h1
  have hX := he x hx
  have key : w256029.germToFunctionField (w702092 0) (e.symm (Polynomial.X - 1)) =
      w256029.germToFunctionField (w702092 0) 0 := by
    rw [← Scheme.algebraMap_germ_eq_germToFunctionField (X := w256029) hx, map_sub,
      map_one, map_sub, map_one, map_sub, map_one, hX, map_zero]
    simp [w793116, h1]
  have h2 := Scheme.germToFunctionField_injective w256029 (w702092 0) key
  rw [map_eq_zero_iff _ e.symm.injective] at h2
  exact Polynomial.X_sub_C_ne_zero (1 : ℚ) (by simpa using h2)

private lemma w119073 {A : Type*} [CommRing A] [Algebra ℚ A] (f : Fin 2 → A) :
    MvPolynomial.aeval f
        (MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 1 - MvPolynomial.X 0) :
          MvPolynomial (Fin 2) ℚ) = f 0 * f 1 * (f 1 - f 0) := by
  simp

private lemma w861825 (w724196 : w552871) (b : Fin 2) :
    w673851 b ≠ 0 := by
  have w846707 : (w097255 : w256029.functionField) ≠ 0 := w370215
  have w038255 := w999840 w724196
  have w354342 : w673851 b = w793116 0 / w793116 b *
      (w793116 1 / w793116 b) *
        (w793116 1 / w793116 b - w793116 0 / w793116 b) := by
    unfold w673851 w356589
    simp only [map_mul, map_sub, MvPolynomial.map_X]
    exact w119073 _
  have h1 : (w097255 : w256029.functionField) * (w097255 - 1) ≠ 0 :=
    mul_ne_zero w846707 (sub_ne_zero.2 w038255)
  have h2 : (w097255 : w256029.functionField)⁻¹ * (1 - w097255⁻¹) ≠ 0 :=
    mul_ne_zero (inv_ne_zero w846707) (sub_ne_zero.2 fun h ↦ w038255 (inv_eq_one.1 h.symm))
  intro hz
  rw [hz] at w354342
  fin_cases b
  · simp only [w793116, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, div_one, one_mul] at w354342
    exact h1 w354342.symm
  · simp only [w793116, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, div_self w846707, one_div, mul_one] at w354342
    exact h2 w354342.symm

theorem w774664 : w971443 := by
  intro w724196 heq y
  obtain ⟨b, hb⟩ : ∃ b, y ∈ (w337898 b).1 :=
    (w474828 y).elim (fun h ↦ ⟨0, h⟩) fun h ↦ ⟨1, h⟩
  obtain ⟨e, -⟩ := w724196 b
  obtain ⟨h, w547959, w732136⟩ := heq b
  have h0 : h ≠ 0 := by
    rintro rfl
    have := w732136 y hb
    rw [map_zero, map_zero] at this
    exact w861825 w724196 b this.symm
  have w416294 : IsAffineOpen (w337898 b).1 := (w337898 b).2
  have e' : Γ(w256029, (w337898 b).1) ≃+* Polynomial ℚ := e
  have : IsDomain Γ(w256029, (w337898 b).1) :=
    e'.toMulEquiv.isDomain (Polynomial ℚ)
  have : IsPrincipalIdealRing Γ(w256029, (w337898 b).1) :=
    IsPrincipalIdealRing.of_surjective e'.symm e'.symm.surjective
  let h' : Γ(w256029, (w337898 b).1) := h
  have w198378 : w380778.ideal (w337898 b) = Ideal.span {h'} := w547959
  have w918091 : h' ≠ 0 := h0
  have w062432 : (Ideal.span {h'}).IsRadical := by
    rw [← w198378, w380778, Scheme.IdealSheafData.vanishingIdeal_ideal]
    exact PrimeSpectrum.isRadical_vanishingIdeal _
  obtain ⟨n, π, J, g, hg, hh, hp, hn⟩ :=
    w983623 (w416294.primeIdealOf ⟨y, hb⟩).asIdeal w918091 w062432
  have hy : y ∈ w256029.basicOpen g := (w631465 w416294 hb g).2 hg
  let res := w256029.presheaf.map (homOfLE (w256029.basicOpen_le g)).op
  let _ : Algebra Γ(w256029, (w337898 b).1) (w256029.presheaf.stalk y) :=
    TopCat.Presheaf.algebra_section_stalk w256029.presheaf ⟨y, hb⟩
  have hloc := w416294.isLocalization_stalk ⟨y, hb⟩
  have hy' : y ∈ (w256029.affineBasicOpen g).1 := hy
  refine ⟨w256029.affineBasicOpen g, hy', n, fun i ↦ res (π i), J, ⟨?_, ?_⟩, ?_⟩
  · have w829217 : (fun i ↦ w256029.presheaf.germ _ y hy' (res (π i))) =
        algebraMap Γ(w256029, (w337898 b).1) (w256029.presheaf.stalk y) ∘
          π := by
      funext i
      exact w256029.presheaf.germ_res_apply _ _ _ _
    rw [w829217, Set.range_comp, ← Ideal.map_span, ← hp,
      IsLocalization.AtPrime.map_eq_maximalIdeal]
  · rw [IsLocalization.AtPrime.ringKrullDim_eq_height (w416294.primeIdealOf ⟨y, hb⟩).asIdeal
      (w256029.presheaf.stalk y), hn]
    rfl
  · rw [← w380778.map_ideal_basicOpen (w337898 b) g, w198378, Ideal.map_span,
      Set.image_singleton, hh, map_mul, map_prod]
    exact Ideal.span_singleton_mul_right_unit
      (w256029.toRingedSpace.isUnit_res_basicOpen g) _

end w439130.V.w052580
