import P.M83199

noncomputable section

open NumberField MvPolynomial Matrix
open scoped LaurentSeries

namespace w439130.w705092.w151119.w202054
open w541206 w541206.v476208

private def w873683 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') : R⸨X⸩ →+* R'⸨X⸩ where
  toFun y := y.map φ
  map_one' := HahnSeries.map_one φ.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul φ.toNonUnitalRingHom
  map_zero' := by ext; simp
  map_add' y z := by ext; simp

private theorem w206328 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (y : R⸨X⸩) :
    w873683 φ y = y.map φ := rfl

private theorem v485978 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (a : R) :
    (algebraMap R R⸨X⸩ a).map φ = algebraMap R' R'⸨X⸩ (φ a) := by
  rw [w752861, w752861]
  ext n
  simp [HahnSeries.coeff_single]
  split_ifs <;> simp

private theorem w357583 {R : Type} [CommRing R] (y : R⸨X⸩) : y.map (RingHom.id R) = y := by
  ext; simp

private theorem v776502 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (M : Matrix (Fin 3) (Fin 3) R)
    (X₀ : Fin 3 → R⸨X⸩) (i : Fin 3) :
    (((M.map (algebraMap R R⸨X⸩)) *ᵥ X₀) i).map φ =
      (((M.map φ).map (algebraMap R' R'⸨X⸩)) *ᵥ fun j => (X₀ j).map φ) i := by
  rw [← w206328]
  simp only [mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, w206328, v485978]

theorem w759540 (w134777 : w226772) {δ : ℕ} {R R' : Type} [CommRing R] [CommRing R'] {G : w042895 R}
    {X : Fin 3 → R⸨X⸩} (h : w747219 δ G X) (φ : R →+* R') :
    w747219 δ (map φ G) (fun i => (X i).map φ) := by
  obtain ⟨hG, w387345, hc, h0, h1, ρ, hb⟩ := h
  refine ⟨hG.map φ, ?_, ?_, ?_, ?_, ?_⟩
  · intro L _ σ x hx hd
    apply w387345 L (σ.comp φ) x
    · rwa [eval₂_map] at hx
    · intro i
      have := hd i
      rwa [pderiv_map, eval₂_map] at this
  · rw [coeff_map, hc, map_one]
  · ext n
    simp [h0, HahnSeries.coeff_single]
  · ext n
    simp [h1, HahnSeries.coeff_one]
  · refine ⟨ρ.map φ, ?_⟩
    have := ((w134777 δ R G hG).2 _ X ρ hb).2.1 R' φ
    convert this using 2
    funext i
    fin_cases i <;> simp

private theorem w983326 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (M : Matrix (Fin 3) (Fin 3) R)
    (c : R) (G : w042895 R) :
    map φ (C c * aeval (M.map C *ᵥ MvPolynomial.X) G) =
      C (φ c) * aeval ((M.map φ).map C *ᵥ MvPolynomial.X) (map φ G) := by
  rw [map_mul, map_C]
  congr 1
  rw [← bind₁, map_bind₁]
  change bind₁ _ _ = bind₁ _ _
  congr 2
  funext i
  simp [mulVec, dotProduct, map_sum]

private theorem w992733 {E : Type} [CommRing E] (A : Subalgebra E E⸨X⸩) (N : Matrix (Fin 3) (Fin 3) E)
    (v : Fin 3 → E⸨X⸩) (c : E⸨X⸩) (h : ∀ j, c * v j ∈ A) (i : Fin 3) :
    c * ((N.map (algebraMap E E⸨X⸩)) *ᵥ v) i ∈ A := by
  simp only [mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum]
  exact A.sum_mem fun j _ => by rw [mul_left_comm]; exact A.mul_mem (A.algebraMap_mem _) (h j)

theorem w195457 (w134777 : w226772) (position : v612951) {δ : ℕ} {F : Type} [Field F]
    [CharZero F] (G : w042895 F) (x : Fin 3 → F) (hG : G.IsHomogeneous δ) (w387345 : w209013 G) (hx : eval x G = 0)
    (hx0 : x ≠ 0) :
    ∃ (G₀ : w042895 F) (X₀ X : Fin 3 → F⸨X⸩) (ρ : F⸨X⸩) (l : Fin 3 → F), w747219 δ G₀ X₀ ∧ w863326 G x X ρ ∧
      ∑ i, l i * x i = 0 ∧ ∑ i, l i • X i ≠ 0 ∧
      ∀ (E : Type) [Field E] (φ : F →+* E), v110816 (fun i => (X i).map φ) = v110816 (fun i => (X₀ i).map φ) ∧
        ∀ c : E⸨X⸩, (∀ i, c * (X₀ i).map φ ∈ v110816 (fun i => (X₀ i).map φ)) →
          ∀ i, c * (X i).map φ ∈ v110816 (fun i => (X₀ i).map φ) := by
  have hunit : ∃ i, IsUnit (x i) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx0
    exact ⟨i, isUnit_iff_ne_zero.2 hi⟩
  have w618006 : IsUnit (((δ + 2).factorial : ℕ) : F) :=
    isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
  obtain ⟨M, c, X₀, w006910, hpos⟩ := position δ F G x hG w387345 hx hunit w618006
  have hG₀ := hpos.1
  obtain ⟨ρ₀, hb₀⟩ := hpos.2.2.2.2.2
  obtain ⟨-, ρ, hb⟩ := ((w134777 δ F _ hG₀).2 _ X₀ ρ₀ hb₀).2.2.2.1 M c G rfl
  rw [w006910] at hb
  refine ⟨_, X₀, _, ρ, fun i => (M⁻¹ : GL (Fin 3) F).1 0 i, hpos, hb, ?_, ?_, ?_⟩
  · rw [← w006910]
    change ((M⁻¹ : GL (Fin 3) F).1 *ᵥ (M.1 *ᵥ ![0, 1, 0])) 0 = 0
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
    simp
  · simp_rw [w075639]
    change (((M⁻¹ : GL (Fin 3) F).1.map (algebraMap F F⸨X⸩)) *ᵥ (M.1.map (algebraMap F F⸨X⸩) *ᵥ X₀)) 0 ≠ 0
    rw [mulVec_mulVec, ← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec,
      hpos.2.2.2.1]
    exact HahnSeries.single_ne_zero one_ne_zero
  · intro E _ φ
    have hX : (fun i => ((M.1.map (algebraMap F F⸨X⸩) *ᵥ X₀) i).map φ) =
        ((M.1.map φ).map (algebraMap E E⸨X⸩)) *ᵥ fun j => (X₀ j).map φ := funext (v776502 φ M.1 X₀)
    rw [hX]
    have w543177 := w759540 w134777 hpos φ
    obtain ⟨w077132, w639603⟩ := w543177.2.2.2.2.2
    rw [w983326] at w639603 w543177
    have hM : (Matrix.GeneralLinearGroup.map φ M).1 = M.1.map φ := rfl
    have hc : ((Units.map (φ : F →* E) c : Eˣ) : E) = φ c := rfl
    have w365541 : C (φ c) * aeval ((M.1.map φ).map C *ᵥ MvPolynomial.X) (map φ G) =
        C ((Units.map (φ : F →* E) c : Eˣ) : E) *
          aeval ((Matrix.GeneralLinearGroup.map φ M).1.map C *ᵥ MvPolynomial.X) (map φ G) := by
      rw [hM, hc]
    have hreg := (((w134777 δ E _ w543177.1).2 _ _ w077132 w639603).2.2.2.1 (Matrix.GeneralLinearGroup.map φ M)
      (Units.map (φ : F →* E) c) (map φ G) w365541).1
    rw [hM] at hreg
    refine ⟨hreg, ?_⟩
    intro c' hc' i
    rw [v776502 φ M.1 X₀ i]
    exact w992733 (v110816 fun j => (X₀ j).map φ) (M.1.map φ) (fun j => (X₀ j).map φ) c' hc' i

theorem w351362 (w134777 : w226772) (w003732 : w845435) (w105413 : w051943)
    {δ : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsLocalRing O] {G₀ : w042895 O} {X₀ : Fin 3 → O⸨X⸩}
    (h : w747219 δ G₀ X₀) :
    ∃ D : w569116 O (w236986 δ), D.v225906 ∧ D.w184541 (fun _ : Unit => 1) ∧
      ∀ (R' : Type) [CommRing R'] [IsDomain R'] (φ : O →+* R'), (D.map φ).ring = v110816 fun i => (X₀ i).map φ := by
  obtain ⟨D, hD, w633072⟩ := w003732 δ O G₀ X₀ h
  refine ⟨D, hD, ?_, w633072⟩
  intro L _ _ ρ
  rw [w633072 L ρ]
  simp only [map_one, ne_eq, one_ne_zero, not_false_eq_true, exists_const, true_iff]
  exact (w105413 δ L _ _ (w759540 w134777 h ρ)).1 ‹_›

theorem w037524 (cells : v174840) (w134777 : w226772) (w003732 : w845435)
    (w105413 : w051943) (w183245 : w002023) {δ : ℕ} (hδ : 3 ≤ δ) {F : Type} [Field F] [CharZero F]
    {G₀ : w042895 F} {X₀ : Fin 3 → F⸨X⸩} (h : w747219 δ G₀ X₀) : w742906 (w236986 δ) (v110816 X₀) := by
  obtain ⟨D, hD, hdisc, w633072⟩ := w351362 w134777 w003732 w105413 h
  have w759487 : D.map (RingHom.id F) = D := by
    cases D
    simp only [w569116.map, w357583]
  have w378662 : D.ring = v110816 X₀ := by
    have := w633072 F (RingHom.id F)
    simpa only [w759487, w357583] using this
  have hg : 0 < w236986 δ := by
    unfold w236986
    exact Nat.choose_pos (by omega)
  have w740289 : IsUnit (small (w236986 δ) : F) := by
    unfold small
    exact isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 (Nat.factorial_pos _).ne')
  have w387345 := w183245 F (w236986 δ) D hg w740289 hD hdisc
  rw [w378662] at w387345
  obtain ⟨w472461, w328243, -⟩ := (cells.w930249.w811665 F (w236986 δ) (v110816 X₀)).2 D hD w378662
  exact ⟨w387345, w472461, w328243⟩

end w439130.w705092.w151119.w202054
