module
public import P.M88599
public import P.M73365
public import P.M71939
public import P.M61091

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

section w687158

variable {K : Type} [Field K] [NumberField K] (u : HeightOneSpectrum (𝓞 K))

private lemma w768464 {x : K} (h : u.valuation K x ≤ 1) :
    0 ≤ w698702 u x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [w698702]
  have w573381 : u.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have hl : WithZero.log (u.valuation K x) ≤ 0 := by
    rw [← WithZero.exp_le_exp, WithZero.exp_log w573381, WithZero.exp_zero]
    exact h
  unfold w698702
  omega

private lemma w536964 {x : K} (h : u.valuation K x = 1) :
    w698702 u x = 0 := by
  simp [w698702, h]

private lemma w183794 {x : K} (hx : x ≠ 0) (h : w698702 u x = 0) :
    u.valuation K x = 1 := by
  have w573381 : u.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have hl : WithZero.log (u.valuation K x) = 0 := by simpa [w698702] using h
  rw [← WithZero.exp_log w573381, hl, WithZero.exp_zero]

private lemma w746763 (n : ℕ) : u.valuation K n ≤ 1 := by
  simpa using u.valuation_le_one (K := K) (n : 𝓞 K)

end w687158

section Torsion

variable {F L : Type} [Field F] [Field L] [Algebra F L]

private lemma w853973 {W : WeierstrassCurve F} (σ : L ≃ₐ[F] L)
    (P : (W.baseChange L).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L) P).xRep 0 = σ (P.xRep 0) := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [WeierstrassCurve.Affine.Point.map, WeierstrassCurve.Affine.Point.xRep]
  · simp [WeierstrassCurve.Affine.Point.map_some]

private lemma w403172 {W : WeierstrassCurve F} (σ : L ≃ₐ[F] L)
    {P : (W.baseChange L).toAffine.Point} (hP : P ≠ 0) :
    WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L) P ≠ 0 := by
  rcases P with _ | ⟨x, y, h⟩
  · exact absurd rfl hP
  · rw [WeierstrassCurve.Affine.Point.map_some]
    exact WeierstrassCurve.Affine.Point.some_ne_zero _

end Torsion

private lemma w388395 {F : Type} [Field F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    (W.c₄ * W.c₆ / W.Δ) ^ 12 = w420111 W ^ 4 * (w420111 W - 1728) ^ 6 / W.Δ ^ 2 := by
  have h1 : w420111 W - 1728 = W.c₆ ^ 2 / W.Δ := by
    rw [w420111, eq_div_iff hΔ, sub_mul, div_mul_cancel₀ _ hΔ]
    linear_combination (-1 : F) * W.c_relation
  rw [h1, w420111]
  field_simp

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

omit [FiniteDimensional F L] [IsGalois F L] in
private lemma w667350 {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : w262961 w v) {x : F} (hx : v.valuation F x = 1) :
    w.valuation L (algebraMap F L x) = 1 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hx
    exact zero_ne_one hx
  refine w183794 w ((map_ne_zero _).2 hx0) ?_
  rw [w835629 hwv, w536964 v hx, mul_zero]

theorem w463248
    (w144036 : w341627) (w445303 : w032589) (w638893 : w964972) (w328628 : w786731)
    (w350212 : w039463) (w149453 : w198060) (w725057 : w871048) (w513829 : w207341)
    (w146387 : w670075) (w403273 : w356851)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ}
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P : w478571 F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : w262961 w v) (w626395 : w698702 v (6 * p : F) = 0)
    (hj₁ : v.valuation F (w420111 W) ≤ 1) (w095346 : ¬ v.valuation F (w420111 W) < 1)
    (hj₂ : ¬ v.valuation F (w420111 W - 1728) < 1) {σ : L ≃ₐ[F] L}
    {M : Matrix (Fin 2) (Fin 2) (ZMod p)} (hσ : w432164 w σ) (hM : w384601 P.e σ M) :
    ∃ s : ZMod p, M = s • 1 := by
  have hj : 0 ≤ w698702 v (w420111 W) := w768464 v hj₁
  have w173450 : v.valuation F (w420111 W) = 1 := le_antisymm hj₁ (not_lt.1 w095346)
  have h1728 : v.valuation F (1728 : F) ≤ 1 := by
    exact_mod_cast w746763 v 1728
  have w776845 : v.valuation F (w420111 W - 1728) = 1 :=
    le_antisymm ((Valuation.map_sub _ _ _).trans (max_le hj₁ h1728)) (not_lt.1 hj₂)
  obtain ⟨w289135, w005394⟩ : ∃ w289135 : L, w289135 = algebraMap F L (w420111 W) := ⟨_, rfl⟩
  have w462557 : w.valuation L w289135 = 1 := by rw [w005394]; exact w667350 hwv w173450
  have w914309 : w.valuation L (w289135 - 1728) = 1 := by
    rw [w005394, ← map_ofNat (algebraMap F L) 1728, ← map_sub]
    exact w667350 hwv w776845
  set X : (Fin 2 → ZMod p) → L := fun b => (P.e b).xRep 0 + algebraMap F L W.b₂ / 12 with hX
  set C : L := algebraMap F L (W.c₄ * W.c₆ / W.Δ) with hC
  set D : L := algebraMap F L W.Δ ^ 2 with hD
  have w012405 : C ^ 12 = w289135 ^ 4 * (w289135 - 1728) ^ 6 / D := by
    rw [hC, ← map_pow, w388395 W hΔ, map_div₀, map_mul, map_pow, map_pow,
      map_pow, map_sub, map_ofNat, w005394]
  have w553929 : w.valuation L (C ^ 12) * w.valuation L D = 1 := by
    have hD0 : D ≠ 0 := pow_ne_zero _ ((map_ne_zero _).2 hΔ)
    rw [← map_mul, w012405, div_mul_cancel₀ _ hD0, map_mul, map_pow, map_pow, w462557, w914309]
    simp
  have hint : ∀ a, a ≠ 0 → w.valuation L (C * X a) ≤ 1 := by
    intro a ha
    have hY := w008520 w144036 w445303 w638893 w328628 w350212 w149453 w725057 w513829 hΔ hp hζ P hwv w626395
      hj a ha
    have h12 : w.valuation L ((C * X a) ^ 12) ≤ 1 := by
      have e : (C * X a) ^ 12 = C ^ 12 * D * (X a ^ 12 / D) := by
        have hD0 : D ≠ 0 := pow_ne_zero _ ((map_ne_zero _).2 hΔ)
        field_simp
      rw [e, map_mul, map_mul, w553929, one_mul]
      exact hY
    rw [map_pow] at h12
    exact (pow_le_one_iff (by norm_num)).1 h12
  have w938694 : ∀ a, σ (X a) = X (M.mulVec a) := by
    intro a
    simp only [hX]
    rw [map_add, map_div₀, AlgEquiv.commutes, map_ofNat, ← w853973 σ, hM a]
  have w337904 : ∀ a, a ≠ 0 → w.valuation L (C * X (M.mulVec a) - C * X a) < 1 := by
    intro a ha
    have h := hσ (C * X a) (hint a ha)
    rwa [map_mul, hC, AlgEquiv.commutes, ← hC, w938694] at h
  have hsep : ∀ a b, a ≠ 0 → b ≠ 0 → a ≠ b → a ≠ -b → w.valuation L (C * X a - C * X b) = 1 := by
    intro a b ha hb hab hab'
    have hU := w040711 w144036 w445303 w638893 w328628 w350212 w149453 w725057 w513829 hΔ hp hζ P hwv w626395
      hj a b ha hb hab hab'
    have e : (C * X a - C * X b) ^ 12 =
        C ^ 12 * D * (((P.e a).xRep 0 - (P.e b).xRep 0) ^ 12 / algebraMap F L W.Δ ^ 2) := by
      have hD0 : D ≠ 0 := pow_ne_zero _ ((map_ne_zero _).2 hΔ)
      rw [← hD]
      simp only [hX]
      field_simp
      ring
    have h12 : w.valuation L (C * X a - C * X b) ^ 12 = 1 := by
      rw [← map_pow, e, map_mul, map_mul, w553929, one_mul, hU]
    exact (pow_eq_one_iff_of_nonneg zero_le (by norm_num)).1 h12
  have w527694 : ∀ a, M.mulVec a = a ∨ M.mulVec a = -a := by
    intro a
    rcases eq_or_ne a 0 with rfl | ha
    · left
      simp
    have w515705 : M.mulVec a ≠ 0 := by
      intro h0
      have h := hM a
      rw [h0, map_zero] at h
      exact w403172 σ
        (fun h' => ha (P.w792893 (by rw [h', map_zero]))) h
    by_contra w713276
    push Not at w713276
    have h1 := hsep _ _ w515705 ha w713276.1 w713276.2
    have h2 := w337904 a ha
    rw [h1] at h2
    exact lt_irrefl _ h2
  have w122007 : 7 ≤ p := by omega
  have hμ : ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))).card ≤ 6 :=
    (Finset.card_le_two).trans (by norm_num)
  obtain ⟨U, hU, hMU⟩ := w149453 p {1, -1} M 1 w122007 hμ fun a => by
    rcases w527694 a with h | h
    · exact ⟨1, by simp, by simp [h]⟩
    · exact ⟨-1, by simp, by simp [h, Matrix.neg_mulVec]⟩
  rw [Matrix.mul_one] at hMU
  rcases Finset.mem_insert.1 hU with rfl | hU
  · exact ⟨1, by simp [hMU]⟩
  · rw [Finset.mem_singleton.1 hU] at hMU
    exact ⟨-1, by simp [hMU]⟩

end w387988
