module
public import P.M78478
public import P.M61091
public import P.M27291

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section w687158

variable {K : Type} [Field K] [NumberField K] (u : HeightOneSpectrum (𝓞 K))

private lemma w761383 {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    w698702 u (x * y) = w698702 u x + w698702 u y := by
  simp only [w698702, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private lemma w200908 (x : K) (n : ℕ) : w698702 u (x ^ n) = n * w698702 u x := by
  simp [w698702, WithZero.log_pow]

private lemma w932325 {x : K} (h : u.valuation K x = 1) : w698702 u x = 0 := by
  simp [w698702, h]

private lemma w590082 {x : K} (hx : x ≠ 0) (h : w698702 u x = 0) :
    u.valuation K x = 1 := by
  have w573381 : u.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have hl : WithZero.log (u.valuation K x) = 0 := by simpa [w698702] using h
  rw [← WithZero.exp_log w573381, hl, WithZero.exp_zero]

private lemma w447263 {x : K} (h : 0 < w698702 u x) : u.valuation K x < 1 := by
  have hx : x ≠ 0 := by
    rintro rfl
    simp [w698702] at h
  have w573381 : u.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have hl : WithZero.log (u.valuation K x) < 0 := by simp only [w698702] at h; omega
  rwa [WithZero.log_lt_iff_lt_exp w573381, WithZero.exp_zero] at hl

private lemma w431697 (n : ℕ) : u.valuation K n ≤ 1 := by
  simpa using u.valuation_le_one (K := K) (n : 𝓞 K)

private lemma w732905 {a b : WithZero (Multiplicative ℤ)} (ha : a ≤ 1) (hb : b ≤ 1)
    (h : a * b = 1) : a = 1 :=
  le_antisymm ha (h ▸ mul_le_of_le_one_right' hb)

private lemma w452524 {p : ℕ} [Fact p.Prime] (h : w698702 u (6 * p : K) = 0) :
    u.valuation K p = 1 ∧ u.valuation K 1728 = 1 := by
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have w258551 : u.valuation K (6 * p) = 1 :=
    w590082 u (mul_ne_zero (by norm_num) hp0) h
  have w542076 : u.valuation K 6 ≤ 1 := by exact_mod_cast w431697 u 6
  have w558977 : u.valuation K 2 ≤ 1 := by exact_mod_cast w431697 u 2
  have w771970 : u.valuation K 3 ≤ 1 := by exact_mod_cast w431697 u 3
  rw [map_mul] at w258551
  have w911673 : u.valuation K 6 = 1 := w732905 w542076 (w431697 u p) w258551
  have h2 : u.valuation K 2 = 1 := by
    refine w732905 w558977 w771970 ?_
    rw [← map_mul]
    norm_num [w911673]
  refine ⟨w732905 (w431697 u p) w542076 (by rw [mul_comm]; exact w258551), ?_⟩
  have : (1728 : K) = 6 ^ 3 * 2 ^ 3 := by norm_num
  rw [this, map_mul, map_pow, map_pow, w911673, h2]
  simp

private lemma w649966 {j : K} (h1728 : u.valuation K 1728 = 1) (hj : 0 < w698702 u j) :
    u.valuation K (j - 1728) = 1 := by
  rw [Valuation.map_sub_eq_of_lt_right _ (by rw [h1728]; exact w447263 u hj),
    h1728]

private lemma w753017 {j : K} (h1728 : u.valuation K 1728 = 1)
    (hj : 0 < w698702 u (j - 1728)) : u.valuation K j = 1 := by
  have : j = (j - 1728) + 1728 := by ring
  rw [this, Valuation.map_add_eq_of_lt_right _ (by rw [h1728]; exact w447263 u hj),
    h1728]

private lemma w091649 {x : K} {n : ℕ} (hn : n ≠ 0) (hx : x ^ n = 1) :
    u.valuation K x = 1 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp [zero_pow hn] at hx
  have w573381 : u.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).2 hx0
  have hl : n • WithZero.log (u.valuation K x) = 0 := by
    rw [← WithZero.log_pow, ← map_pow, hx, map_one, WithZero.log_one]
  have w308160 : WithZero.log (u.valuation K x) = 0 := by
    simpa [hn] using hl
  rw [← WithZero.exp_log w573381, w308160, WithZero.exp_zero]

private lemma w447602 {p : ℕ} (hp : p ≠ 0) {μ : K} (hμ : μ ^ p = 1) (hμ1 : μ ≠ 1)
    (hpu : u.valuation K p = 1) : u.valuation K (μ - 1) = 1 := by
  have hg : ∑ i ∈ Finset.range p, μ ^ i = 0 := by
    have := geom_sum_mul μ p
    rw [hμ, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hμ1)
  have hsum : (p : K) = ∑ i ∈ Finset.range p, (1 - μ ^ i) := by
    rw [Finset.sum_sub_distrib, hg]
    simp
  have w399561 : ∀ i, u.valuation K (∑ j ∈ Finset.range i, μ ^ j) ≤ 1 := fun i =>
    Valuation.map_sum_le _ fun j _ => by rw [map_pow, w091649 u hp hμ, one_pow]
  have w220495 : ∀ i ∈ Finset.range p, u.valuation K (1 - μ ^ i) ≤ u.valuation K (μ - 1) := by
    intro i _
    have : 1 - μ ^ i = -((∑ j ∈ Finset.range i, μ ^ j) * (μ - 1)) := by
      rw [geom_sum_mul]; ring
    rw [this, Valuation.map_neg, map_mul]
    exact mul_le_of_le_one_left' (w399561 i)
  have w112245 : 1 ≤ u.valuation K (μ - 1) := by
    rw [← hpu, hsum]
    exact Valuation.map_sum_le _ w220495
  refine le_antisymm ?_ w112245
  calc u.valuation K (μ - 1) ≤ max (u.valuation K μ) (u.valuation K 1) := Valuation.map_sub _ _ _
    _ = 1 := by rw [w091649 u hp hμ, map_one, max_self]

end w687158


section Torsion

variable {F L : Type} [Field F] [Field L] [Algebra F L]

private lemma w278680 {W : WeierstrassCurve F} (σ : L ≃ₐ[F] L) (P : (W.baseChange L).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L) P).xRep 0 = σ (P.xRep 0) := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [WeierstrassCurve.Affine.Point.map, WeierstrassCurve.Affine.Point.xRep]
  · simp [WeierstrassCurve.Affine.Point.map_some]

private lemma w439809 {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]
    {ι : L →+* ℂ} {ζ : L} (P : w478571 F L W p ι ζ) (σ : L ≃ₐ[F] L) :
    ∃ M : Matrix (Fin 2) (Fin 2) (ZMod p), w384601 P.e σ M := by
  set φ := WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L)
  have hmem : ∀ a, ∃ b, P.e b = φ (P.e a) := fun a => by
    refine P.w634639 _ ?_
    rw [← map_nsmul, ← map_nsmul]
    have : p • a = 0 := by
      ext i
      simp
    rw [this, map_zero, map_zero]
  choose g hg using hmem
  let G : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) :=
    { toFun := g
      map_zero' := P.w792893 (by rw [hg, map_zero, map_zero])
      map_add' := fun a b => P.w792893 (by rw [hg, map_add, map_add, map_add, hg, hg]) }
  refine ⟨LinearMap.toMatrix' (G.toZModLinearMap p), fun a => ?_⟩
  rw [LinearMap.toMatrix'_mulVec]
  exact (hg a).symm

end Torsion

private lemma w980668 {F : Type} [Field F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    (W.c₄ * W.c₆ / W.Δ) ^ 12 = w420111 W ^ 4 * (w420111 W - 1728) ^ 6 / W.Δ ^ 2 := by
  have h1 : w420111 W - 1728 = W.c₆ ^ 2 / W.Δ := by
    rw [w420111, eq_div_iff hΔ, sub_mul, div_mul_cancel₀ _ hΔ]
    linear_combination (-1 : F) * W.c_relation
  rw [h1, w420111]
  field_simp

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem w348333
    (w144036 : w341627) (w445303 : w032589) (w638893 : w964972) (w328628 : w786731)
    (w350212 : w039463) (w149453 : w198060) (w725057 : w871048) (w513829 : w207341)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (P : w478571 F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : w262961 w v) (w626395 : w698702 v (6 * p : F) = 0)
    (w573381 : (0 < w698702 v (w420111 W) ∧ ¬ (3 : ℤ) ∣ w698702 v (w420111 W)) ∨
      (0 < w698702 v (w420111 W - 1728) ∧ ¬ (2 : ℤ) ∣ w698702 v (w420111 W - 1728))) :
    ∃ (σ : L ≃ₐ[F] L) (M : Matrix (Fin 2) (Fin 2) (ZMod p)), w432164 w σ ∧
      w384601 P.e σ M ∧ ∀ s : ZMod p, M ≠ s • 1 := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have w108704 := (w452524 v w626395).2
  have w596092 : w698702 w (6 * p : L) = 0 := by
    have := w835629 hwv (6 * p : F)
    rw [w626395, mul_zero, map_mul, map_natCast, map_ofNat] at this
    exact this
  obtain ⟨w683248, w332628⟩ := w452524 w w596092
  have hj0 : 0 ≤ w698702 v (w420111 W) := by
    rcases w573381 with ⟨h, -⟩ | ⟨h, -⟩
    · exact h.le
    · rw [w932325 v (w753017 v w108704 h)]
  obtain ⟨a, -, ha⟩ := w691235 w144036 w445303 w638893 w328628 w350212 w149453 w725057 w513829 hΔ hp
    hζ P hwv w626395 hj0
  obtain ⟨X, hX⟩ : ∃ X : (Fin 2 → ZMod p) → L,
      X = fun b => (P.e b).xRep 0 + algebraMap F L W.b₂ / 12 := ⟨_, rfl⟩
  obtain ⟨w289135, w005394⟩ : ∃ w289135 : L, w289135 = algebraMap F L (w420111 W) := ⟨_, rfl⟩
  have he0 : 0 < w191320 (F := F) w := Ideal.ramificationIdx_pos _ _
  have hY : w.valuation L (X a ^ 12 / algebraMap F L W.Δ ^ 2) = 1 := by rw [hX]; exact ha
  have w597482 : X a ^ 12 / algebraMap F L W.Δ ^ 2 ≠ 0 := fun h => by
    rw [h, map_zero] at hY
    exact zero_ne_one hY
  set ξ := algebraMap F L (W.c₄ * W.c₆ / W.Δ) * X a with hξ
  have w462571 : ξ ^ 12 = w289135 ^ 4 * (w289135 - 1728) ^ 6 * (X a ^ 12 / algebraMap F L W.Δ ^ 2) := by
    rw [hξ, mul_pow, ← map_pow, w980668 W hΔ, map_div₀, map_mul, map_pow, map_pow,
      map_pow, map_sub, map_ofNat, w005394]
    ring
  have h12 : w289135 ≠ 0 → w289135 - 1728 ≠ 0 →
      12 * w698702 w ξ = 4 * w698702 w w289135 + 6 * w698702 w (w289135 - 1728) := fun h0 h1 => by
    have := w200908 w ξ 12
    rw [w462571, w761383 w (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1)) w597482,
      w761383 w (pow_ne_zero _ h0) (pow_ne_zero _ h1), w200908, w200908,
      w932325 w hY] at this
    push_cast at this
    linarith
  have w392499 : ¬ (w191320 (F := F) w : ℤ) ∣ w698702 w ξ := by
    rintro ⟨k, hk⟩
    have he : (w191320 (F := F) w : ℤ) ≠ 0 := by exact_mod_cast he0.ne'
    rcases w573381 with ⟨hpos, h3⟩ | ⟨hpos, h2⟩
    · have w462557 : w698702 w w289135 = w191320 (F := F) w * w698702 v (w420111 W) := by
        rw [w005394]; exact w835629 hwv _
      have w569242 : 0 < w698702 w w289135 := by rw [w462557]; exact mul_pos (by exact_mod_cast he0) hpos
      have hj1 := w649966 w w332628 w569242
      have h0 : w289135 ≠ 0 := by
        rintro rfl
        simp [w698702] at w569242
      have h1 : w289135 - 1728 ≠ 0 := fun h => by
        rw [h, map_zero] at hj1
        exact zero_ne_one hj1
      have := h12 h0 h1
      rw [w932325 w hj1, w462557, hk] at this
      refine h3 ⟨k, mul_left_cancel₀ he ?_⟩
      linarith
    · have w462557 : w698702 w (w289135 - 1728) =
          w191320 (F := F) w * w698702 v (w420111 W - 1728) := by
        rw [← w835629 hwv, map_sub, map_ofNat, w005394]
      have w569242 : 0 < w698702 w (w289135 - 1728) := by
        rw [w462557]; exact mul_pos (by exact_mod_cast he0) hpos
      have hj1 := w753017 w w332628 w569242
      have h0 : w289135 ≠ 0 := fun h => by
        rw [h, map_zero] at hj1
        exact zero_ne_one hj1
      have h1 : w289135 - 1728 ≠ 0 := by
        intro h
        rw [h] at w569242
        simp [w698702] at w569242
      have := h12 h0 h1
      rw [w932325 w hj1, w462557, hk] at this
      refine h2 ⟨k, mul_left_cancel₀ he ?_⟩
      linarith
  obtain ⟨σ, hσ, w399197⟩ := w475064 hwv ξ w392499
  obtain ⟨M, hM⟩ := w439809 P σ
  refine ⟨σ, M, hσ, hM, fun s hs => ?_⟩
  have hζ1 : ζ ^ p = 1 := hζ.pow_eq_one
  have w663548 : w.valuation L ζ = 1 := w091649 w hp0 hζ1
  have w077230 : σ ζ = ζ := by
    by_contra w713276
    have w396909 : ζ ≠ 0 := hζ.ne_zero hp0
    have hμ : (σ ζ * ζ⁻¹) ^ p = 1 := by
      rw [mul_pow, inv_pow, ← map_pow, hζ1, map_one, inv_one, mul_one]
    have hμ1 : σ ζ * ζ⁻¹ ≠ 1 := fun h => w713276 (by rwa [mul_inv_eq_one₀ w396909] at h)
    have hdiff : σ ζ - ζ = ζ * (σ ζ * ζ⁻¹ - 1) := by
      field_simp
    have hlt := hσ ζ w663548.le
    rw [hdiff, map_mul, w663548, one_mul, w447602 w hp0 hμ hμ1 w683248] at hlt
    exact lt_irrefl _ hlt
  have w557112 : M.det = 1 := by
    have hc := P.cyclotomic σ M hM
    rw [w077230] at hc
    have w107972 : M.det.val = 1 :=
      hζ.pow_inj (ZMod.val_lt _) (Fact.out : p.Prime).one_lt (by rw [pow_one]; exact hc.symm)
    rw [← ZMod.natCast_zmod_val M.det, w107972, Nat.cast_one]
  rw [hs, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one, sq] at w557112
  have w515705 : M.mulVec a = a ∨ M.mulVec a = -a := by
    rcases mul_self_eq_one_iff.1 w557112 with rfl | rfl
    · left
      simp [hs]
    · right
      funext i
      fin_cases i <;> simp [hs]
  apply w399197
  have w938694 : σ (X a) = X (M.mulVec a) := by
    rw [hX]
    simp only
    rw [map_add, map_div₀, AlgEquiv.commutes, map_ofNat, ← w278680 σ, hM a]
  rw [hξ, map_mul, AlgEquiv.commutes, w938694]
  rcases w515705 with h | h
  · rw [h]
  · rw [h, hX]
    simp


end w387988
