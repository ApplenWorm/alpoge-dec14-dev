module
public import P.M18835
public import P.M61091
public import P.M48347
public import P.M63860
public import P.M43203
public import P.M78478
public import P.M22909
public import P.M64571
public import P.M73368
public import P.M62728
public import P.M72299
public import P.M66887
public import P.M22372
public import P.M71108
public import P.M62466

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section w406757

variable {p : ℕ} [Fact p.Prime]

private lemma w439809 {F L : Type} [Field F] [Field L] [Algebra F L]
    {W : WeierstrassCurve F} (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e) (w681963 : ∀ T, p • T = 0 → T ∈ e.range) (σ : L ≃ₐ[F] L) :
    ∃ X : Matrix (Fin 2) (Fin 2) (ZMod p), w384601 e σ X := by
  have hmem : ∀ v, ∃ u, e u =
      WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L) (e v) := fun v => by
    refine AddMonoidHom.mem_range.mp (w681963 _ ?_)
    have w573381 : p • v = 0 := by
      ext i
      simp [nsmul_eq_mul]
    rw [← map_nsmul, ← map_nsmul, w573381, map_zero, map_zero]
  choose f hf using hmem
  have w081924 : ∀ a b, f (a + b) = f a + f b := fun a b => he (by simp only [hf, map_add])
  let g : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) := AddMonoidHom.mk' f w081924
  refine ⟨LinearMap.toMatrix' (g.toZModLinearMap p), fun v => ?_⟩
  rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  exact (hf v).symm

private lemma w685492 {F L : Type} [Field F] [Field L] [Algebra F L]
    {W : WeierstrassCurve F} (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e) {σ : L ≃ₐ[F] L} {X : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hX : w384601 e σ X) : IsUnit X := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  apply he
  apply WeierstrassCurve.Affine.Point.map_injective (W' := W) (σ : L →ₐ[F] L)
  rw [hX, hX, huv]

private lemma w243861 {X : Matrix (Fin 2) (Fin 2) (ZMod p)} (h : orderOf X = p) :
    ∀ s : ZMod p, X ≠ s • 1 := by
  rintro s rfl
  have h1 := pow_orderOf_eq_one (s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)))
  rw [h, smul_pow, one_pow, ZMod.pow_card] at h1
  rw [h1, orderOf_one] at h
  exact (Fact.out : p.Prime).one_lt.ne h

private lemma w373600 (hp : 37 ≤ p) {a : ZMod p} (ha : a = 1 ∨ a = 2) : a ≠ 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (CharP.cast_eq_zero_iff (ZMod p) p 2).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  rcases ha with rfl | rfl
  · exact one_ne_zero
  · exact h2

end w406757

section w827823

private lemma w943311 {L : Type} [Field L] [NumberField L] {p A N : ℕ} {ρ j₁ j₂ : L}
    {w : HeightOneSpectrum (𝓞 L)} {g g' : ℝ} (h : w093904 p A N ρ j₁ j₂ w g) (hg : g' ≤ g) :
    w093904 p A N ρ j₁ j₂ w g' := by
  unfold w093904 at *
  have : (N : ℝ) * g' ≤ N * g := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg N)
  linarith

private lemma w626596 {p : ℕ} (hp : 100 ≤ p) : 3 ≤ (p : ℝ) ^ (1 / 4 : ℝ) := by
  have hy : 0 ≤ (p : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have h4 : ((p : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = p := by
    rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.rpow_inv_natCast_pow (by positivity) (by norm_num)
  by_contra h
  rw [not_le] at h
  have hlt : ((p : ℝ) ^ (1 / 4 : ℝ)) ^ 4 < 3 ^ 4 := pow_lt_pow_left₀ h hy (by norm_num)
  have hp' : (100 : ℝ) ≤ p := by exact_mod_cast hp
  rw [h4] at hlt
  norm_num at hlt
  linarith

private lemma w868841 {p : ℕ} (hp : 100 ≤ p) :
    (p : ℝ) ^ (1 / 4 : ℝ) / 18 ≤ w541662 p := by
  unfold w541662
  have h3 := w626596 hp
  have hl := Nat.lt_floor_add_one ((p : ℝ) ^ (1 / 4 : ℝ) / 3)
  have hf : 1 ≤ ⌊(p : ℝ) ^ (1 / 4 : ℝ) / 3⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hf' : (1 : ℝ) ≤ ⌊(p : ℝ) ^ (1 / 4 : ℝ) / 3⌋₊ := by exact_mod_cast hf
  linarith

private lemma w243148 {p : ℕ} (hp : 37 ≤ p) :
    (p : ℝ) ^ (1 / 4 : ℝ) / 18 ≤ w565808 p := by
  unfold w565808
  have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have hle : (p : ℝ) ^ (1 / 4 : ℝ) ≤ (p : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have hy : 0 ≤ (p : ℝ) ^ (1 / 4 : ℝ) := by positivity
  linarith

private lemma w115805 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : F) : 1 < v.valuation F x ↔ w698702 v x < 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [w698702]
  · rw [w698702, neg_lt_zero, ← WithZero.log_one,
      WithZero.log_lt_log one_ne_zero ((Valuation.ne_zero_iff _).2 hx)]

private lemma w825975 {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    {j : F} (h : 0 < w698702 v (j - 1728)) : 0 ≤ w698702 v j := by
  by_contra hneg
  rw [not_le, ← w115805] at hneg
  have h1728 : v.valuation F (1728 : F) ≤ 1 := by
    simpa only [map_ofNat] using v.valuation_le_one (K := F) (1728 : 𝓞 F)
  have heq : v.valuation F (j - 1728) = v.valuation F j :=
    Valuation.map_sub_eq_of_lt_left _ (lt_of_le_of_lt h1728 hneg)
  have hlt : w698702 v (j - 1728) < 0 := by
    rw [← w115805, heq]
    exact hneg
  omega

end w827823

theorem w407827 (w694869 : w329416) (w598609 : w565142) (w357396 : w275742)
    (w703352 : w293809)
    (w144036 : w341627) (w445303 : w032589) (w541321 : w673922) (w638893 : w964972)
    (w328628 : w786731) (w350212 : w039463) (w149453 : w198060) (w725057 : w871048)
    (w417243 : w828645) (w513829 : w207341) (w541714 : w323510) (w410659 : w210971)
    (w146387 : w670075) (w403273 : w356851) (w376242 : w205310)
    (w627371 : w782678) (w177048 : w944028) : w207827 := by
  intro w922230 F _ _ W σ p M hΔ w631347 hpp w142671 hM1 hMp w201916
  have hp : 37 ≤ p := by omega
  have : Fact p.Prime := ⟨hpp⟩
  obtain ⟨L, _, _, _, _, _, ι, ζ, w696482, e, τ, w547309, -, hζ, hι, hdiag, hbasis, w119982, hcyc, hlift⟩ :=
    w694869 F W W σ p hΔ hΔ hp
  obtain ⟨w632879, -⟩ := hdiag rfl
  subst w547309
  let P : w478571 F L (w696482 0) p ι ζ :=
    { e := e 0, w792893 := (hbasis 0).1, w634639 := (hbasis 0).2, τ := τ 0,
      lattice := w119982 0, cyclotomic := fun g X hX => hcyc g 0 X hX }
  have hG := w256984 w703352 hΔ (by omega : 3 ≤ p) P.e P.w792893 P.w634639 w201916
  obtain ⟨m, a, J, w154262, w506181, w353262⟩ := w440756 w357396 (by omega) (w042623 P.e) hG
  have w120650 : ∀ X : Matrix (Fin 2) (Fin 2) ℤ, w891620 X (τ 0) (τ 0) → ∃ k : ℤ, X = k • 1 := by
    obtain ⟨Λ, hΛ, w455007, -⟩ := w119982 0
    rw [hι] at hΛ
    exact w228478 (w696482 0) σ w631347 Λ hΛ (τ 0) w455007
  set S := w498787 M p (w420111 (w696482 0)) with hS
  have w260293 : (M : ℤ) ≤ p := by exact_mod_cast le_trans (Nat.le_self_pow two_ne_zero M) hMp
  have w350974 : ∀ w v, v ∈ S → w262961 w v →
      ∃ (g : L ≃ₐ[F] L) (X : Matrix (Fin 2) (Fin 2) (ZMod p)), w432164 w g ∧
        w384601 P.e g X ∧ ∀ s : ZMod p, X ≠ s • 1 := by
    rintro w v ⟨w626395, w937357 | hell⟩ hwv
    · obtain ⟨g, X, hg, hX, w472461⟩ := w932762 w144036 w445303 w541321 w638893 w328628 w350212
        w149453 w725057 w417243 w513829 w541714 w410659 w146387 w403273 w376242 hΔ hp hζ P hwv w626395 ⟨w937357.1, by omega⟩
      exact ⟨g, X, hg, hX, w243861 w472461⟩
    · exact w348333 w144036 w445303 w638893 w328628 w350212 w149453 w725057 w513829 hΔ hp hζ P hwv
        w626395 hell
  let good : Fin m → HeightOneSpectrum (𝓞 L) → Prop := fun k w =>
    ∃ (g : L ≃ₐ[F] L) (X : Matrix (Fin 2) (Fin 2) (ZMod p)) (c : ZMod p), w432164 w g ∧
      w384601 P.e g X ∧ (∀ s : ZMod p, X ≠ s • 1) ∧ X * J k = c • (J k * X)
  have hcover : ∀ w v, v ∈ S → w262961 w v → ∃ k, good k w := by
    intro w v w573381 hwv
    obtain ⟨g, X, hg, hX, hns⟩ := w350974 w v w573381 hwv
    have hu := w685492 P.e P.w792893 hX
    have hmem : hu.unit ∈ w042623 P.e :=
      Subgroup.subset_closure ⟨g, by rw [hu.unit_spec]; exact hX⟩
    obtain ⟨k, c, hc⟩ := w353262 hu.unit hmem (by rw [hu.unit_spec]; exact hns)
    rw [hu.unit_spec] at hc
    exact ⟨k, g, X, c, hg, hX, hns, hc⟩
  set γ : ℝ := (p : ℝ) ^ (1 / 4 : ℝ) / 18 with w228540
  have hγ : 0 ≤ γ := by positivity
  have w907166 : ∀ k, (∑ᶠ w : HeightOneSpectrum (𝓞 L), (if good k w ∧ ∃ v ∈ S, w262961 w v
      then γ * w191320 (F := F) w else 0) * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤
      2 * 10 ^ 30 * (ht (w420111 (w696482 0)) + ht (w420111 (w696482 0)) + log p ^ 3) := by
    intro k
    obtain ⟨w632629, w988621, ha, hdet'⟩ := w506181 k
    obtain ⟨ψ, w712321⟩ : ∃ ψ : Matrix (Fin 2) (Fin 2) (ZMod p), ψ = a k • 1 + J k := ⟨_, rfl⟩
    have w557112 : ψ.det ≠ 0 := w712321 ▸ hdet'
    have ha0 := w373600 hp ha
    have h2 := w373600 (p := p) hp (Or.inr rfl)
    have w262589 : ψ.trace = a k * 2 := by
      rw [w712321, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, w988621]
      simp
    have w457217 : ∀ s : ZMod p, ψ ≠ s • 1 := by
      intro s hs
      rw [w712321] at hs
      have hJs : J k = (s - a k) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
        rw [sub_smul, ← hs]
        abel
      have w677696 : (s - a k) * 2 = 0 := by
        have := congrArg Matrix.trace hJs
        rw [w988621, Matrix.trace_smul, Matrix.trace_one] at this
        simpa using this.symm
      rcases mul_eq_zero.1 w677696 with h | h
      · exact w632629 (by rw [hJs, h, zero_smul])
      · exact h2 h
    have hcomp : ∀ (X : Matrix (Fin 2) (Fin 2) (ZMod p)) (c : ZMod p), X * J k = c • (J k * X) →
        v463674 ψ X X := by
      intro X c hc
      refine Or.inr ⟨rfl, c, ?_⟩
      have w652714 : (2 : ZMod p) • ψ - ψ.trace • 1 = (2 : ZMod p) • J k := by
        rw [w262589, w712321]
        module
      rw [w652714, Matrix.mul_smul, hc, Matrix.smul_mul, smul_comm]
    obtain ⟨N, A, r, b, β, n, mm, R, hR⟩ := w922230 p ψ.det hp w557112
    obtain ⟨ρ, hρ, hbase, hconj⟩ := hlift ψ.det N A r b β n mm R hR ψ rfl
    rw [← w632879] at hρ
    have w221876 : R ψ (τ 0) (τ 0) ≠ 0 :=
      w303842 hR ψ rfl (by rw [w262589]; exact mul_ne_zero ha0 h2) w457217 (τ 0) w120650
    have w401770 : ρ ≠ 0 := by
      rintro rfl
      rw [map_zero] at hρ
      exact w221876 hρ.symm
    have w169087 : ∀ w, good k w → ∀ v ∈ S, w262961 w v →
        w093904 p A N ρ (algebraMap F L (w420111 (w696482 0))) (algebraMap F L (w420111 (w696482 0))) w
          (γ * w191320 (F := F) w) := by
      intro w w926297 v w573381 hwv
      obtain ⟨g, X, c, hg, hX, hns, hc⟩ := w926297
      have w119278 : ∃ (g' : L ≃ₐ[F] L) (M₁ M₂ : Matrix (Fin 2) (Fin 2) (ZMod p)),
          w432164 w g' ∧ w384601 P.e g' M₁ ∧ w384601 P.e g' M₂ ∧
          (∀ s : ZMod p, M₁ ≠ s • 1) ∧ v463674 ψ M₁ M₂ :=
        ⟨g, X, X, hg, hX, hX, hns, hcomp X c hc⟩
      obtain ⟨w626395, w937357 | hell⟩ := w573381
      · refine w943311 (w420899 w144036 w445303 w541321 w638893 w328628 w350212 w149453 w725057 w417243 w513829 w410659
          w146387 w403273 w376242 hΔ hΔ hp hζ P P hR ψ rfl w557112 ρ hρ w401770 hwv w626395 M hMp w937357 w937357 w119278) ?_
        rw [mul_comm γ]
        exact mul_le_mul_of_nonneg_left (w243148 hp) (Nat.cast_nonneg _)
      · have h₁ : 0 ≤ w698702 v (w420111 (w696482 0)) := by
          rcases hell with h | h
          · exact h.1.le
          · exact w825975 h.1
        have hspec : w475894 v (w420111 (w696482 0)) := Or.inr hell
        refine w943311 (w073369 w144036 w445303 w541321 w638893 w328628 w350212 w149453 w725057 w417243 w513829 w410659
          w146387 w403273 w376242 w627371 w177048 hΔ hΔ w142671 hζ P P hR ψ rfl w557112 ρ hρ w401770 hwv w626395 h₁ h₁
          (Or.inl hspec) w119278 (Or.inl rfl)) ?_
        rw [mul_comm γ]
        exact mul_le_mul_of_nonneg_left (w868841 w142671) (Nat.cast_nonneg _)
    have w887421 := w598609 L ρ (algebraMap F L (w420111 (w696482 0))) (algebraMap F L (w420111 (w696482 0))) p N A
      (fun w => if good k w ∧ ∃ v ∈ S, w262961 w v
        then γ * w191320 (F := F) w else 0)
      hpp hR.pos.1 hR.pole w401770
      (fun w => by split_ifs <;> positivity)
      (fun w => by
        split_ifs with hw
        · obtain ⟨w926297, v, w573381, hwv⟩ := hw
          exact w169087 w w926297 v w573381 hwv
        · unfold w093904
          rw [mul_zero, add_zero]
          exact hbase w)
      (fun σ' => by
        obtain ⟨ψ', τ₁, τ₂, hψ', hj₁, hj₂, w322423⟩ := hconj σ'
        have hsize := hR.size ψ' τ₁ τ₂ hψ'
        rw [hj₁, hj₂] at hsize
        rw [w322423]
        exact hsize)
    rw [w465514] at w887421
    exact w887421
  have hcov := w083205 (L := L) S (w720813 M p _) m γ
    (2 * 10 ^ 30 * (ht (w420111 (w696482 0)) + ht (w420111 (w696482 0)) + log p ^ 3)) hγ good hcover (fun k => by convert w907166 k)
  rw [← w133570] at hcov
  have w463900 : 0 ≤ log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  have hl : 0 ≤ log (p : ℝ) ^ 3 := pow_nonneg w463900 3
  have hh : 0 ≤ ht (w420111 (w696482 0)) := by unfold ht; positivity
  have hm : (m : ℝ) ≤ 60 := by exact_mod_cast w154262
  have w859713 : (10 : ℝ) ^ 36 = 10 ^ 30 * 10 ^ 6 := by norm_num
  have hK : 0 < (10 : ℝ) ^ 30 := by positivity
  rw [w859713]
  rw [w228540] at hcov
  generalize w627568 M p (w420111 (w696482 0)) = Q at hcov ⊢
  generalize ht (w420111 (w696482 0)) = h at hcov hh ⊢
  generalize log (p : ℝ) ^ 3 = l at hcov hl ⊢
  generalize (p : ℝ) ^ (1 / 4 : ℝ) = y at hcov ⊢
  generalize (10 : ℝ) ^ 30 = K at hcov hK ⊢
  have hKX : 0 ≤ K * (h + h + l) := mul_nonneg hK.le (by linarith)
  have w895501 : (m : ℝ) * (2 * K * (h + h + l)) ≤ 60 * (2 * K * (h + h + l)) :=
    mul_le_mul_of_nonneg_right hm (by linarith)
  have w053812 : 0 ≤ K * l := mul_nonneg hK.le hl
  have w515419 : 0 ≤ K * h := mul_nonneg hK.le hh
  nlinarith

end w387988
