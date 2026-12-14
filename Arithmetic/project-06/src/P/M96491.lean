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
public import P.M87414
public import P.M60571

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section w406757

variable {p : ℕ} [Fact p.Prime]

lemma w439809 {F L : Type} [Field F] [Field L] [Algebra F L]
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

lemma w243861 {X : Matrix (Fin 2) (Fin 2) (ZMod p)} (h : orderOf X = p) :
    ∀ s : ZMod p, X ≠ s • 1 := by
  rintro s rfl
  have h1 := pow_orderOf_eq_one (s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)))
  rw [h, smul_pow, one_pow, ZMod.pow_card] at h1
  rw [h1, orderOf_one] at h
  exact (Fact.out : p.Prime).one_lt.ne h

lemma w677208 {ψ X₁ X₂ : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hψ : ψ.det ≠ 0) (h : ψ * X₁ = X₂ * ψ) (k : ℕ) : X₁ ^ k = 1 ↔ X₂ ^ k = 1 := by
  have hu : IsUnit ψ := (Matrix.isUnit_iff_isUnit_det ψ).mpr (isUnit_iff_ne_zero.mpr hψ)
  have hk : ψ * X₁ ^ k = X₂ ^ k * ψ := (show SemiconjBy ψ X₁ X₂ from h).pow_right k
  constructor
  · intro h1
    apply hu.mul_right_cancel
    rw [← hk, h1, mul_one, one_mul]
  · intro h2
    apply hu.mul_left_cancel
    rw [hk, h2, one_mul, mul_one]

lemma w781859 {ψ X₁ X₂ : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hψ : ψ.det ≠ 0) (h : ψ * X₁ = X₂ * ψ) (h₂ : ∀ s : ZMod p, X₂ ≠ s • 1) :
    ∀ s : ZMod p, X₁ ≠ s • 1 := by
  have hu : IsUnit ψ := (Matrix.isUnit_iff_isUnit_det ψ).mpr (isUnit_iff_ne_zero.mpr hψ)
  rintro s rfl
  apply h₂ s
  apply hu.mul_right_cancel
  rw [← h, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]

end w406757

section w827823

lemma w943311 {L : Type} [Field L] [NumberField L] {p A N : ℕ} {ρ j₁ j₂ : L}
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

end w827823

theorem w319468 (w694869 : w329416) (w598609 : w565142)
    (w144036 : w341627) (w445303 : w032589) (w541321 : w673922) (w638893 : w964972)
    (w328628 : w786731) (w350212 : w039463) (w149453 : w198060) (w725057 : w871048)
    (w417243 : w828645) (w513829 : w207341) (w541714 : w323510) (w410659 : w210971)
    (w146387 : w670075) (w403273 : w356851) (w376242 : w205310)
    (w627371 : w782678) (w177048 : w944028) : w523601 := by
  intro w922230 F _ _ W₁ W₂ p M hΔ₁ w214667 w188591 hpp w142671 hM1 hMp w077124
  have hp : 37 ≤ p := by omega
  have : Fact p.Prime := ⟨hpp⟩
  obtain ⟨σ₀⟩ := (inferInstance : Nonempty (F →+* ℂ))
  obtain ⟨L, _, _, _, _, _, ι, ζ, W, e, τ, w547309, w537358, hζ, hι, -, hbasis, w119982, hcyc, hlift⟩ :=
    w694869 F W₁ W₂ σ₀ p hΔ₁ w214667 hp
  subst w547309 w537358
  let P : ∀ i, w478571 F L (W i) p ι ζ := fun i =>
    { e := e i, w792893 := (hbasis i).1, w634639 := (hbasis i).2, τ := τ i,
      lattice := w119982 i, cyclotomic := fun σ X hX => hcyc σ i X hX }
  obtain ⟨ψ, w774950, hψ⟩ := w777568 (L := L) w077124 (e 0) (e 1)
    (hbasis 0).1 (hbasis 1).1 (hbasis 0).2 (hbasis 1).2
  obtain ⟨N, A, r, b, β, n, m, R, hR⟩ := w922230 p ψ.det hp w774950
  obtain ⟨ρ, hρ, hbase, hconj⟩ := hlift ψ.det N A r b β n m R hR ψ rfl
  obtain ⟨Λ₀, w833291, w242663, -⟩ := w119982 0
  obtain ⟨Λ₁, w424689, hτ₁, -⟩ := w119982 1
  rw [hι] at w833291 w424689
  have w221876 : R ψ (τ 0) (τ 1) ≠ 0 := w389585 hR ψ rfl (τ 0) (τ 1)
    (w724375 (W 0) (W 1) σ₀ w188591 Λ₀ Λ₁ w833291 w424689 (τ 0) (τ 1) w242663 hτ₁)
  have w401770 : ρ ≠ 0 := by
    rintro rfl
    rw [map_zero] at hρ
    exact w221876 hρ.symm
  have w841431 : ∀ i (σ : L ≃ₐ[F] L), ∃ X, w384601 (P i).e σ X := fun i σ =>
    w439809 (e i) (hbasis i).1 (hbasis i).2 σ
  have w200704 : (M : ℤ) ≤ p := by exact_mod_cast le_trans (Nat.le_self_pow two_ne_zero M) hMp
  have w169087 : ∀ (w : HeightOneSpectrum (𝓞 L)), ∀ v ∈ w215426 M p (w420111 (W 0)) (w420111 (W 1)),
      w262961 w v → w093904 p A N ρ (algebraMap F L (w420111 (W 0)))
        (algebraMap F L (w420111 (W 1))) w ((p : ℝ) ^ (1 / 4 : ℝ) / 18 * w191320 (F := F) w) := by
    intro w v w573381 hwv
    obtain ⟨w626395, w474289, w444107, hspec⟩ := w573381
    rcases lt_or_ge (w698702 v (w420111 (W 0))) 0 with h₁ | h₁ <;>
      rcases lt_or_ge (w698702 v (w420111 (W 1))) 0 with h₂ | h₂
    · obtain ⟨σ, X₁, hσ, hX₁, w472461⟩ := w932762 w144036 w445303 w541321 w638893 w328628 w350212
        w149453 w725057 w417243 w513829 w541714 w410659 w146387 w403273 w376242 hΔ₁ hp hζ (P 0) hwv w626395 ⟨by omega, by omega⟩
      obtain ⟨X₂, hX₂⟩ := w841431 1 σ
      refine w943311 (w420899 w144036 w445303 w541321 w638893 w328628 w350212 w149453 w725057 w417243 w513829 w410659
        w146387 w403273 w376242 hΔ₁ w214667 hp hζ (P 0) (P 1) hR ψ rfl w774950 ρ hρ w401770 hwv w626395 M hMp
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨σ, X₁, X₂, hσ, hX₁, hX₂, w243861 w472461,
          Or.inl (hψ σ X₁ X₂ hX₁ hX₂)⟩) ?_
      rw [mul_comm ((p : ℝ) ^ (1 / 4 : ℝ) / 18)]
      exact mul_le_mul_of_nonneg_left (w243148 hp) (Nat.cast_nonneg _)
    · obtain ⟨σ, X₁, hσ, hX₁, w472461⟩ := w932762 w144036 w445303 w541321 w638893 w328628 w350212
        w149453 w725057 w417243 w513829 w541714 w410659 w146387 w403273 w376242 hΔ₁ hp hζ (P 0) hwv w626395 ⟨by omega, by omega⟩
      obtain ⟨X₂, hX₂⟩ := w841431 1 σ
      exact absurd ((orderOf_eq_orderOf_iff.2 (w677208 w774950
        (hψ σ X₁ X₂ hX₁ hX₂))).symm.trans w472461) (w662430 w144036 w445303 w638893 w328628 w350212 w149453
        w725057 w513829 w214667 hp hζ (P 1) hwv w626395 h₂ σ X₂ hσ hX₂)
    · obtain ⟨σ, X₂, hσ, hX₂, w472461⟩ := w932762 w144036 w445303 w541321 w638893 w328628 w350212
        w149453 w725057 w417243 w513829 w541714 w410659 w146387 w403273 w376242 w214667 hp hζ (P 1) hwv w626395 ⟨by omega, by omega⟩
      obtain ⟨X₁, hX₁⟩ := w841431 0 σ
      exact absurd ((orderOf_eq_orderOf_iff.2 (w677208 w774950
        (hψ σ X₁ X₂ hX₁ hX₂))).trans w472461) (w662430 w144036 w445303 w638893 w328628 w350212 w149453
        w725057 w513829 hΔ₁ hp hζ (P 0) hwv w626395 h₁ σ X₁ hσ hX₁)
    · have w119278 : ∃ (σ : L ≃ₐ[F] L) (X₁ X₂ : Matrix (Fin 2) (Fin 2) (ZMod p)), w432164 w σ ∧
          w384601 (P 0).e σ X₁ ∧ w384601 (P 1).e σ X₂ ∧
          (∀ s : ZMod p, X₁ ≠ s • 1) ∧ v463674 ψ X₁ X₂ := by
        rcases hspec with (hneg | hell) | (hneg | hell)
        · omega
        · obtain ⟨σ, X₁, hσ, hX₁, hns⟩ := w348333 w144036 w445303 w638893 w328628 w350212
            w149453 w725057 w513829 hΔ₁ hp hζ (P 0) hwv w626395 hell
          obtain ⟨X₂, hX₂⟩ := w841431 1 σ
          exact ⟨σ, X₁, X₂, hσ, hX₁, hX₂, hns, Or.inl (hψ σ X₁ X₂ hX₁ hX₂)⟩
        · omega
        · obtain ⟨σ, X₂, hσ, hX₂, hns⟩ := w348333 w144036 w445303 w638893 w328628 w350212
            w149453 w725057 w513829 w214667 hp hζ (P 1) hwv w626395 hell
          obtain ⟨X₁, hX₁⟩ := w841431 0 σ
          exact ⟨σ, X₁, X₂, hσ, hX₁, hX₂,
            w781859 w774950 (hψ σ X₁ X₂ hX₁ hX₂) hns, Or.inl (hψ σ X₁ X₂ hX₁ hX₂)⟩
      refine w943311 (w073369 w144036 w445303 w541321 w638893 w328628 w350212 w149453 w725057 w417243 w513829 w410659
        w146387 w403273 w376242 w627371 w177048 hΔ₁ w214667 w142671 hζ (P 0) (P 1) hR ψ rfl w774950 ρ hρ w401770 hwv w626395 h₁ h₂ hspec
        w119278 (Or.inr fun σ X₁ X₂ hX₁ hX₂ => hψ σ X₁ X₂ hX₁ hX₂)) ?_
      rw [mul_comm ((p : ℝ) ^ (1 / 4 : ℝ) / 18)]
      exact mul_le_mul_of_nonneg_left (w868841 w142671) (Nat.cast_nonneg _)
  have hγ : 0 ≤ (p : ℝ) ^ (1 / 4 : ℝ) / 18 := by positivity
  have w887421 := w598609 L ρ (algebraMap F L (w420111 (W 0))) (algebraMap F L (w420111 (W 1))) p N A
    (fun w => if (True ∧ ∃ v ∈ w215426 M p (w420111 (W 0)) (w420111 (W 1)), w262961 w v)
      then (p : ℝ) ^ (1 / 4 : ℝ) / 18 * w191320 (F := F) w else 0)
    hpp hR.pos.1 hR.pole w401770
    (fun w => by split_ifs <;> positivity)
    (fun w => by
      split_ifs with hw
      · obtain ⟨-, v, w573381, hwv⟩ := hw
        exact w169087 w v w573381 hwv
      · unfold w093904
        rw [mul_zero, add_zero]
        exact hbase w)
    (fun σ => by
      obtain ⟨ψ', τ₁, τ₂, hψ', hj₁, hj₂, w322423⟩ := hconj σ
      rw [w322423, ← hj₁, ← hj₂]
      exact hR.size ψ' τ₁ τ₂ hψ')
  rw [w465514, w465514] at w887421
  have hcov := w083205 (L := L) (w215426 M p (w420111 (W 0)) (w420111 (W 1)))
    (w424275 M p _ _) 1 ((p : ℝ) ^ (1 / 4 : ℝ) / 18)
    (2 * 10 ^ 30 * (ht (w420111 (W 0)) + ht (w420111 (W 1)) + log p ^ 3)) hγ (fun _ _ => True)
    (fun _ _ _ _ => ⟨0, trivial⟩) (fun _ => by convert w887421)
  rw [← w443472, Nat.cast_one, one_mul] at hcov
  have w463900 : 0 ≤ log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  have hX : 0 ≤ ht (w420111 (W 0)) + ht (w420111 (W 1)) + log p ^ 3 := by
    have h₁ : 0 ≤ ht (w420111 (W 0)) := by unfold ht; positivity
    have h₂ : 0 ≤ ht (w420111 (W 1)) := by unfold ht; positivity
    have h₃ : 0 ≤ log (p : ℝ) ^ 3 := pow_nonneg w463900 3
    linarith
  have w859713 : (10 : ℝ) ^ 36 = 10 ^ 30 * 10 ^ 6 := by norm_num
  have hK : 0 < (10 : ℝ) ^ 30 := by positivity
  rw [w859713]
  generalize w496085 M p (w420111 (W 0)) (w420111 (W 1)) = Q at hcov ⊢
  generalize ht (w420111 (W 0)) + ht (w420111 (W 1)) + log p ^ 3 = X at hcov hX ⊢
  generalize (p : ℝ) ^ (1 / 4 : ℝ) = y at hcov ⊢
  generalize (10 : ℝ) ^ 30 = K at hcov hK ⊢
  have hKX : 0 ≤ K * X := mul_nonneg hK.le hX
  nlinarith

end w387988
