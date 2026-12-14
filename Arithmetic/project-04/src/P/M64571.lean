module
public import P.M66912
public import P.M25666
public import P.M78478
public import P.M90015

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section Order

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private theorem w830562 {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    w698702 w (x * y) = w698702 w x + w698702 w y := by
  unfold w698702
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private theorem w812393 (x : L) (k : ℤ) : w698702 w (x ^ k) = k * w698702 w x := by
  unfold w698702
  rw [map_zpow₀, WithZero.log_zpow, smul_eq_mul]
  ring

private theorem w747972 (x : L) : w698702 w x⁻¹ = -w698702 w x := by
  simpa using w812393 w x (-1)

private theorem w830758 {x : L} (hx : x ≠ 0) : 0 ≤ w698702 w x ↔ w.valuation L x ≤ 1 := by
  unfold w698702
  rw [neg_nonneg, ← WithZero.exp_le_exp, WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx),
    WithZero.exp_zero]

private theorem w158571 (s : Finset L) (hs : ∀ x ∈ s, x ≠ 0) :
    w698702 w (∏ x ∈ s, x) = ∑ x ∈ s, w698702 w x := by
  induction s using Finset.induction_on with
  | empty => simp [w698702]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      w830562 w (hs a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.2 fun x hx => hs x (Finset.mem_insert_of_mem hx)),
      ih fun x hx => hs x (Finset.mem_insert_of_mem hx)]

end Order
section Inertia

variable {F L : Type} [Field F] [Field L] [NumberField L] [Algebra F L]

private theorem w432164.w005303 {w : HeightOneSpectrum (𝓞 L)} {σ : L ≃ₐ[F] L}
    (hσ : w432164 w σ) {x : L} (hx : w.valuation L x ≤ 1) : w.valuation L (σ x) ≤ 1 := by
  have h : σ x = x + (σ x - x) := by ring
  rw [h]
  exact Valuation.map_add_le _ hx (hσ x hx).le

private theorem w432164.w416687 {w : HeightOneSpectrum (𝓞 L)} {σ : L ≃ₐ[F] L}
    (hσ : w432164 w σ) {x : L} (hx : w.valuation L x < 1) : w.valuation L (σ x) < 1 := by
  have h : σ x = x + (σ x - x) := by ring
  rw [h]
  exact Valuation.map_add_lt _ hx (hσ x hx.le)

private theorem w432164.mul {w : HeightOneSpectrum (𝓞 L)} {σ τ : L ≃ₐ[F] L}
    (hσ : w432164 w σ) (hτ : w432164 w τ) : w432164 w (σ * τ) := by
  intro x hx
  have h : (σ * τ) x - x = σ (τ x - x) + (σ x - x) := by
    rw [AlgEquiv.mul_apply, map_sub]
    ring
  rw [h]
  exact Valuation.map_add_lt _ (hσ.w416687 (hτ x hx)) (hσ x hx)

private theorem w921903 (w : HeightOneSpectrum (𝓞 L)) : w432164 w (1 : L ≃ₐ[F] L) :=
  fun x _ => by simp

private def w087148 [FiniteDimensional F L] (w : HeightOneSpectrum (𝓞 L)) : Subgroup (L ≃ₐ[F] L) where
  carrier := {σ | w432164 w σ}
  one_mem' := w921903 w
  mul_mem' hσ hτ := w432164.mul hσ hτ
  inv_mem' := by
    intro σ hσ
    have w462571 : ∀ n : ℕ, w432164 w (σ ^ n) := by
      intro n
      induction n with
      | zero => exact w921903 w
      | succ n ih => rw [pow_succ]; exact ih.mul hσ
    have h : σ ^ (orderOf σ - 1) = σ⁻¹ := by
      rw [← mul_eq_one_iff_eq_inv, ← pow_succ, Nat.sub_add_cancel (orderOf_pos σ),
        pow_orderOf_eq_one]
    show w432164 w σ⁻¹
    rw [← h]
    exact w462571 _

private theorem w400801 {w : HeightOneSpectrum (𝓞 L)} {τ : L ≃ₐ[F] L}
    (hτ : ∀ x : L, w.valuation L x ≤ 1 → w.valuation L (τ x) ≤ 1) {ϖ : L}
    (hϖ : w698702 w ϖ = 1) {x : L} (hx : x ≠ 0) : w698702 w (τ x) = w698702 w x * w698702 w (τ ϖ) := by
  have w845218 : ϖ ≠ 0 := by
    rintro rfl
    simp [w698702] at hϖ
  have w532320 : ϖ ^ w698702 w x ≠ 0 := zpow_ne_zero _ w845218
  set u := x * (ϖ ^ w698702 w x)⁻¹ with w428303
  have hu0 : u ≠ 0 := mul_ne_zero hx (inv_ne_zero w532320)
  have w924464 : τ u ≠ 0 := by simpa using hu0
  have hu : w698702 w u = 0 := by
    rw [w830562 w hx (inv_ne_zero w532320), w747972, w812393, hϖ]
    ring
  have w210116 : w698702 w (τ u) = 0 := by
    have h1 : 0 ≤ w698702 w (τ u) :=
      (w830758 w w924464).2 (hτ u ((w830758 w hu0).1 hu.ge))
    have hu' : w698702 w u⁻¹ = 0 := by rw [w747972, hu, neg_zero]
    have h2 : 0 ≤ w698702 w (τ u⁻¹) :=
      (w830758 w (by simpa using hu0)).2
        (hτ _ ((w830758 w (inv_ne_zero hu0)).1 hu'.ge))
    rw [map_inv₀, w747972] at h2
    omega
  have hx' : x = u * ϖ ^ w698702 w x := by
    rw [w428303, mul_assoc, inv_mul_cancel₀ w532320, mul_one]
  conv_lhs => rw [hx']
  rw [map_mul, map_zpow₀, w830562 w w924464 (zpow_ne_zero _ (by simpa using w845218)), w210116,
    w812393]
  ring

private theorem w142054 [FiniteDimensional F L] {w : HeightOneSpectrum (𝓞 L)} {σ : L ≃ₐ[F] L}
    (hσ : σ ∈ w087148 w) (x : L) : w698702 w (σ x) = w698702 w x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  obtain ⟨ϖ, w451938⟩ := w.valuation_exists_uniformizer L
  have hϖ : w698702 w ϖ = 1 := by simp [w698702, w451938]
  have w845218 : ϖ ≠ 0 := by
    rintro rfl
    simp [w698702] at hϖ
  have hσ' : w432164 w σ⁻¹ := (w087148 w).inv_mem hσ
  have hc : w698702 w (σ ϖ) * w698702 w (σ⁻¹ ϖ) = 1 := by
    have h := w400801 (τ := σ⁻¹) (fun y hy => hσ'.w005303 hy) hϖ
      (x := σ ϖ) (by simpa using w845218)
    rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply, hϖ] at h
    exact h.symm
  have hc0 : 0 ≤ w698702 w (σ ϖ) :=
    (w830758 w (by simpa using w845218)).2
      ((show w432164 w σ from hσ).w005303 ((w830758 w w845218).1 (by omega)))
  have hc1 : w698702 w (σ ϖ) = 1 := Int.eq_one_of_mul_eq_one_right hc0 hc
  rw [w400801 (fun y hy => (show w432164 w σ from hσ).w005303 hy) hϖ hx, hc1,
    mul_one]

end Inertia
section Torsion

variable {F L : Type} [Field F] [Field L] [Algebra F L] {W : WeierstrassCurve F} {p : ℕ}

private theorem w384601.w717409
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} (he : Function.Injective e)
    {σ : L ≃ₐ[F] L} {M M' : Matrix (Fin 2) (Fin 2) (ZMod p)} (h : w384601 e σ M)
    (h' : w384601 e σ M') : M = M' := by
  have w573381 : ∀ v, M.mulVec v = M'.mulVec v := fun v => he ((h v).symm.trans (h' v))
  ext i j
  simpa [Matrix.mulVec_single_one] using congrFun (w573381 (Pi.single j 1)) i

private theorem w858606 (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) :
    w384601 e (1 : L ≃ₐ[F] L) 1 := by
  intro v
  rw [Matrix.one_mulVec]
  generalize e v = P
  cases P <;> rfl

private theorem w384601.mul {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point}
    {σ τ : L ≃ₐ[F] L} {M N : Matrix (Fin 2) (Fin 2) (ZMod p)} (hσ : w384601 e σ M)
    (hτ : w384601 e τ N) : w384601 e (σ * τ) (M * N) := by
  intro v
  have hc : ((σ * τ : L ≃ₐ[F] L) : L →ₐ[F] L) = (σ : L →ₐ[F] L).comp (τ : L →ₐ[F] L) :=
    AlgHom.ext fun _ => rfl
  rw [hc, ← WeierstrassCurve.Affine.Point.map_map, hτ v, hσ, Matrix.mulVec_mulVec]

private theorem w439809 [Fact p.Prime]
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} (he : Function.Injective e)
    (w681963 : ∀ T, p • T = 0 → T ∈ e.range) (σ : L ≃ₐ[F] L) :
    ∃ M : Matrix (Fin 2) (Fin 2) (ZMod p), w384601 e σ M := by
  set φ := WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L)
  have hmem : ∀ v, φ (e v) ∈ e.range := by
    intro v
    refine w681963 _ ?_
    have w573381 : p • v = 0 := by
      ext i
      simp
    rw [← map_nsmul, ← map_nsmul, w573381, map_zero, map_zero]
  choose g hg using hmem
  have w081924 : ∀ a b, g (a + b) = g a + g b := by
    intro a b
    apply he
    rw [hg, map_add, map_add, map_add, hg, hg]
  let f : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) :=
    { toFun := g
      map_zero' := he (by rw [hg, map_zero, map_zero])
      map_add' := w081924 }
  refine ⟨LinearMap.toMatrix' (f.toZModLinearMap p), fun v => ?_⟩
  rw [LinearMap.toMatrix'_mulVec]
  exact (hg v).symm

private noncomputable def w784297 [Fact p.Prime]
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} (he : Function.Injective e)
    (w681963 : ∀ T, p • T = 0 → T ∈ e.range) : (L ≃ₐ[F] L) →* (Matrix (Fin 2) (Fin 2) (ZMod p))ˣ :=
  MonoidHom.toHomUnits
    { toFun := fun σ => (w439809 he w681963 σ).choose
      map_one' := (w439809 he w681963 1).choose_spec.w717409 he
        (w858606 e)
      map_mul' := fun σ τ => (w439809 he w681963 (σ * τ)).choose_spec.w717409 he
        ((w439809 he w681963 σ).choose_spec.mul
          (w439809 he w681963 τ).choose_spec) }

private theorem w210504 [Fact p.Prime]
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} (he : Function.Injective e)
    (w681963 : ∀ T, p • T = 0 → T ∈ e.range) (σ : L ≃ₐ[F] L) :
    w384601 e σ (w784297 he w681963 σ : Matrix (Fin 2) (Fin 2) (ZMod p)) :=
  (w439809 he w681963 σ).choose_spec

end Torsion
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem w932762
    (w144036 : w341627) (w445303 : w032589) (w541321 : w673922) (w638893 : w964972)
    (w328628 : w786731) (w350212 : w039463) (w149453 : w198060) (w725057 : w871048)
    (w417243 : w828645) (w513829 : w207341) (w541714 : w323510) (w410659 : w210971)
    (w146387 : w670075) (w403273 : w356851) (w376242 : w205310)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (P : w478571 F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : w262961 w v) (w626395 : w698702 v (6 * p : F) = 0)
    (w573381 : 0 < -w698702 v (w420111 W) ∧ -w698702 v (w420111 W) < p) :
    ∃ (σ : L ≃ₐ[F] L) (M : Matrix (Fin 2) (Fin 2) (ZMod p)), w432164 w σ ∧
      w384601 P.e σ M ∧ orderOf M = p := by
  obtain ⟨y, hy0, w043907, m, hm, w895458⟩ := w590867 w144036 w445303 w541321 w638893 w328628
    w350212 w149453 w725057 w417243 w513829 w541714 w410659 w146387 w403273 w376242 hΔ hp hζ P hwv w626395 w573381
  by_contra w713276
  set I := w087148 (F := F) w with hI
  set ρ := (w784297 P.w792893 P.w634639).comp I.subtype with hρ
  have hcard : ¬ p ∣ Nat.card ρ.range := by
    intro hd
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hd
    obtain ⟨σ, hσ⟩ := g.2
    have w472461 : orderOf ((ρ σ : (Matrix (Fin 2) (Fin 2) (ZMod p))ˣ) :
        Matrix (Fin 2) (Fin 2) (ZMod p)) = p := by
      rw [orderOf_units, hσ, Subgroup.orderOf_coe, hg]
    exact w713276 ⟨σ, _, σ.2, w210504 P.w792893 P.w634639 (σ : L ≃ₐ[F] L),
      w472461⟩
  have w441061 : ρ.ker ≤ MulAction.stabilizer I y := by
    intro σ hσ
    rw [MulAction.mem_stabilizer_iff]
    have h1 : (w784297 P.w792893 P.w634639 (σ : L ≃ₐ[F] L) :
        Matrix (Fin 2) (Fin 2) (ZMod p)) = 1 := by
      rw [MonoidHom.mem_ker] at hσ
      exact congrArg Units.val hσ
    have h2 := w210504 P.w792893 P.w634639 (σ : L ≃ₐ[F] L)
    rw [h1] at h2
    exact w043907 _ h2
  have hk : ¬ p ∣ (MulAction.orbit I y).ncard := by
    rw [← MulAction.index_stabilizer]
    exact fun h => hcard ((Subgroup.index_ker ρ) ▸ h.trans (Subgroup.index_dvd_of_le w441061))
  have hfin : (MulAction.orbit I y).Finite := Set.finite_range fun g : I => g • y
  set s := hfin.toFinset with w333378
  have hmem : ∀ x, x ∈ s ↔ ∃ g : I, (g : L ≃ₐ[F] L) y = x := by
    intro x
    rw [Set.Finite.mem_toFinset, MulAction.mem_orbit_iff]
    rfl
  have hs : ∀ x ∈ s, x ≠ 0 ∧ w698702 w x = w698702 w y := by
    intro x hx
    obtain ⟨g, rfl⟩ := (hmem x).1 hx
    exact ⟨by simpa using hy0, w142054 g.2 y⟩
  have w531444 : w698702 w (∏ x ∈ s, x) = s.card * w698702 w y := by
    rw [w158571 w s fun x hx => (hs x hx).1, Finset.sum_congr rfl fun x hx => (hs x hx).2,
      Finset.sum_const, nsmul_eq_mul]
  have hfix : ∀ σ ∈ I, σ (∏ x ∈ s, x) = ∏ x ∈ s, x := by
    intro σ hσ
    rw [map_prod]
    refine Finset.prod_nbij' (fun x => σ x) (fun x => σ.symm x) ?_ ?_ ?_ ?_ fun _ _ => rfl
    · intro x hx
      obtain ⟨g, rfl⟩ := (hmem x).1 hx
      exact (hmem _).2 ⟨⟨σ, hσ⟩ * g, rfl⟩
    · intro x hx
      obtain ⟨g, rfl⟩ := (hmem x).1 hx
      exact (hmem _).2 ⟨⟨σ, hσ⟩⁻¹ * g, rfl⟩
    · intro x _
      simp
    · intro x _
      simp
  have hN : 0 < w191320 (F := F) w := w.asIdeal.ramificationIdx_pos (𝓞 F)
  have w392499 : ¬ (w191320 (F := F) w : ℤ) ∣ w698702 w (∏ x ∈ s, x) := by
    rw [w531444]
    rintro ⟨t, ht⟩
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
    have h1 : (w191320 (F := F) w : ℤ) * (s.card * m) =
        w191320 (F := F) w * (p * t) := by
      linear_combination (-(s.card : ℤ)) * w895458 + (p : ℤ) * ht
    have h2 := mul_left_cancel₀ (by exact_mod_cast hN.ne') h1
    rcases hpz.dvd_or_dvd ⟨t, h2⟩ with h3 | h3
    · rw [← Set.ncard_eq_toFinset_card _ hfin] at h3
      exact hk (Int.natCast_dvd_natCast.mp h3)
    · exact hm h3
  obtain ⟨σ, hσ, w401600⟩ := w475064 hwv _ w392499
  exact w401600 (hfix σ hσ)

end w387988
