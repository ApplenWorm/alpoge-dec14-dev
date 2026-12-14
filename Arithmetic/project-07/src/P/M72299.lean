module
public import P.M66912
public import P.M25666
public import P.M73365
public import P.M61091
public import P.M25506
public import P.M91963
public import P.M12858
public import P.M18471

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem w420899
    (w144036 : w341627) (w445303 : w032589) (w541321 : w673922) (w638893 : w964972)
    (w328628 : w786731) (w350212 : w039463) (w149453 : w198060) (w725057 : w871048)
    (w417243 : w828645) (w513829 : w207341) (w410659 : w210971) (w146387 : w670075)
    (w403273 : w356851) (w376242 : w205310)
    {W₁ W₂ : WeierstrassCurve F} (hΔ₁ : W₁.Δ ≠ 0) (w214667 : W₂.Δ ≠ 0) {p : ℕ} [Fact p.Prime]
    (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P₁ : w478571 F L W₁ p ι ζ)
    (P₂ : w478571 F L W₂ p ι ζ) {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → w012249 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → w012249 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : w076961 t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ht : t ≠ 0) (ρ : L) (hρ : ι ρ = R ψ P₁.τ P₂.τ) (w401770 : ρ ≠ 0)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)} (hwv : w262961 w v)
    (w626395 : w698702 v (6 * p : F) = 0)
    (M : ℕ) (hM : M ^ 2 ≤ p) (h₁ : 0 < -w698702 v (w420111 W₁) ∧ -w698702 v (w420111 W₁) < M)
    (h₂ : 0 < -w698702 v (w420111 W₂) ∧ -w698702 v (w420111 W₂) < M)
    (w119278 : ∃ (σ : L ≃ₐ[F] L) (M₁ M₂ : Matrix (Fin 2) (Fin 2) (ZMod p)), w432164 w σ ∧
      w384601 P₁.e σ M₁ ∧ w384601 P₂.e σ M₂ ∧ (∀ s : ZMod p, M₁ ≠ s • 1) ∧
      v463674 ψ M₁ M₂) :
    w093904 p A N ρ (algebraMap F L (w420111 W₁)) (algebraMap F L (w420111 W₂)) w
      (w191320 (F := F) w * w565808 p) := by
  obtain ⟨σ, M₁, M₂, hσ, hM₁, hM₂, hns, hc⟩ := w119278
  have hpP : p.Prime := Fact.out
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpP.pos
  obtain ⟨n₁, hn₁⟩ := Int.eq_ofNat_of_zero_le h₁.1.le
  obtain ⟨n₂, hn₂⟩ := Int.eq_ofNat_of_zero_le h₂.1.le
  have w087368 : 0 < n₁ := by have := h₁.1; rw [hn₁] at this; exact_mod_cast this
  have w963516 : 0 < n₂ := by have := h₂.1; rw [hn₂] at this; exact_mod_cast this
  have w364632 : n₁ < M := by have := h₁.2; rw [hn₁] at this; exact_mod_cast this
  have w565769 : n₂ < M := by have := h₂.2; rw [hn₂] at this; exact_mod_cast this
  have w554052 : n₁ ^ 2 < p := lt_of_lt_of_le (Nat.pow_lt_pow_left w364632 two_ne_zero) hM
  have w680764 : n₂ ^ 2 < p := lt_of_lt_of_le (Nat.pow_lt_pow_left w565769 two_ne_zero) hM
  have hMp : M ≤ p := le_trans (Nat.le_self_pow two_ne_zero M) hM
  have w559451 : n₁ < p := by nlinarith
  have w421025 : n₂ < p := by nlinarith
  have he : 0 < w191320 (F := F) w := w.asIdeal.ramificationIdx_pos (𝓞 F)
  set e := w191320 (F := F) w with w878028
  obtain ⟨K, hK, hsum⟩ := w776656 hp w087368 w963516 w554052 w680764
  set Λ : ℝ := (w698702 w (n : L) : ℝ) + N * (e * w565808 p) with hΛ
  obtain ⟨Ω, _, _, ν, κ, x₁, x₂, g₁, g₂, ε₁, ε₂, r₁, r₂, D₁, hν, hκ, hx₁, hx₂, hg₁, hg₂, hε₁, hε₂,
    w331259, w520702, hr, w731726⟩ := w625809 w144036 w445303 w541321 w638893 w328628 w350212 w149453 w725057 w417243 w513829 w410659 w146387
      w403273 w376242 hΔ₁ w214667 hp hζ P₁ P₂ hR ψ hψ ρ hρ hwv w626395
      ⟨h₁.1, by rw [hn₁]; exact_mod_cast w559451⟩ ⟨h₂.1, by rw [hn₂]; exact_mod_cast w421025⟩
      σ M₁ M₂ hσ hM₁ hM₂ Λ
  set ψ' := g₂⁻¹ * ψ * g₁ with hψ'
  have hdet' : ψ'.det = t := by
    rw [hψ', Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, hg₁, hg₂, hψ]
    simp
  have hr₁ : r₁ ≠ 0 := by
    rintro rfl
    apply hns ε₁
    rw [w331259]
    have h1 : !![(1 : ZMod p), 0; 0, 1] = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [h1, mul_one, Matrix.mul_nonsing_inv _ (by rw [hg₁]; exact isUnit_one)]
  have w249481 : ∀ k : ℕ, 0 < k → k < p → (k : ZMod p) ≠ 0 := by
    intro k hk hkp h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd hk h) (not_le.2 hkp)
  have w449104 : r₁ * (n₂ : ZMod p) = r₂ * n₁ := by
    rw [hn₁, hn₂] at hr
    simpa using hr
  obtain ⟨w754179, w353262⟩ := w793897 (by omega) hg₁ hg₂ hε₁ hε₂ w331259 w520702
    (w249481 n₁ w087368 w559451) (w249481 n₂ w963516 w421025) w449104 hr₁ (hψ ▸ ht) hc
  let f : ℕ → ℕ × ZMod p × ℕ := fun k => (k * n₂, ((k * n₂ : ℕ) : ZMod p) / ψ' 0 0 * ψ' 0 1, k * n₁)
  let s : Finset (ℕ × ZMod p × ℕ) := (Finset.Icc 1 K).image f
  have hf : Set.InjOn f (Finset.Icc 1 K : Set ℕ) := by
    intro k _ k' _ h
    exact Nat.eq_of_mul_eq_mul_right w963516 (congrArg Prod.fst h)
  have w619434 : ∀ z ∈ s, w109447 ψ' !![(z.1 : ℤ), (z.2.1.val : ℤ); 0, (z.2.2 : ℤ)] := by
    intro z hz
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hz
    exact w239717 (hdet' ▸ ht) w754179 w353262 (Finset.mem_Icc.1 hk).1 w087368 w963516
      (hK k hk).1 (hK k hk).2
  obtain ⟨w679713, G, -, hcusp⟩ := hR.w013419 ψ' s hdet' w619434
  set l₁ : ℝ := e * n₁ / p with hl₁
  set l₂ : ℝ := e * n₂ / p with hl₂
  have w982782 : 0 < l₁ := by positivity
  have w931442 : 0 < l₂ := by positivity
  have w681869 : ν x₁ = l₁ := by rw [hx₁, hn₁]; simp [hl₁]; rfl
  have hx₂' : ν x₂ = l₂ := by rw [hx₂, hn₂]; simp [hl₂]; rfl
  have hs : ∀ z ∈ s, (z.1 : ℝ) * l₁ = z.2.2 * l₂ := by
    intro z hz
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [f, hl₁, hl₂]
    push_cast
    ring
  obtain ⟨D₂, w027689⟩ := w444369 ν κ hκ w982782 w931442 w681869 hx₂' w679713 G N s hs
  set D := max D₁ D₂
  set g : ℕ → ℕ → w012249 p := fun a b => MvPowerSeries.coeff
    (Finsupp.single 0 a + Finsupp.single 1 b) (G * ∏ z ∈ s, (MvPowerSeries.X 1 ^ z.2.2 -
      MvPowerSeries.C (w679713 ^ z.2.1.val) * MvPowerSeries.X 0 ^ z.1) ^ N) with hg
  have w886106 : w146322 κ (fun a b => ∑ i, ∑ i', m ψ' i i' * β i a * β i' b) x₁ x₂ D =
      (n : Ω) * w146322 κ g x₁ x₂ D := by
    unfold w146322
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h := hcusp (Finsupp.single 0 a + Finsupp.single 1 b)
    simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, ite_true, one_ne_zero,
      zero_ne_one, ite_false, add_zero, zero_add] at h
    dsimp only [g]
    rw [h, map_mul, map_natCast]
    ring
  have w607361 : (n : L) ≠ 0 := by exact_mod_cast hR.pos.2.ne'
  have w586594 : ν (algebraMap L Ω (n : L)) = ((w698702 w (n : L) : ℝ) : WithTop ℝ) := hν _ w607361
  have hT : (((w698702 w (n : L) : ℝ) + N * (e * w565808 p) : ℝ) : WithTop ℝ) ≤
      ν (w146322 κ (fun a b => ∑ i, ∑ i', m ψ' i i' * β i a * β i' b) x₁ x₂ D) := by
    rw [w886106, AddValuation.map_mul, ← map_natCast (algebraMap L Ω), w586594, WithTop.coe_add]
    refine add_le_add le_rfl (le_trans ?_ (w027689 D (le_max_right _ _)))
    refine WithTop.coe_le_coe.2 ?_
    have hsum' : ∑ z ∈ s, (z.1 : ℝ) * l₁ = e * ∑ k ∈ Finset.Icc 1 K, (k : ℝ) * n₂ * n₁ / p := by
      rw [Finset.sum_image hf, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [f, hl₁]
      push_cast
      ring
    rw [hsum']
    have w681963 : (0 : ℝ) ≤ e := by positivity
    unfold w565808
    have := mul_le_mul_of_nonneg_left hsum w681963
    have hN : (0 : ℝ) ≤ N := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this hN]
  have hX := AddValuation.map_add ν
    (algebraMap L Ω ((n : L) * ρ) * x₁ ^ A * x₂ ^ A -
      w146322 κ (fun a b => ∑ i, ∑ i', m ψ' i i' * β i a * β i' b) x₁ x₂ D)
    (w146322 κ (fun a b => ∑ i, ∑ i', m ψ' i i' * β i a * β i' b) x₁ x₂ D)
  rw [sub_add_cancel] at hX
  have w757845 : ((Λ : ℝ) : WithTop ℝ) ≤ ν (algebraMap L Ω ((n : L) * ρ) * x₁ ^ A * x₂ ^ A) :=
    le_trans (le_min (w731726 D (le_max_left _ _)) hT) hX
  rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_pow, AddValuation.map_pow,
    map_mul, AddValuation.map_mul, w586594, hν ρ w401770, w681869, hx₂'] at w757845
  have key : Λ ≤ (w698702 w (n : L) : ℝ) + w698702 w ρ + A * l₁ + A * l₂ := by
    rw [← WithTop.coe_nsmul, ← WithTop.coe_nsmul, ← WithTop.coe_add, ← WithTop.coe_add,
      ← WithTop.coe_add, WithTop.coe_le_coe, nsmul_eq_mul, nsmul_eq_mul] at w757845
    exact w757845
  unfold w093904 w642484
  rw [w835629 hwv, w835629 hwv]
  have hv₁ : w698702 v (w420111 W₁) = -(n₁ : ℤ) := by omega
  have hv₂ : w698702 v (w420111 W₂) = -(n₂ : ℤ) := by omega
  rw [hv₁, hv₂]
  have hm₁ : min 0 (((e : ℤ) * -(n₁ : ℤ) : ℤ) : ℝ) = -(e * n₁ : ℝ) := by
    push_cast
    rw [min_eq_right (by nlinarith [he, w087368])]
    ring
  have hm₂ : min 0 (((e : ℤ) * -(n₂ : ℤ) : ℤ) : ℝ) = -(e * n₂ : ℝ) := by
    push_cast
    rw [min_eq_right (by nlinarith [he, w963516])]
    ring
  rw [hm₁, hm₂]
  rw [hΛ, hl₁, hl₂] at key
  have hA : (A : ℝ) / p * (-(e * n₁ : ℝ) + -(e * n₂)) = -(A * (e * n₁ / p) + A * (e * n₂ / p)) := by
    field_simp
    ring
  rw [hA]
  linarith

end w387988
