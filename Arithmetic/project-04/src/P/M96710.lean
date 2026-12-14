import P.M06524
import P.M94719

open w439130.w772194 w439130.V.w052580 MvPolynomial

namespace w439130.w772194.w367944

variable {k K F : Type} [Field k] [CharZero k] [Field K] [Algebra k K] {m : ℕ} {ξ : Fin (m + 1) → K}
  [Algebra (MvPolynomial (Fin (m + 1)) k) K] [Field F] [Algebra (MvPolynomial (Fin (m + 1)) k) F]
  [IsFractionRing (MvPolynomial (Fin (m + 1)) k) F] [Algebra F K]
  [IsScalarTower (MvPolynomial (Fin (m + 1)) k) F K] [FiniteDimensional F K]

omit [CharZero k] [Algebra k K] [IsFractionRing (MvPolynomial (Fin (m + 1)) k) F]
  [FiniteDimensional F K] in
theorem w032506 (q : MvPolynomial (Fin (m + 1)) k) (w : K) :
    Algebra.trace F K (algebraMap (MvPolynomial (Fin (m + 1)) k) K q * w) =
      algebraMap (MvPolynomial (Fin (m + 1)) k) F q * Algebra.trace F K w := by
  rw [IsScalarTower.algebraMap_apply (MvPolynomial (Fin (m + 1)) k) F K, ← Algebra.smul_def,
    LinearMap.map_smul, smul_eq_mul]

theorem w982137 (w134881 : w852888) (hξ : AlgebraicIndependent k ξ)
    (hφ : ∀ p, algebraMap (MvPolynomial (Fin (m + 1)) k) K p = aeval ξ p)
    {ι : Type} [Fintype ι] (bv : ι → K) (Δ : MvPolynomial (Fin (m + 1)) k) (hΔ : Δ ≠ 0)
    (w637352 : ∀ z : K, (∀ a, Algebra.trace F K (z * bv a) ∈
      (algebraMap (MvPolynomial (Fin (m + 1)) k) F).range) →
        IsIntegral (MvPolynomial (Fin (m + 1)) k)
          (algebraMap (MvPolynomial (Fin (m + 1)) k) K Δ * z))
    {C0 : ℕ} (w819175 : ∀ a, w557413 k ξ C0 (bv a)) (Y : v827334 k K) (h : MvPolynomial (Fin (m + 1)) k)
    (w767044 : h ≠ 0) (hhx : ∀ b, IsIntegral (MvPolynomial (Fin (m + 1)) k)
      (algebraMap (MvPolynomial (Fin (m + 1)) k) K h * Y.x b))
    {E j i r : ℕ} (s : Fin r → K) (h0 : ∀ t, w884518 k Y.x ξ E j t → t = 0)
    (w745081 : LinearIndependent k s) (hs : ∀ a, w884518 k Y.x ξ E (j + i) (s a)) :
    r ≤ Fintype.card ι * (i * (j + i + C0 + 1) ^ m) := by
  classical
  have : Infinite k := Infinite.of_injective _ Nat.cast_injective
  have hinj := w621515 hξ hφ
  have w950038 := IsFractionRing.injective (MvPolynomial (Fin (m + 1)) k) F
  obtain ⟨a, ha⟩ := w553152 (mul_ne_zero hΔ w767044)
  have w159769 : Prime (X 0 - C a : MvPolynomial (Fin (m + 1)) k) := w622678 a
  have hlg : ¬ (X 0 - C a) ∣ Δ * h ^ E := by
    intro hd
    rcases w159769.dvd_or_dvd hd with h1 | h1
    · exact ha (dvd_mul_of_dvd_left h1 _)
    · exact ha (dvd_mul_of_dvd_right (w159769.dvd_of_dvd_pow h1) _)
  have w592256 : ∀ w, w557413 k ξ (j + i) w → ∀ e, ∃ p : MvPolynomial (Fin (m + 1)) k,
      p.totalDegree ≤ j + i + C0 ∧ Algebra.trace F K (w * bv e) =
        algebraMap (MvPolynomial (Fin (m + 1)) k) F p :=
    fun w hw e => w261459 w134881 hξ hφ (hw.mul (w819175 e))
  choose p hpdeg hp using fun α => w592256 (s α) (w884518.v202846 Y (hs α))
  let v : Fin r → (ι × (Fin i × (Fin m → Fin (j + i + C0 + 1))) → k) :=
    fun α w368920 => w113544 a i (j + i + C0) (p α w368920.1) w368920.2
  by_contra hr
  rw [not_le] at hr
  have hnot : ¬ LinearIndependent k v := by
    intro w573381
    have := w573381.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
      Fintype.card_fun] at this
    omega
  obtain ⟨c, hc, α0, hα0⟩ := Fintype.not_linearIndependent_iff.1 hnot
  have hzs : w884518 k Y.x ξ E (j + i) (∑ α, algebraMap k K (c α) * s α) :=
    w884518.w989086 c s hs
  have w333658 : ∑ α, algebraMap k K (c α) * s α ≠ 0 := by
    intro hz
    have := Fintype.linearIndependent_iff.1 w745081 c (by simpa [Algebra.smul_def] using hz)
    exact hα0 (this α0)
  choose w044465 w543391 hpz using w592256 _ (w884518.v202846 Y hzs)
  have w839977 : ∀ c : k, algebraMap k K c = algebraMap (MvPolynomial (Fin (m + 1)) k) K (C c) :=
    fun c => by rw [hφ, aeval_C]
  have w245077 : ∀ e, w044465 e = ∑ α, C (c α) * p α e := by
    intro e
    apply w950038
    rw [← hpz e, map_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [RingHom.map_mul (algebraMap _ F), ← hp α e, w839977, mul_assoc, w032506]
  have w800715 : ∀ e, w113544 a i (j + i + C0) (w044465 e) = 0 := by
    intro e
    funext t
    have := congrFun hc (e, t)
    rw [w245077 e, map_sum]
    simpa [v, C_mul', map_smul] using this
  have hdvd : ∀ e, (X 0 - C a) ^ i ∣ w044465 e := fun e => w318103 (w543391 e) (w800715 e)
  choose q hq using hdvd
  have w308160 : algebraMap (MvPolynomial (Fin (m + 1)) k) K (X 0 - C a) ≠ 0 :=
    (map_ne_zero_iff _ hinj).2 w159769.ne_zero
  set z := ∑ α, algebraMap k K (c α) * s α with w287964
  set u := (algebraMap (MvPolynomial (Fin (m + 1)) k) K (X 0 - C a) ^ i)⁻¹ * z with w428303
  have hzu : z = algebraMap (MvPolynomial (Fin (m + 1)) k) K (X 0 - C a) ^ i * u := by
    rw [w428303, mul_inv_cancel_left₀ (pow_ne_zero _ w308160)]
  have w818384 : IsIntegral (MvPolynomial (Fin (m + 1)) k)
      (algebraMap (MvPolynomial (Fin (m + 1)) k) K Δ * u) := by
    apply w637352
    intro e
    refine ⟨q e, ?_⟩
    have h1 := hpz e
    rw [hq e, RingHom.map_mul (algebraMap _ F), hzu, mul_assoc, ← map_pow (algebraMap _ K),
      w032506] at h1
    exact (mul_left_cancel₀ ((map_ne_zero_iff _ w950038).2 (pow_ne_zero _ w159769.ne_zero)) h1).symm
  have hus : w884518 k Y.x ξ E j u := by
    intro b
    change w557413 k ξ j _
    refine w421158 (F := F) w134881 hξ hφ w159769 (w200865 a) hlg (i := i) ?_ ?_
    · have := hzs b
      rw [hzu, mul_assoc] at this
      exact this
    · have : algebraMap (MvPolynomial (Fin (m + 1)) k) K (Δ * h ^ E) * (u * Y.x b ^ E) =
          (algebraMap (MvPolynomial (Fin (m + 1)) k) K Δ * u) *
            (algebraMap (MvPolynomial (Fin (m + 1)) k) K h * Y.x b) ^ E := by
        rw [map_mul, map_pow]
        ring
      rw [this]
      exact w818384.mul ((hhx b).pow E)
  apply w333658
  rw [hzu, h0 u hus, mul_zero]

end w439130.w772194.w367944
