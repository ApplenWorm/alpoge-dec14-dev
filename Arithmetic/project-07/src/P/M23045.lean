module
public import P.M60600
public import P.M45193
public import P.M75586
public import P.M59035
public import P.M03569
public import P.M35651
public import P.M32565
public import P.M29589
public import P.M71129
public import P.M89790
public import P.M57173
public import P.M65979

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma w688638 {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (q : HeightOneSpectrum (𝓞 K)) :
    ∃ w : HeightOneSpectrum (𝓞 L), w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal := by
  have hinj : Function.Injective (algebraMap (𝓞 K) (𝓞 L)) :=
    FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L)
  have := q.isMaximal
  obtain ⟨Q, hQ, hQq⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 L) q.asIdeal
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]; exact bot_le)
  refine ⟨⟨Q, hQ.isPrime, fun h => q.ne_bot ?_⟩, hQq⟩
  rw [← hQq, h, Ideal.under, Ideal.comap_bot_of_injective _ hinj]

private lemma w525206 (hT : w434199) {F : Type} [Field F]
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ) (Λ : PeriodPair)
    (hΛ : w266749 (W.map σ) Λ) (τ : ℍ) (w455007 : (τ : ℂ) = Λ.ω₁ / Λ.ω₂)
    (w226363 : ∀ α : ℂ, (∀ ω ∈ (w177084 τ).lattice, α * ω ∈ (w177084 τ).lattice) → ∃ n : ℤ, α = n) :
    w420111 W ≠ 0 ∧ w420111 W ≠ 1728 := by
  have w870431 : (W.map σ).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero σ).2 hΔ
  have w513829 := w432647 hT.w383786 _ w870431 Λ hΛ τ w455007
  have w428092 : w420111 (W.map σ) = σ (w420111 W) := by
    simp only [w420111, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ, map_div₀, map_pow]
  by_contra hcon
  have w254759 : w949631 τ = 0 ∨ w949631 τ = 1728 := by
    rw [w513829, w428092]
    rcases not_and_or.1 hcon with h | h
    · exact Or.inl (by rw [not_not.1 h, map_zero])
    · exact Or.inr (by rw [not_not.1 h]; exact map_ofNat σ 1728)
  obtain ⟨α, hα, w470264⟩ := w980443 hT.w084097 hT.w383786 τ w254759
  obtain ⟨n, hn⟩ := w226363 α hα
  exact w470264 n hn

theorem w300985 (hT : w434199) (w462405 : w329416) (w887421 : w565142)
    (w282145 : w101740) (hD : w275742) (w703352 : w293809)
    (hL : w860681) : w533890 := by
  intro F _ _ W σ p hΔ w624850 hp w619423
  have : Fact p.Prime := ⟨hp⟩
  have hh : 0 ≤ ht (w420111 W) := w552000 _
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  have hD1 : 1 ≤ (discr F).natAbs := Int.natAbs_pos.2 (discr_ne_zero F)
  have w285351 : |(discr F : ℝ)| = (((discr F).natAbs : ℕ) : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [w285351]
  rcases lt_or_ge p 1000 with hp1 | hp1
  · exact w002515 _ _ _ _ hd hD1 hh hp.two_le hp1
  obtain ⟨L, _, _, _, _, _, ι, -, W', e, τ, w547309, w537358, -, w054579, w789555, he, hτ, -, hlift⟩ :=
    w462405 F W W σ p hΔ hΔ hp1
  obtain ⟨w487007, w721737⟩ := w789555 rfl
  subst w054579
  have hW' : ∀ i, W' i = W := by
    intro i
    fin_cases i
    exacts [w547309, w537358]
  have w221372 : ∀ i, (W' i).Δ ≠ 0 := fun i => by rw [hW' i]; exact hΔ
  obtain ⟨Λ, hΛ, w455007, -⟩ := hτ 0
  rw [w547309] at hΛ
  have w226363 : ∀ α : ℂ, (∀ ω ∈ (w177084 (τ 0)).lattice, α * ω ∈ (w177084 (τ 0)).lattice) →
      ∃ n : ℤ, α = n :=
    fun α hα => w385737 w624850 Λ hΛ (τ 0) w455007 α hα
  have hj := w525206 hT hΔ _ Λ hΛ (τ 0) w455007 w226363
  have hx : ∀ k, (![w420111 W, w420111 W - 1728, w420111 W, w420111 W - 1728] : Fin 4 → F) k ≠ 0 := by
    intro k
    fin_cases k <;> simp [hj.1, sub_ne_zero.2 hj.2]
  have hsum : ∑ k, ht ((![w420111 W, w420111 W - 1728, w420111 W, w420111 W - 1728] : Fin 4 → F) k) ≤
      4 * ht (w420111 W) + 4 * Real.log 3456 := by
    have h1 := w950350 (w420111 W)
    have h2 : 0 ≤ Real.log 3456 := Real.log_nonneg (by norm_num)
    simp only [Fin.sum_univ_four]
    simp
    linarith
  rcases w273729 w282145 _ hx (ht (w420111 W)) hh hsum p hp with
    hfin | ⟨-, l, q, hl, w356582, w159769, w894817, w491648, hq, w190203⟩
  · rwa [w285351] at hfin
  rw [w285351] at w894817
  have w226671 : w698702 q (w420111 W) = 0 := by simpa using w190203 0
  have w152984 : w698702 q (w420111 W - 1728) = 0 := by simpa using w190203 1
  have w436931 : ∀ i, (w420111 (W' i) = 0 ∧ l % 3 = 1) ∨ (w420111 (W' i) = 1728 ∧ l % 4 = 1) ∨
      (w420111 (W' i) ≠ 0 ∧ w420111 (W' i) ≠ 1728 ∧ w698702 q (w420111 (W' i)) = 0 ∧
        w698702 q (w420111 (W' i) - 1728) = 0) := fun i => by
    rw [hW' i]
    exact Or.inr (Or.inr ⟨hj.1, hj.2, w226671, w152984⟩)
  choose w528699 w691115 using fun i => w767045 (W' i) p (e i) (he i)
  obtain ⟨w₀, hw₀⟩ := w688638 (L := L) q
  obtain ⟨σ₀, w645331⟩ := w811044 q l hl hq w₀ hw₀
  have hr₀ := w718950 hT ι p hp1 (W' 0) (w221372 0) (e 0) (he 0) (τ 0) (hτ 0) l hl
    w356582 w159769 w491648 q hq (by rw [hW' 0]; exact ⟨hj.1, hj.2, w226671, w152984⟩) w₀ hw₀ σ₀ w645331 _ (w691115 0 σ₀)
  have hG := w881614 w703352 (W' 0) (w221372 0) p (by omega) (e 0) (he 0)
    (w528699 0) (w691115 0) (by rw [hW' 0]; exact w619423)
  obtain ⟨a, J, H, w632629, w988621, ha, w557112, -, w165442, hH⟩ :=
    w643436 hD (by omega) (w528699 0).range hG (w528699 0 σ₀) ⟨σ₀, rfl⟩ hr₀
  obtain ⟨N, A, r, b, β, n, m, R, hR⟩ := hL p _ hp1 w557112
  obtain ⟨ρ, w277175, hbase, hconj⟩ := hlift _ N A r b β n m R hR (a • 1 + J) rfl
  have ha0 : a ≠ 0 := by
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h
      have h2p : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
      have := Nat.le_of_dvd two_pos h2p
      omega
    rcases ha with rfl | rfl
    · exact one_ne_zero
    · exact h2
  have w401770 : ρ ≠ 0 := by
    intro h0
    apply w076961.w321672 hR (by omega) ha0 w988621 w632629 rfl w226363
    have h := w277175
    rw [← w487007, h0, map_zero] at h
    exact h.symm
  have hidx : (H.comap (w528699 0)).index ≤ 60 := by
    rw [Subgroup.index_comap]
    exact w165442
  let P : (L ≃ₐ[F] L) → Prop := fun σ' => ∃ c : ZMod p,
    ((w528699 0 σ' : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) * J =
      c • (J * ((w528699 0 σ' : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)))
  have hP : ∀ τ' ∈ H.comap (w528699 0), P (τ' * σ₀ * τ'⁻¹) := by
    intro τ' hτ'
    obtain ⟨c, hc⟩ := hH _ hτ'
    refine ⟨c, ?_⟩
    rw [map_mul, map_mul, map_inv]
    exact hc
  have w696798 := w007121 q l hl hq w₀ hw₀ σ₀ w645331 (H.comap (w528699 0)) 60 hidx P hP
  have w169087 : ∀ w ∈ {w : HeightOneSpectrum (𝓞 L) |
      w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = q.asIdeal ∧ ∃ σ', w476782 l w σ' ∧ P σ'},
      w093904 p A N ρ (algebraMap F L (w420111 W)) (algebraMap F L (w420111 W)) w
        ((⌊(p : ℝ) ^ (1 / 4 : ℝ) / (3 * l)⌋₊ / 6 : ℝ) * w.asIdeal.ramificationIdx (𝓞 F)) := by
    rintro w ⟨hw, σ', hσ', c, hc⟩
    have key := w573464 hT ι p hp1 W' w221372 e he τ hτ hR (a • 1 + J) rfl w557112 ρ w277175
      w401770 l hl w356582 w159769 w491648 q hq w436931 w hw σ' hσ'
      (fun i => ((w528699 i σ' : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)))
      (fun i v => w691115 i σ' v)
      (Or.inr ⟨w547309.trans w537358.symm, w487007, w721737, a, c, J, rfl, w988621, w632629, hc⟩)
    rw [w547309, w537358] at key
    convert key using 1
    ring
  have hsize : ∀ σ' : L →+* ℂ, log ‖σ' ρ‖ ≤ 10 ^ 30 * N * (log⁺ ‖σ' (algebraMap F L (w420111 W))‖ +
      log⁺ ‖σ' (algebraMap F L (w420111 W))‖ + log p ^ 3) := by
    intro σ'
    obtain ⟨ψ', τ₁, τ₂, hψ', hj₁, hj₂, w322423⟩ := hconj σ'
    have key := hR.size ψ' τ₁ τ₂ hψ'
    rwa [hj₁, hj₂, ← w322423] at key
  have w137697 := w908380 w887421 ρ _ _ p N A hp hR.pos.1 hR.pole w401770 hbase hsize q _
    (fun w hw => hw.1) _ (by positivity) w169087 60 w696798
  rw [w428660, hq] at w137697
  refine w840230 _ _ _ p l hd hD1 hh hp.two_le w356582 w894817 ?_
  have w643367 : 0 ≤ log (p : ℝ) ^ 3 := pow_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le)) 3
  have w954294 : 0 ≤ (finrank ℚ F : ℝ) * ht (w420111 W) := mul_nonneg (Nat.cast_nonneg _) hh
  have w718289 : 0 ≤ (finrank ℚ F : ℝ) * log (p : ℝ) ^ 3 := mul_nonneg (Nat.cast_nonneg _) w643367
  generalize (⌊(p : ℝ) ^ (1 / 4 : ℝ) / (3 * l)⌋₊ : ℝ) = X at w137697 ⊢
  push_cast at w137697
  nlinarith

end w387988
