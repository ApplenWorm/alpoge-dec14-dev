module
public import P.M31510
public import P.M26918
public import P.M44734
public import P.M23074
public import P.M96793
public import P.M33429
public import P.M94570
public import P.M65203
public import P.M34214
public import P.M51630
public import P.M78399
public import P.M68039
public import P.M11162
public import P.M00606
public import P.M61191
import P.M71365

@[expose] public section

noncomputable section
namespace w387988.w430892
open NumberField Height Module MvPolynomial w607049

private theorem w270875 {R S σ τ : Type} [CommSemiring R]
    [CommSemiring S] [Algebra R S] (u : σ → MvPowerSeries τ S) (p : MvPolynomial σ R) :
    MvPowerSeries.constantCoeff (aeval u p) =
      aeval (fun l => MvPowerSeries.constantCoeff (u l)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPowerSeries.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem w515647 {G : ℕ → ℕ} (w864562 : w439130.V.w618655.w767388 G)
    (w080602 : w439130.V.w618655.v074912.v602443 G) (w617340 : w439130.V.w618655.w811703 G (w439130.V.w618655.w300917 G))
    {g : ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {r : ℕ} {w316707 : Type} [Fintype w316707]
    {ρ : w316707 → MvPolynomial (Fin (r + 1)) k}
    (ω : w473788 ρ) (hD : w430892.w605312 g θ ρ ω)
    {F : Type} [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F) (o : Fin (r + 1))
    (w884877 : z o = 1) (ho : ω.Λ o = ∅) {ι : Type} [Fintype ι] (T : Finset ι)
    (w528699 : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : w439130.V.w618655.w991101 T w528699 x) (m : ℕ)
    (hm : ∀ i ∉ T, w439130.V.w618655.v992012 m (w528699 i)) (hcard : Fintype.card ι ≤ m) (hgm : g ≤ m)
    (w972207 : Fin (r + 1) → ι) (w178794 : ι) (hxc : ∀ l, x (w972207 l) = z l) (w272242 : x w178794 = algebraMap k F θ)
    (hcov : ∀ i, i = w178794 ∨ ∃ l, i = w972207 l)
    (w : ι → MvPowerSeries T F) (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (w738511 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (w528699 i) = 0) (w162378 : w w178794 = algebraMap F (MvPowerSeries T F) (x w178794))
    (Z : v963597 k r) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (ν : Fin Z.n ≃ T)
    (w068361 : Z.o = o) (w654995 : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (w972207 l)))
    (w070465 : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y))
    (w064593 : ∀ i, aeval Z.ξ (ρ i) = 0) (I₀ : Fin Z.n → Fin ω.g)
    (hI₀ : Z.v015178 (fun a i => Z.v489398 ω.w387973 a (Z.D i)) I₀ ≠ 0)
    (hnew : ∀ h : MvPolynomial ι ℤ, w439130.V.w618655.v992012 (w618655.w673006 m) h →
      aeval (fun i => algebraMap _ (FractionRing (MvPowerSeries T F)) (w i)) h ≠ 0 →
        aeval x h ≠ 0)
    (halg : (∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun I =>
      Z.v015178 (fun a i => Z.v489398 ω.w387973 a (Z.D i)) I /
        Z.v015178 (fun a i => Z.v489398 ω.w387973 a (Z.D i)) I₀)) (Z.ξ l)))
    (w159613 : ¬ w439130.V.w618655.w536890 (G (w618655.w294428 G m)) fun t : T => x t) :
    logHeight z ≤ w321453 G m * ω.w166049 z +
      w618655.w322070 G (w439130.V.w618655.w300917 G) m (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  have hz : ∀ i, aeval z (ρ i) = 0 := fun i => by
    have w579418 : aeval (fun l => w (w972207 l)) (ρ i) = 0 := by
      apply IsFractionRing.injective (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
      rw [← w607049.w782690.w217461 Z e (fun l => w (w972207 l)) w654995,
        w064593, map_zero, map_zero]
    have h := congrArg MvPowerSeries.constantCoeff w579418
    rw [w270875, map_zero] at h
    simpa only [hw0, hxc] using h
  have hr : r + 1 ≤ m := hD.w387973.w849612.trans hgm
  have w695476 : ω.g ≤ m := hD.w387973.w073333.trans hgm
  have hm1 : 1 ≤ m := by omega
  have hn : Z.n ≤ m := by
    have w490504 := Fintype.card_congr ν
    simp only [Fintype.card_fin, Fintype.card_coe] at w490504
    have := Finset.card_le_univ T
    omega
  obtain ⟨w407988, N, -, hN, w102636, hDN⟩ :=
    w607049.w782690.w859712 T w528699 x hx m hm hcard w w738511 hw
  obtain ⟨P, hP, hPe, hPx⟩ := w607049.w782690.w053750 ω.w387973 hD.w387973 z o T x m hcard hgm w972207 w178794
    hxc w272242 w hw0 w162378 Z e ν w068361 w654995 w070465 w407988 N hN hDN
  set Φ := w607049.w782690.w967475 ω.w387973 z o (w607049.w782690.w636030 w) w972207 ν with hΦ
  have w044355 : aeval w w407988 ≠ 0 := fun h => w102636 (by
    rw [← w607049.w782690.w248803 x w hw0, h, map_zero])
  have w106157 : algebraMap _ (FractionRing (MvPowerSeries T F)) (aeval w (P I₀)) ≠ 0 := by
    rw [← hPe I₀]
    refine mul_ne_zero ((map_ne_zero_iff e (RingHom.injective e.toRingHom)).2 hI₀)
      (pow_ne_zero _ ?_)
    exact (map_ne_zero_iff _ (IsFractionRing.injective (MvPowerSeries T F) _)).2 w044355
  have hP₀ : aeval x (P I₀) ≠ 0 :=
    hnew (P I₀) (hP I₀) (by rwa [← MvPolynomial.aeval_algebraMap_apply] at w106157)
  have w946323 : Φ I₀ ≠ 0 := fun h => hP₀ (by rw [hPx I₀, h, mul_zero])
  have hfP : logHeight (fun I => aeval x (P I)) = logHeight Φ := by
    have : (fun I => aeval x (P I)) = aeval x w407988 ^ Z.n • Φ := by
      funext I
      rw [hPx I, Pi.smul_apply, smul_eq_mul]
    rw [this, logHeight_smul_eq_logHeight _ (pow_ne_zero _ w102636)]
  have w349006 : Fintype.card (Fin Z.n → Fin ω.g) ≤ w618655.w673006 m := by
    simpa [Fintype.card_fun] using w607049.w782690.w690328 w695476 hn
  have w721131 := fun l => w607049.w782690.w354992 w864562 w080602 ω.w387973 z T w528699 x hx m hm
    hcard w972207 hxc w hw0 w738511 hw Z e w654995 I₀ w349006 w407988 w102636 P hP hPe hI₀ hP₀ halg w159613 l
  obtain ⟨μ, hμ0, w611074, w741145⟩ := hD.w387973.w426117
  have hθ : logHeight₁ (algebraMap k F θ) ≤ 2 * ((m : ℝ) + 1) * finrank ℚ F := by
    have w174614 : logHeight₁ (algebraMap k F θ) ≤ 2 * (g + 1) * finrank ℚ F := by
      refine w607049.w782690.w176798 μ hμ0 w611074 _ ?_
      have := MvPolynomial.aeval_algebraMap_apply F (fun _ : Unit => θ) μ
      simp only [Function.comp_def] at this
      rw [this, w741145, map_zero]
    have w271825 : (g : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hgm 1
    have hd : (0 : ℝ) ≤ finrank ℚ F := by positivity
    nlinarith
  have hframe := w387988.w430892.w782690.w429562 w617340 ω hD z o w884877 ho hz T w528699 x hx m hm hcard
    hgm w972207 w178794 hxc w272242 hcov (w607049.w782690.w636030 w)
    (w607049.w782690.w941371 x w w738511)
    (fun s i hi => w607049.w782690.w277530 w528699 x w hw0 hw s i hi)
    (w607049.w782690.w345726 z o w884877 x w972207 hxc w hw0 Z e w654995 w064593) ν I₀ w946323 w159613
  have hdisc : (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| := by linarith [w441119 F]
  have hsum :
      ∑ l, logHeight₁ (z l) ≤ m * (w618655.w742150 G m + 1) * (logHeight Φ + 2 * finrank ℚ F) := by
    calc ∑ l, logHeight₁ (z l)
        ≤ ∑ _l : Fin (r + 1), ((w618655.w742150 G m + 1) * (logHeight Φ + 2 * finrank ℚ F) : ℝ) :=
          Finset.sum_le_sum fun l _ => by rw [← hfP]; exact w721131 l
      _ = (r + 1) * ((w618655.w742150 G m + 1) * (logHeight Φ + 2 * finrank ℚ F)) := by simp
      _ ≤ _ := by
          rw [← mul_assoc]
          have hr' : ((r + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hr
          have : (0 : ℝ) ≤ (w618655.w742150 G m + 1) * (logHeight Φ + 2 * finrank ℚ F) := by
            positivity
          push_cast at hr'
          nlinarith
  simpa only [w618655.w322070, w321453] using w387988.w430892.w782690.w325038
    (R := w618655.w742150 G m) (C := w439130.V.w618655.w300917 G (w618655.w294428 G m) (finrank ℚ F)) (d := finrank ℚ F)
    hm1 hdisc (logHeight_nonneg _) (ω.w522358 z)
    (w439130.V.w159965.w243799 z) hsum hθ
    (by simpa only [w618655.w294428, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat,
      Nat.cast_one] using hframe)

end w387988.w430892
