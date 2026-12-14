import P.M25476

noncomputable section

namespace w439130.w691679

open w439130.w633140

namespace w780329

open MvPolynomial w439130.V.w052580

theorem w334733 (w776725 : w189488) {L K : Type} [Field L] [Field K] [Algebra L K]
    {X : v827334 L K} {y : Fin (X.M + 1) → L} {b : Fin (X.M + 1)} (hy : w405265 X y) (hb : y b ≠ 0)
    {r : K} {v v' : L} (h : w271602 X r y v) (h' : w271602 X r y v') : v = v' := by
  obtain ⟨q, ev, -, hiff⟩ := w776725 L K X y b hy hb
  obtain ⟨h1, rfl⟩ := (hiff r v).1 h
  obtain ⟨h2, rfl⟩ := (hiff r v').1 h'
  rfl

theorem w290024 {R S : Type} [CommSemiring R] [CommSemiring S] [Algebra R S] {m : ℕ}
    {φ : MvPolynomial (Fin m) R} {e : ℕ} (hφ : φ.IsHomogeneous e) (c : S) (v : Fin m → S) :
    aeval (fun l => c * v l) φ = c ^ e * aeval v φ := by
  simp only [aeval_def, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have w795580 : ∑ i, d i = e := by
    rw [hφ.degree_eq_sum_deg_support hd]
    exact (Finset.sum_subset (Finset.subset_univ _) (by intro i _ hi; simpa using hi)).symm
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, w795580]
  ring

theorem w936188 {K : Type} [Field K] [Algebra ℂ K] {m : ℕ} (D : Derivation ℂ K K)
    (u : Fin m → K) (P : MvPolynomial (Fin m) ℂ) :
    D (aeval u P) = ∑ l, aeval u (pderiv l P) * D (u l) := by
  induction P using MvPolynomial.induction_on
  next a => simp
  next p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  next p n hp =>
    have w919490 : ∀ x, aeval u (if n = x then p else 0) = if n = x then aeval u p else 0 :=
      fun x => by split_ifs <;> simp
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, pderiv_X,
      Pi.single_apply]
    simp [w919490, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    ring_nf

theorem w658788 {m : ℕ} (P : MvPolynomial (Fin m) ℂ) (y : Fin m → ℂ) :
    ∃ P' : (Fin m → ℂ) →L[ℂ] ℂ, HasFDerivAt (fun y => aeval y P) P' y ∧
      ∀ v, P' v = ∑ l, aeval y (pderiv l P) * v l := by
  induction P using MvPolynomial.induction_on
  next a => exact ⟨0, (hasFDerivAt_const a y).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w => by simp), by simp⟩
  next p q hp hq =>
    obtain ⟨p', h1, h2⟩ := hp
    obtain ⟨q', h3, h4⟩ := hq
    exact ⟨p' + q', (h1.add h3).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w => by simp),
      fun v => by simp [h2, h4, add_mul, Finset.sum_add_distrib]⟩
  next p n hp =>
    obtain ⟨p', h1, h2⟩ := hp
    refine ⟨aeval y p • ContinuousLinearMap.proj n + y n • p', ?_, fun v => ?_⟩
    · exact (h1.fun_mul (hasFDerivAt_apply n y)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w => by simp)
    · have w919490 : ∀ x, eval y (if n = x then p else 0) = if n = x then eval y p else 0 :=
        fun x => by split_ifs <;> simp
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, h2, pderiv_mul, pderiv_X, Pi.single_apply]
      simp [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      simp [w919490, ite_mul]
      ring_nf

theorem v132579 {m : ℕ} (P : MvPolynomial (Fin m) ℂ) {k : WithTop ℕ∞} :
    ContDiff ℂ k (fun y : Fin m → ℂ => aeval y P) := by
  induction P using MvPolynomial.induction_on
  next a => simpa using contDiff_const (c := a)
  next p q hp hq => simpa using hp.add hq
  next p n hp => simpa using hp.mul (contDiff_apply ℂ ℂ n)


theorem w679923 (w776725 : w189488) {K : Type} [Field K] [Algebra ℂ K] {X : v827334 ℂ K} {n : ℕ}
    {b : Fin (X.M + 1)} {D : Fin n → Derivation ℂ K K} {z : Fin n → K} {U : Set (Fin n → ℂ)}
    {W : Set (Fin (X.M + 1) → ℂ)} {ψ : (Fin n → ℂ) → Fin (X.M + 1) → ℂ} {S : Set (Fin n → ℂ)}
    {r : K} {g : (Fin n → ℂ) → ℂ} (hc : w449565 X b D z U W ψ) (hS : IsOpen S) (hSU : S ⊆ U)
    (w573381 : ∀ w ∈ S, w271602 X r (ψ w) (g w)) {w579066 : Fin n → ℂ} (hw0 : w579066 ∈ S) :
    ContDiffAt ℂ 1 g w579066 ∧ ∀ i, w271602 X (D i r) (ψ w579066) (fderiv ℂ g w579066 (Pi.single i 1)) := by
  obtain ⟨w660000, w055743, -⟩ := hc.point w579066 (hSU hw0)
  obtain ⟨G, H, e, hG, hH, w152520, hr, -⟩ := w573381 w579066 hw0
  obtain ⟨F, hF⟩ : ∃ F : (Fin n → ℂ) → ℂ, F = fun w => aeval (ψ w) G * (aeval (ψ w) H)⁻¹ :=
    ⟨_, rfl⟩
  have w194282 : IsOpen (S ∩ ψ ⁻¹' {y | aeval y H ≠ 0}) :=
    (hc.smooth.continuousOn.mono hSU).isOpen_inter_preimage hS
      (isOpen_ne_fun (v132579 H (k := 0)).continuous continuous_const)
  have hloc : g =ᶠ[nhds w579066] F := by
    filter_upwards [w194282.mem_nhds ⟨hw0, w152520⟩] with w hw
    obtain ⟨w167635, hb, -⟩ := hc.point w (hSU hw.1)
    rw [hF]
    exact w334733 w776725 w167635 (by rw [hb]; exact one_ne_zero) (w573381 w hw.1)
      ⟨G, H, e, hG, hH, hw.2, hr, div_eq_mul_inv _ _⟩
  have w572745 : ContDiffAt ℂ 1 ψ w579066 := hc.smooth.contDiffAt (hc.isOpen.1.mem_nhds (hSU hw0))
  have w831456 : HasFDerivAt ψ (fderiv ℂ ψ w579066) w579066 := (w572745.differentiableAt one_ne_zero).hasFDerivAt
  have hFc : ContDiffAt ℂ 1 F w579066 := by
    rw [hF]
    exact ((v132579 G).comp_contDiffAt w579066 w572745).mul
      (((v132579 H).comp_contDiffAt w579066 w572745).inv w152520)
  refine ⟨hFc.congr_of_eventuallyEq hloc, fun i => ?_⟩
  obtain ⟨G', w624900, w533777⟩ := w658788 G (ψ w579066)
  obtain ⟨H', w910710, w910344⟩ := w658788 H (ψ w579066)
  have w953530 := w624900.comp w579066 w831456
  have w617509 := w910710.comp w579066 w831456
  have hinv := (hasFDerivAt_inv w152520).comp w579066 w617509
  have w995398 := w953530.fun_mul hinv
  set w655906 : Fin (X.M + 1) → ℂ := fderiv ℂ ψ w579066 (Pi.single i 1) with hdψ
  have w107972 : fderiv ℂ g w579066 (Pi.single i 1) =
      (∑ l, aeval (ψ w579066) (pderiv l G) * w655906 l) * (aeval (ψ w579066) H)⁻¹ + aeval (ψ w579066) G *
        (-((aeval (ψ w579066) H)⁻¹ ^ 2) * ∑ l, aeval (ψ w579066) (pderiv l H) * w655906 l) := by
    have w646709 := w995398.congr_of_eventuallyEq (f₁ := F) (Filter.Eventually.of_forall fun w => by
      rw [hF]; rfl)
    rw [hloc.fderiv_eq, w646709.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      Function.comp_apply, w533777, w910344, hdψ]
    ring
  obtain ⟨q, ev, -, hiff⟩ := w776725 ℂ K X (ψ w579066) b w660000 (by rw [w055743]; exact one_ne_zero)
  have hxb := X.x_ne b
  obtain ⟨u, hu⟩ : ∃ u : Fin (X.M + 1) → K, u = fun l => X.x l / X.x b := ⟨_, rfl⟩
  have hxu : (fun l => X.x b * u l) = X.x := by
    funext l; rw [hu]; field_simp
  have hA : aeval X.x G = X.x b ^ e * aeval u G := by
    rw [← w290024 hG, hxu]
  have hB : aeval X.x H = X.x b ^ e * aeval u H := by
    rw [← w290024 hH, hxu]
  have hr' : r = aeval u G * (aeval u H)⁻¹ := by
    rw [hr, hA, hB, mul_div_mul_left _ _ (pow_ne_zero _ hxb), div_eq_mul_inv]
  have hvu : ∀ l, w271602 X (u l) (ψ w579066) (ψ w579066 l) := fun l =>
    ⟨MvPolynomial.X l, MvPolynomial.X b, 1, isHomogeneous_X _ _, isHomogeneous_X _ _, by simp [w055743],
      by simp [hu], by simp [w055743]⟩
  have w624778 : ∀ l, w271602 X (D i (u l)) (ψ w579066) (w655906 l) := fun l => by
    rw [hu]; exact hc.deriv w579066 (hSU hw0) i l
  have hvb : w271602 X (aeval u H)⁻¹ (ψ w579066) (aeval (ψ w579066) H)⁻¹ := by
    refine ⟨MvPolynomial.X b ^ e, H, e, by simpa using (isHomogeneous_X ℂ b).pow e, hH, w152520, ?_, ?_⟩
    · rw [map_pow, aeval_X, hB, div_mul_cancel_left₀ (pow_ne_zero _ hxb)]
    · simp [w055743]
  choose w952903 w406870 using fun l => (hiff _ _).1 (hvu l)
  choose w424745 w267732 using fun l => (hiff _ _).1 (w624778 l)
  obtain ⟨hmb, w353579⟩ := (hiff _ _).1 hvb
  let w145165 : Fin (X.M + 1) → v807956 q := fun l => ⟨u l, w952903 l⟩
  let dq : Fin (X.M + 1) → v807956 q := fun l => ⟨D i (u l), w424745 l⟩
  let w810407 : v807956 q := ⟨_, hmb⟩
  let E : v807956 q := (∑ l, aeval w145165 (pderiv l G) * dq l) * w810407 +
    aeval w145165 G * (-(w810407 ^ 2) * ∑ l, aeval w145165 (pderiv l H) * dq l)
  have hcoe : ∀ P : MvPolynomial (Fin (X.M + 1)) ℂ, ((aeval w145165 P : v807956 q) : K) = aeval u P :=
    fun P => comp_aeval_apply w145165 (v807956 q).val P
  have w000881 : ∀ P : MvPolynomial (Fin (X.M + 1)) ℂ, ev (aeval w145165 P) = aeval (ψ w579066) P := by
    intro P; rw [comp_aeval_apply, show (fun l => ev (w145165 l)) = ψ w579066 from funext w406870]
  have hE : D i r = (E : K) := by
    rw [hr', Derivation.leibniz, Derivation.leibniz_inv, w936188, w936188]
    simp only [E, smul_eq_mul]
    push_cast [hcoe]
    ring
  refine (hiff _ _).2 ⟨hE ▸ E.2, ?_⟩
  have hsub : (⟨D i r, hE ▸ E.2⟩ : v807956 q) = E := Subtype.ext hE
  rw [hsub, w107972]
  simp only [E, map_add, map_mul, map_neg, map_pow, map_sum, w000881]
  rw [w353579]
  simp only [dq, w267732]

end w780329

theorem w780329 : w109180 := by
  intro w776725 K _ _ X n b D z U W ψ S r g hc hS hSU w573381
  exact ⟨fun w hw => (w780329.w679923 w776725 hc hS hSU w573381 hw).1.contDiffWithinAt,
    fun w hw i => (w780329.w679923 w776725 hc hS hSU w573381 hw).2 i⟩

end w439130.w691679
