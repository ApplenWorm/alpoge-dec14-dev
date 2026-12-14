module
public import P.M33885
public import P.M38986
public import P.M63911
public import P.M84338

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

variable {g M : ℕ}

private lemma w618773 {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (P : MvPolynomial (w935068 g M) L) :
    P ∈ w798904 L i τ M ↔ ∀ z, eval₂ i (fun c => w304546 M τ z c) P = 0 := by
  rw [w798904, RingHom.mem_ker, funext_iff]
  refine forall_congr' fun z => ?_
  have hc : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) = i := RingHom.ext fun _ => rfl
  have h := RingHom.congr_fun (comp_eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i)
    (fun c z => w304546 M τ z c) (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)) P
  rw [hc] at h
  have h' : (eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i)
      (fun c z => w304546 M τ z c) P) z = eval₂ i (fun c => w304546 M τ z c) P := h
  rw [Pi.zero_apply, h']

private lemma w729539 {L : Type} [Field L] (p : MvPolynomial (Fin g) L) :
    ∃ (H : MvPolynomial (Option (Fin g)) L) (D : ℕ), ∀ (K : Type) [Field K] (φ : L →+* K)
      (u : Option (Fin g) → K), u none ≠ 0 →
        eval₂ φ u H = u none ^ D * eval₂ φ (fun j => u (some j) / u none) p := by
  refine ⟨∑ m ∈ p.support, C (p.coeff m) * X none ^ (p.totalDegree - ∑ j, m j) *
      ∏ j, X (some j) ^ m j, p.totalDegree, fun K _ φ u hu => ?_⟩
  rw [eval₂_eq' φ _ p, Finset.mul_sum, eval₂_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : ∑ j, m j ≤ p.totalDegree := by
    have := le_totalDegree hm
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
  simp only [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, eval₂_prod, div_pow,
    Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  conv_rhs => rw [← Nat.sub_add_cancel hle, pow_add]
  field_simp

private lemma w618343 {n : ℕ} (T : (Fin n → ℂ) →L[ℂ] ℂ) (v : Fin n → ℂ) :
    T v = ∑ k, v k * T (Pi.single k 1) := by
  conv_lhs => rw [show v = ∑ k, v k • (Pi.single k 1 : Fin n → ℂ) by
    ext j; simp [Pi.single_apply]]
  simp [map_sum, map_smul, smul_eq_mul]

private lemma w889501 {n : ℕ} (p : MvPolynomial (Fin n) ℂ)
    (U : Set (Fin n → ℂ)) (hU : IsOpen U) (w713276 : U.Nonempty) (h : ∀ w ∈ U, eval w p = 0) :
    p = 0 := by
  obtain ⟨a, ha⟩ := w713276
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU a ha
  have hinf : ∀ j : Fin n, (Metric.ball (a j) ε).Infinite := fun j =>
    infinite_of_mem_nhds (a j) (Metric.ball_mem_nhds (a j) hε)
  refine MvPolynomial.funext_set (fun j => Metric.ball (a j) ε) hinf fun x hx => ?_
  rw [map_zero]
  exact h x (hball (by rwa [ball_pi a hε]))

private lemma w006761 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ)
    (I : Option (Fin g) → w935068 g M) : Continuous fun z => w938599 M τ z I := by
  have hA : ∀ c, AnalyticOnNhd ℂ (fun z => w304546 M τ z c) Set.univ :=
    fun c => w459582 g M τ hτ c
  unfold w938599
  refine Continuous.matrix_det ?_
  refine continuous_pi fun s => continuous_pi fun t => ?_
  cases t with
  | none => simpa using continuousOn_univ.mp (hA (I s)).continuousOn
  | some j =>
    simpa using (continuousOn_univ.mp (hA (I s)).fderiv.continuousOn).clm_apply continuous_const

private lemma w221614 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ)
    (I : Option (Fin g) → w935068 g M) (hW : ∃ z, w938599 M τ z I ≠ 0)
    (p : MvPolynomial (Fin g) ℂ)
    (hp : ∀ z, w304546 M τ z (I none) ≠ 0 →
      eval (fun j => w304546 M τ z (I (some j)) / w304546 M τ z (I none)) p = 0) :
    p = 0 := by
  classical
  have hA : ∀ c, AnalyticOnNhd ℂ (fun z => w304546 M τ z c) Set.univ :=
    fun c => w459582 g M τ hτ c
  have hcont : ∀ c, Continuous fun z => w304546 M τ z c :=
    fun c => continuousOn_univ.mp (hA c).continuousOn
  obtain ⟨z0, w333658⟩ := hW
  have hopen : IsOpen {z | w938599 M τ z I ≠ 0} :=
    isOpen_ne_fun (w006761 hτ I) continuous_const
  obtain ⟨w617143, w537358, w254759⟩ :
      ∃ w617143, w938599 M τ w617143 I ≠ 0 ∧ w304546 M τ w617143 (I none) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have w000881 : (fun z => w304546 M τ z (I none)) =ᶠ[nhds z0] fun _ => (0 : ℂ) := by
      filter_upwards [hopen.mem_nhds w333658] with z hz using hcon z hz
    apply w333658
    unfold w938599
    apply Matrix.det_eq_zero_of_row_eq_zero none
    intro t
    cases t with
    | none => simpa using w000881.eq_of_nhds
    | some k => simp [w000881.fderiv_eq]
  set w930615 : (Fin g → ℂ) → ℂ := fun z => w304546 M τ z (I none) with hθ₀
  set R : (Fin g → ℂ) → Fin g → ℂ := fun z j =>
    w304546 M τ z (I (some j)) / w304546 M τ z (I none) with hR
  have w432827 : AnalyticAt ℂ R w617143 :=
    AnalyticAt.pi fun j => ((hA _) w617143 (Set.mem_univ _)).div ((hA _) w617143 (Set.mem_univ _)) w254759
  set D := fderiv ℂ R w617143 with hD
  have w528665 : HasFDerivAt R D w617143 := w432827.differentiableAt.hasFDerivAt
  have w306275 : Function.Injective D := by
    rw [injective_iff_map_eq_zero]
    intro v w573381
    by_contra w879684
    have w908846 : ∀ j : Fin g, w930615 w617143 * fderiv ℂ (fun w => w304546 M τ w (I (some j))) w617143 v =
        w304546 M τ w617143 (I (some j)) * fderiv ℂ w930615 w617143 v := by
      intro j
      have w380164 : HasFDerivAt (fun w => R w j) ((ContinuousLinearMap.proj j).comp D) w617143 :=
        hasFDerivAt_pi'.1 w528665 j
      have h0d : HasFDerivAt w930615 (fderiv ℂ w930615 w617143) w617143 :=
        ((hA _) w617143 (Set.mem_univ _)).differentiableAt.hasFDerivAt
      have w728137 : HasFDerivAt (fun w => R w j * w930615 w)
          (R w617143 j • fderiv ℂ w930615 w617143 + w930615 w617143 • (ContinuousLinearMap.proj j).comp D) w617143 :=
        w380164.mul h0d
      have heq : (fun w => R w j * w930615 w) =ᶠ[nhds w617143]
          fun w => w304546 M τ w (I (some j)) := by
        filter_upwards [(isOpen_ne_fun (hcont (I none)) continuous_const).mem_nhds w254759]
          with w hw
        simp only [hR, hθ₀]
        exact div_mul_cancel₀ _ hw
      rw [← heq.fderiv_eq, w728137.fderiv]
      have w361038 : (D v) j = 0 := by rw [w573381]; rfl
      simp only [_root_.add_apply, _root_.smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, w361038, smul_eq_mul,
        mul_zero, add_zero]
      simp only [hR, hθ₀]
      field_simp
    apply w537358
    unfold w938599
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun t => t.elim (-(fderiv ℂ w930615 w617143 v)) fun k => w930615 w617143 * v k, ?_, ?_⟩
    · intro h0
      apply w879684
      funext k
      have := congr_fun h0 (some k)
      simpa [w254759, hθ₀] using this
    · funext s
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_option,
        Option.elim, Pi.zero_apply]
      have hsum : ∑ k : Fin g, fderiv ℂ (fun w => w304546 M τ w (I s)) w617143 (Pi.single k 1) *
          (w930615 w617143 * v k) = w930615 w617143 * fderiv ℂ (fun w => w304546 M τ w (I s)) w617143 v := by
        rw [w618343 _ v, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hsum]
      cases s with
      | none => simp only [hθ₀]; ring
      | some j => rw [w908846 j]; ring
  have w923014 : Function.Surjective D :=
    (LinearMap.injective_iff_surjective (f := (D : (Fin g → ℂ) →ₗ[ℂ] Fin g → ℂ))).mp w306275
  let E := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr w306275)
    (LinearMap.range_eq_top.mpr w923014)
  have hstrict : HasStrictFDerivAt R (E : (Fin g → ℂ) →L[ℂ] Fin g → ℂ) w617143 := by
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact w432827.hasStrictFDerivAt
  have hV : {z | w930615 z ≠ 0} ∈ nhds w617143 :=
    (isOpen_ne_fun (hcont (I none)) continuous_const).mem_nhds w254759
  have w102701 : R '' {z | w930615 z ≠ 0} ∈ nhds (R w617143) := by
    rw [← hstrict.map_nhds_eq_of_equiv]
    exact Filter.image_mem_map hV
  obtain ⟨U, w455757, hUo, w000167⟩ := mem_nhds_iff.mp w102701
  refine w889501 p U hUo ⟨_, w000167⟩ fun w hw => ?_
  obtain ⟨z, hz, rfl⟩ := w455757 hw
  exact hp z hz

private def v044204 {L σ : Type} [Field L] (φ : ℂ →+ L) (p : MvPolynomial σ ℂ) :
    MvPolynomial σ L :=
  ∑ m ∈ p.support, monomial m (φ (p.coeff m))

private lemma v007950 {L σ : Type} [Field L] (φ : ℂ →+ L) (p : MvPolynomial σ ℂ)
    (n : σ →₀ ℕ) : (v044204 φ p).coeff n = φ (p.coeff n) := by
  classical
  unfold v044204
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h, map_zero]

private lemma w885149 {L σ : Type} [Field L] (φ : ℂ →+ L) (p q : MvPolynomial σ ℂ) :
    v044204 φ (p + q) = v044204 φ p + v044204 φ q := by
  ext n
  simp [v007950]

private lemma v262068 {L σ : Type} [Field L] (φ : ℂ →+ L) (m : σ →₀ ℕ) (a : ℂ) :
    v044204 φ (monomial m a) = monomial m (φ a) := by
  classical
  ext n
  rw [v007950, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  split_ifs <;> simp

private lemma w440730 {L σ : Type} [Field L] (i : L →+* ℂ) (φ : ℂ →+ L)
    (hφ : ∀ a l, φ (a * i l) = φ a * l) (h : MvPolynomial σ ℂ) (q : MvPolynomial σ L) :
    v044204 φ (h * MvPolynomial.map i q) = v044204 φ h * q := by
  classical
  ext n
  rw [v007950, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [MvPolynomial.coeff_map, hφ, v007950]

private lemma w599644 {L σ ι : Type} [Field L] (φ : ℂ →+ L) (f : σ → ι)
    (p : MvPolynomial σ ℂ) : v044204 φ (rename f p) = rename f (v044204 φ p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial m a => rw [rename_monomial, v262068, v262068, rename_monomial]
  | add p q hp hq => rw [map_add, w885149, w885149, hp, hq, map_add]

private lemma w659624 {L : Type} [Field L] (i : L →+* ℂ) {σ ι : Type}
    (f : σ → ι) (J : Ideal (MvPolynomial ι L)) (G : MvPolynomial σ ℂ) (hG : G ≠ 0)
    (hmem : rename f G ∈ Ideal.map (MvPolynomial.map i) J) :
    ∃ G' : MvPolynomial σ L, G' ≠ 0 ∧ rename f G' ∈ J := by
  classical
  let _ : Algebra L ℂ := i.toAlgebra
  obtain ⟨m, hm⟩ := exists_coeff_ne_zero hG
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Module.Dual L ℂ, ψ (G.coeff m) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hm ((Module.forall_dual_apply_eq_zero_iff L (G.coeff m)).mp hcon)
  set φ : ℂ →+ L := ψ.toAddMonoidHom with w121837
  have hφ : ∀ a l, φ (a * i l) = φ a * l := by
    intro a l
    have w789970 : a * i l = l • a := by
      rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_comm]
    simp only [w121837, LinearMap.toAddMonoidHom_coe, w789970, map_smul, smul_eq_mul, mul_comm]
  have key : ∀ x ∈ Ideal.map (MvPolynomial.map i) J, ∀ h, v044204 φ (h * x) ∈ J := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨q, hq, rfl⟩ := hx
      intro h
      rw [w440730 i φ hφ]
      exact J.mul_mem_left _ hq
    | zero =>
      intro h
      have : v044204 φ (h * 0) = 0 := by
        ext n
        simp [v007950]
      rw [this]
      exact J.zero_mem
    | add x y _ _ hx hy =>
      intro h
      rw [mul_add, w885149]
      exact J.add_mem (hx h) (hy h)
    | smul a x _ hx =>
      intro h
      rw [smul_eq_mul, ← mul_assoc]
      exact hx (h * a)
  refine ⟨v044204 φ G, fun h0 => hψ ?_, ?_⟩
  · have := congrArg (fun p => p.coeff m) h0
    simpa [v007950, w121837] using this
  · rw [← w599644]
    simpa using key _ hmem 1

private lemma w578679 {R : Type} [CommSemiring R] {σ ι : Type} (f : σ → ι)
    (P : MvPolynomial σ R) (d : ℕ) :
    homogeneousComponent d (rename f P) = rename f (homogeneousComponent d P) :=
  (rename_homogeneousComponent d P).symm

private lemma w306198 {L K σ : Type} [Field L] [Field K] [Algebra L K]
    {H : MvPolynomial σ L} {d : ℕ} (hH : H.IsHomogeneous d) (t : K) (u : σ → K) :
    aeval (fun o => t * u o) H = t ^ d * aeval u H := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have w795580 : ∑ i ∈ m.support, m i = d := by
    have := hH (mem_support_iff.mp hm)
    rw [Finsupp.weight_apply] at this
    simpa [Finsupp.sum] using this
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, w795580]
  ring

private lemma w677080 {L K ι : Type} [Field L] [Field K] [Algebra L K]
    {H : MvPolynomial (Option ι) L} {d : ℕ} (hH : H.IsHomogeneous d) (u : Option ι → K)
    (hu : u none ≠ 0) :
    aeval (fun j => u (some j) / u none)
        (aeval (fun o : Option ι => o.elim (1 : MvPolynomial ι L) X) H) =
      (u none)⁻¹ ^ d * aeval u H := by
  have hcomp : aeval (fun j => u (some j) / u none)
      (aeval (fun o : Option ι => o.elim (1 : MvPolynomial ι L) X) H) =
      aeval (fun o => (u none)⁻¹ * u o) H := by
    change aeval _ (bind₁ _ H) = _
    rw [aeval_bind₁]
    congr 2
    funext o
    cases o <;> simp [div_eq_inv_mul, hu]
  rw [hcomp, w306198 hH]

private lemma w784563 {L : Type} [Field L] [Infinite L] {ι K : Type} [Field K]
    [Algebra L K] (H : MvPolynomial (Option ι) L) (d : ℕ) (hH : H.IsHomogeneous d)
    (w713276 : H ≠ 0) (u : Option ι → K) (hu : u none ≠ 0) (h : aeval u H = 0) :
    ∃ p : MvPolynomial ι L, p ≠ 0 ∧ aeval (fun j => u (some j) / u none) p = 0 := by
  refine ⟨aeval (fun o : Option ι => o.elim (1 : MvPolynomial ι L) X) H, fun hp => w713276 ?_,
    by rw [w677080 hH u hu, h, mul_zero]⟩
  have hX : (X none : MvPolynomial (Option ι) L) * H = 0 := by
    refine MvPolynomial.funext fun v => ?_
    rw [map_zero, map_mul, eval_X]
    by_cases w573381 : v none = 0
    · rw [w573381, zero_mul]
    · have h1 := w677080 (K := L) hH v w573381
      rw [hp, map_zero] at h1
      have h2 : aeval v H = 0 := by
        have := h1.symm
        rwa [mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero w573381))] at this
      have h3 : eval v H = 0 := h2
      rw [h3, mul_zero]
  exact (mul_eq_zero.mp hX).resolve_left (X_ne_zero _)

private def w577110 (c : w935068 g M) : w935068 g (2 * M) :=
  (fun j => ⟨2 * (c.1 j : ℕ), by have := (c.1 j).2; omega⟩,
    fun j => ⟨2 * (c.2 j : ℕ), by have := (c.2 j).2; omega⟩)

private lemma w767215 (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) (c : w935068 g M) :
    w304546 (2 * M) τ z (w577110 c) = w304546 M τ z c := by
  unfold w304546 w577110
  refine tsum_congr fun n => ?_
  simp only [Nat.cast_mul, Nat.cast_ofNat,
    mul_div_mul_left _ _ (two_ne_zero : (2 : ℂ) ≠ 0)]

private lemma w036632 {L : Type} [Field L] {i : L →+* ℂ}
    {τ : Matrix (Fin g) (Fin g) ℂ} {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (w935068 g M) L →ₐ[L] F} (hcone : w099430 L i τ M F ρ)
    (I : Option (Fin g) → w935068 g M) (hW : ∃ z, w938599 M τ z I ≠ 0) :
    ρ (X (I none)) ≠ 0 := by
  obtain ⟨z, hz⟩ := hW
  intro h0
  have hrel : X (I none) ∈ w798904 L i τ M := by
    rw [← hcone]; exact RingHom.mem_ker.mpr h0
  rw [w618773] at hrel
  have hθ : (fun w => w304546 M τ w (I none)) = fun _ => 0 :=
    funext fun w => by simpa using hrel w
  apply hz
  apply Matrix.det_eq_zero_of_row_eq_zero none
  intro t
  cases t with
  | none => simpa using hrel z
  | some k => simp [hθ]

theorem w156607 (h : w821816) : w238015 := by
  intro g M hM τ hτ L _ _ i F _ _ ρ hcone w966046 hgen I hW
  have : Infinite L := Infinite.of_injective (Nat.cast : ℕ → L) Nat.cast_injective
  have hc0 : ρ (X (I none)) ≠ 0 := w036632 hcone I hW
  have hρ : ∀ P, ρ P = aeval (fun c => ρ (X c)) P := fun P => by
    conv_lhs => rw [MvPolynomial.aeval_unique ρ]
    rfl
  have hmem : ∀ c, ρ (X c) / ρ (X (I none)) ∈ w508860 hM ρ := by
    intro c
    have e : ρ (X c) / ρ (X (I none)) = (ρ (X c) / ρ (X (w450659 hM))) /
        (ρ (X (I none)) / ρ (X (w450659 hM))) := by
      field_simp
    rw [e]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩)
      (IntermediateField.subset_adjoin _ _ ⟨I none, rfl⟩)
  let s : w935068 g M → w508860 hM ρ := fun c => ⟨_, hmem c⟩
  let x : Fin g → w508860 hM ρ := fun j => s (I (some j))
  refine ⟨x, fun j => rfl, ?_⟩
  have w603313 : AlgebraicIndependent L
      (fun j : Fin g => ρ (X (I (some j))) / ρ (X (I none))) := by
    rw [algebraicIndependent_iff]
    intro p hp
    obtain ⟨H, D, hH⟩ := w729539 p
    have hrel : rename I H ∈ w798904 L i τ M := by
      rw [← hcone, RingHom.mem_ker, hρ, aeval_rename, aeval_def]
      rw [hH F (algebraMap L F) ((fun c => ρ (X c)) ∘ I) hc0]
      rw [aeval_def] at hp
      simp only [Function.comp_apply]
      rw [hp, mul_zero]
    rw [w618773] at hrel
    have hpi : p.map i = 0 := by
      refine w221614 hτ I hW _ fun z hz => ?_
      have h1 := hrel z
      rw [eval₂_rename, hH ℂ i _ hz] at h1
      rw [eval_map]
      exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hz)
    exact (MvPolynomial.map_injective i i.injective) (by rw [hpi, map_zero])
  have hind : AlgebraicIndependent L x :=
    AlgebraicIndependent.of_comp (w508860 hM ρ).val w603313
  have halg : ∀ c, IsAlgebraic (IntermediateField.adjoin L (Set.range x)) (s c) := by
    intro c
    rw [IntermediateField.isAlgebraic_adjoin_iff]
    by_cases hcc : c = I none
    · subst hcc
      have : s (I none) = 1 := Subtype.ext (div_self hc0)
      rw [this]; exact isAlgebraic_one
    by_contra hc
    have w808703 : AlgebraicIndependent L (fun o : Option (Fin g) => o.elim (s c) x) :=
      AlgebraicIndependent.option_iff.mpr ⟨hind, hc⟩
    have hF := w808703.map' (f := (w508860 hM ρ).val) Subtype.val_injective
    let cs : Option (Option (Fin g)) → w935068 g M :=
      fun o => o.elim (I none) fun o' => o'.elim c fun j => I (some j)
    have hg : 1 ≤ g := by
      rcases Nat.eq_zero_or_pos g with rfl | hg
      · exact absurd (Subsingleton.elim _ _) hcc
      · exact hg
    set J := w669031 ℂ (RingHom.id ℂ) τ (2 * M) (Equiv.refl _) (fun _ => 1)
      with w094489
    have w513829 : J = w798904 ℂ (RingHom.id ℂ) τ (2 * M) := by
      simp only [w094489, w669031, w798904, Equiv.refl_apply, one_mul]
    let e : Fin (g + 2) ≃ Option (Option (Fin g)) :=
      (_root_.finSuccEquiv (g + 1)).trans (Equiv.optionCongr (_root_.finSuccEquiv g))
    let f2 : Option (Option (Fin g)) → w935068 g (2 * M) :=
      fun o => w577110 (cs o)
    let v : Option (Option (Fin g)) → MvPolynomial (w935068 g (2 * M)) ℂ ⧸ J :=
      fun o => Ideal.Quotient.mk J (X (f2 o))
    have w578199 := (h g (2 * M) τ (Equiv.refl _) (fun _ => 1) hg (by omega) (dvd_mul_right 2 M)
      hτ fun _ => one_ne_zero).2 (v ∘ e)
    rw [algebraicIndependent_equiv, algebraicIndependent_iff] at w578199
    push Not at w578199
    obtain ⟨G, w405861, hG⟩ := w578199
    have w573381 : aeval v G = Ideal.Quotient.mkₐ ℂ J (rename f2 G) := by
      rw [MvPolynomial.aeval_unique (Ideal.Quotient.mkₐ ℂ J), aeval_rename]
      rfl
    have w690840 : rename f2 G ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk ℂ, ← w573381, w405861]
    rw [w513829, w618773] at w690840
    have w852667 : rename cs G ∈ w798904 ℂ (RingHom.id ℂ) τ M := by
      rw [w618773]
      intro z
      have := w690840 z
      rw [eval₂_rename] at this ⊢
      simpa only [f2, Function.comp_def, w767215] using this
    obtain ⟨G', hG', w511468⟩ := w659624 i cs _ G hG (hgen w852667)
    obtain ⟨d, hd⟩ : ∃ d, homogeneousComponent d G' ≠ 0 := by
      by_contra w264725
      push Not at w264725
      apply hG'
      rw [← sum_homogeneousComponent G']
      exact Finset.sum_eq_zero fun d _ => w264725 d
    have w022106 := w081959 g M hg L i τ hτ _ w511468 d
    rw [w578679, ← hcone, RingHom.mem_ker, hρ, aeval_rename] at w022106
    obtain ⟨p, hp, hp0⟩ := w784563 _ d (homogeneousComponent_isHomogeneous d G')
      hd ((fun c => ρ (X c)) ∘ cs) hc0 w022106
    rw [algebraicIndependent_iff] at hF
    apply hp
    apply hF
    have w990265 : (⇑(w508860 hM ρ).val ∘ fun o : Option (Fin g) => o.elim (s c) x) =
        fun j => ((fun c => ρ (X c)) ∘ cs) (some j) / ((fun c => ρ (X c)) ∘ cs) none := by
      funext o
      cases o <;> rfl
    rw [w990265]
    exact hp0
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
  refine ⟨hind, ?_⟩
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  set E := IntermediateField.adjoin L (Set.range x)
  have w264725 : ∀ k : w508860 hM ρ, k ∈ algebraicClosure E (w508860 hM ρ) := by
    intro k
    have w728969 : ∀ c, (⟨ρ (X c) / ρ (X (w450659 hM)),
        IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩⟩ : w508860 hM ρ) ∈
          algebraicClosure E (w508860 hM ρ) := by
      intro c
      have e : (⟨ρ (X c) / ρ (X (w450659 hM)),
          IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩⟩ : w508860 hM ρ) =
            s c / s (w450659 hM) := by
        apply Subtype.ext
        simp only [s, IntermediateField.coe_div]
        field_simp
      rw [e]
      exact div_mem (mem_algebraicClosure_iff.mpr (halg c))
        (mem_algebraicClosure_iff.mpr (halg _))
    let T := ((algebraicClosure E (w508860 hM ρ)).restrictScalars L).map
      (w508860 hM ρ).val
    have hle : w508860 hM ρ ≤ T := by
      refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro _ ⟨c, rfl⟩
      exact ⟨_, w728969 c, rfl⟩
    obtain ⟨y, hy, hyk⟩ := hle k.2
    have : y = k := Subtype.ext hyk
    exact this ▸ hy
  exact ⟨fun k => mem_algebraicClosure_iff.mp (w264725 k)⟩

end w439130.w611278
