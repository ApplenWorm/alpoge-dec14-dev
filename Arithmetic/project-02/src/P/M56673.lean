import P.M25476

noncomputable section

namespace w439130.w691679

open w439130.w633140

namespace w168260

open MvPolynomial w439130.V.w052580

section Analysis

variable {N : ℕ}

def v592540 (P : MvPolynomial (Fin N) ℂ) (y : Fin N → ℂ) : (Fin N → ℂ) →L[ℂ] ℂ :=
  ∑ l, eval y (pderiv l P) • ContinuousLinearMap.proj l

theorem w278055 (P : MvPolynomial (Fin N) ℂ) (y v : Fin N → ℂ) :
    v592540 P y v = ∑ l, eval y (pderiv l P) * v l := by
  simp [v592540]

theorem w538091 (P : MvPolynomial (Fin N) ℂ) (y : Fin N → ℂ) :
    HasFDerivAt (fun y => eval y P) (v592540 P y) y := by
  induction P using MvPolynomial.induction_on
  next a =>
    have : v592540 (C a) y = 0 := ContinuousLinearMap.ext fun v => by simp [w278055]
    simpa [this] using hasFDerivAt_const a y
  next p q hp hq =>
    have : v592540 (p + q) y = v592540 p y + v592540 q y := ContinuousLinearMap.ext fun v => by
      simp [w278055, Finset.sum_add_distrib, add_mul]
    rw [this]
    exact (hp.add hq).congr_of_eventuallyEq (.of_forall fun x => by simp)
  next p k hp =>
    have : v592540 (p * X k) y = eval y p • ContinuousLinearMap.proj k + y k • v592540 p y :=
      ContinuousLinearMap.ext fun v => by
        have e : ∀ l, eval y (pderiv l (p * X k)) =
            (if k = l then eval y p else 0) + y k * eval y (pderiv l p) := by
          intro l
          rw [Derivation.leibniz, pderiv_X, Pi.single_apply]
          split_ifs <;> simp
        simp only [w278055, e, add_apply, smul_apply,
          ContinuousLinearMap.proj_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, ite_mul,
          zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum, mul_assoc]
    rw [this]
    exact (hp.mul (hasFDerivAt_apply k y)).congr_of_eventuallyEq (.of_forall fun x => by simp)

theorem w612280 (P : MvPolynomial (Fin N) ℂ) :
    ContDiff ℂ 1 fun y : Fin N → ℂ => eval y P := by
  induction P using MvPolynomial.induction_on
  next a => simpa using contDiff_const
  next p q hp hq => simpa using hp.add hq
  next p k hp => simpa using hp.mul (contDiff_apply ℂ ℂ k)

theorem v827298 {m : ℕ} {Φ : (Fin N → ℂ) → Fin m → ℂ} {x : Fin N → ℂ}
    (h : DifferentiableAt ℂ Φ x) (v : Fin N → ℂ) (k : Fin m) :
    fderiv ℂ Φ x v k = fderiv ℂ (fun x => Φ x k) x v := by
  have := ((hasFDerivAt_apply k (Φ x)).comp x h.hasFDerivAt).fderiv
  change _ = fderiv ℂ ((fun f : Fin m → ℂ => f k) ∘ Φ) x v
  rw [this]
  rfl

theorem w774402 {m : ℕ} (f : (Fin N → ℂ) →L[ℂ] (Fin m → ℂ))
    (h : LinearIndependent ℂ fun k l => f (Pi.single l 1) k) : Function.Surjective f := by
  let A := LinearMap.toMatrix' (f : (Fin N → ℂ) →ₗ[ℂ] (Fin m → ℂ))
  have hA : A.rank = m := by
    rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card, Fintype.card_fin]
    convert h using 1
    ext k l
    simp [A, LinearMap.toMatrix'_apply]
  have : LinearMap.range (f : (Fin N → ℂ) →ₗ[ℂ] (Fin m → ℂ)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have e : (LinearMap.toMatrix' (f : (Fin N → ℂ) →ₗ[ℂ] (Fin m → ℂ))).mulVecLin =
        (f : (Fin N → ℂ) →ₗ[ℂ] (Fin m → ℂ)) := by
      rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
    have hA' := hA
    simp only [A, Matrix.rank] at hA'
    rw [e] at hA'
    rw [Module.finrank_fin_fun]
    exact hA'
  exact LinearMap.range_eq_top.1 this

end Analysis

section Values

variable {L K : Type} [Field L] [Field K] [Algebra L K]

def v455516 (X : v827334 L K) (b : Fin (X.M + 1)) (l : Fin (X.M + 1)) : K := X.x l / X.x b

theorem w306198 {m e : ℕ} {P : MvPolynomial (Fin m) L} (hP : P.IsHomogeneous e)
    (c : K) (f : Fin m → K) : aeval (fun l => c * f l) P = c ^ e * aeval f P := by
  rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have he := hP.degree_eq_sum_deg_support hd
  simp only [aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← he]
  ring

theorem v201910 {m : ℕ} (D : Derivation L K K) (f : Fin m → K) (P : MvPolynomial (Fin m) L) :
    D (aeval f P) = ∑ l, aeval f (pderiv l P) * D (f l) := by
  induction P using MvPolynomial.induction_on
  next a => simp [Derivation.map_algebraMap]
  next p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  next p k hp =>
    have e : ∀ l, aeval f (pderiv l (p * X k)) =
        (if k = l then aeval f p else 0) + f k * aeval f (pderiv l p) := by
      intro l
      rw [Derivation.leibniz, pderiv_X, Pi.single_apply]
      split_ifs <;> simp
    rw [map_mul, aeval_X, Derivation.leibniz, hp]
    simp only [e, smul_eq_mul, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum, mul_assoc]

variable {X : v827334 L K} {b : Fin (X.M + 1)} {y : Fin (X.M + 1) → L} {q : PrimeSpectrum (X.w667821 b)}
  {ev : v807956 q →ₐ[L] L}

theorem w195598 (c : L) : w271602 X (algebraMap L K c) y c :=
  ⟨C c, 1, 0, isHomogeneous_C _ _, isHomogeneous_one _ _, by simp, by simp, by simp⟩

theorem w218703 (hb : y b = 1) (l : Fin (X.M + 1)) : w271602 X (v455516 X b l) y (y l) :=
  ⟨MvPolynomial.X l, MvPolynomial.X b, 1, isHomogeneous_X _ _, isHomogeneous_X _ _, by simp [hb],
    by simp [v455516], by simp [hb]⟩

section w820043

variable (w000881 : ∀ r v, w271602 X r y v ↔ ∃ h : r ∈ v807956 q, ev ⟨r, h⟩ = v)
include w000881

theorem w532635 {r : K} {v v' : L} (h1 : w271602 X r y v) (h2 : w271602 X r y v') : v = v' := by
  obtain ⟨_, e1⟩ := (w000881 r v).1 h1
  obtain ⟨_, e2⟩ := (w000881 r v').1 h2
  exact e1.symm.trans e2

theorem w211902 {r s : K} {a c : L} (h1 : w271602 X r y a) (h2 : w271602 X s y c) :
    w271602 X (r + s) y (a + c) := by
  obtain ⟨m1, e1⟩ := (w000881 r a).1 h1
  obtain ⟨w066881, e2⟩ := (w000881 s c).1 h2
  exact (w000881 _ _).2 ⟨add_mem m1 w066881, by rw [← e1, ← e2, ← map_add]; rfl⟩

theorem w349372 {r s : K} {a c : L} (h1 : w271602 X r y a) (h2 : w271602 X s y c) :
    w271602 X (r * s) y (a * c) := by
  obtain ⟨m1, e1⟩ := (w000881 r a).1 h1
  obtain ⟨w066881, e2⟩ := (w000881 s c).1 h2
  exact (w000881 _ _).2 ⟨mul_mem m1 w066881, by rw [← e1, ← e2, ← map_mul]; rfl⟩

theorem w304694 {ι : Type} (s : Finset ι) (f : ι → K) (g : ι → L)
    (h : ∀ i ∈ s, w271602 X (f i) y (g i)) : w271602 X (∑ i ∈ s, f i) y (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w195598 (X := X) (y := y) (0 : L)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact w211902 w000881 (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

theorem w923787 (hb : y b = 1) (P : MvPolynomial (Fin (X.M + 1)) L) :
    w271602 X (aeval (v455516 X b) P) y (eval y P) := by
  induction P using MvPolynomial.induction_on
  next a => simpa using w195598 (X := X) (y := y) a
  next p q hp hq => simpa using w211902 w000881 hp hq
  next p k hp => simpa using w349372 w000881 hp (w218703 hb k)

end w820043

end Values

end w168260

theorem w168260 : w916577 := by
  intro equations implicit w225687 w437219 K _ _ X n b y D z T w592256 w065407 hy hyb w637352 hz w252782 hT
  obtain ⟨s, r, G, hdim, hhom, w557215, hloc⟩ := equations K X n w592256 w065407
  obtain ⟨μ, hind, h, hh, w477261⟩ := hloc y hy
  simp only [w271602] at hz w252782 hT
  choose w569478 w985113 w134706 w337609 w137131 w387121 w443031 hzeq w483633 using hz
  choose w653931 w697402 HD w121947 w378007 w375064 w067447 w404953 w889214 using w252782
  choose w525842 GT w527224 eT w232560 hHT w854178 w971312 w674706 using hT
  let w492572 : Set (Fin (X.M + 1) → ℂ) := {y' | MvPolynomial.eval y' h ≠ 0 ∧
    (∀ i, MvPolynomial.eval y' (w134706 i) ≠ 0) ∧ (∀ i l, MvPolynomial.eval y' (HD i l) ≠ 0) ∧
    ∀ t : T, MvPolynomial.eval y' (w527224 t.1 t.2) ≠ 0}
  have w547309 : IsOpen w492572 := by
    have c := fun P : MvPolynomial (Fin (X.M + 1)) ℂ => MvPolynomial.continuous_eval P
    simp only [w492572, Set.ofPred_and, Set.ofPred_forall]
    exact (isOpen_ne_fun (c h) continuous_const).inter
      ((isOpen_iInter_of_finite fun i => isOpen_ne_fun (c _) continuous_const).inter
      ((isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun l =>
        isOpen_ne_fun (c _) continuous_const).inter
      (isOpen_iInter_of_finite fun t => isOpen_ne_fun (c _) continuous_const)))
  have w499603 : y ∈ w492572 := ⟨hh, w443031, w067447, fun t => w854178 t.1 t.2⟩
  let Φ : Fin (r + 1) → (Fin (X.M + 1) → ℂ) → ℂ :=
    Fin.cons (fun y' => y' b - 1) fun a y' => MvPolynomial.eval y' (G (μ a))
  let F : (Fin (X.M + 1) → ℂ) → Fin (r + 1) → ℂ := fun y' k => Φ k y'
  let ζ : (Fin (X.M + 1) → ℂ) → Fin n → ℂ :=
    fun y' j => MvPolynomial.eval y' (w985113 j) / MvPolynomial.eval y' (w134706 j)
  have hΦ : ∀ k y', HasFDerivAt (Φ k) ((Fin.cons (ContinuousLinearMap.proj b)
      (fun a => w168260.v592540 (G (μ a)) y') :
        Fin (r + 1) → ((Fin (X.M + 1) → ℂ) →L[ℂ] ℂ)) k) y' := by
    intro k y'
    refine Fin.cases ?_ (fun a => ?_) k
    · simpa [Φ] using (hasFDerivAt_apply b y').sub_const 1
    · simpa [Φ] using w168260.w538091 (G (μ a)) y'
  have w849022 : ContDiff ℂ 1 F := by
    refine contDiff_pi.2 fun k => ?_
    refine Fin.cases ?_ (fun a => ?_) k
    · simpa [F, Φ] using (contDiff_apply ℂ ℂ b).sub contDiff_const
    · simpa [F, Φ] using w168260.w612280 (G (μ a))
  have w047451 : ContDiffOn ℂ 1 ζ w492572 := contDiffOn_pi.2 fun j =>
    (w168260.w612280 (w985113 j)).contDiffOn.div
      (w168260.w612280 (w134706 j)).contDiffOn fun y' hy' => hy'.2.1 j
  have hF0 : ∀ y', F y' = 0 ↔ y' b = 1 ∧ ∀ a, MvPolynomial.eval y' (G (μ a)) = 0 := by
    intro y'
    simp [F, Φ, funext_iff, Fin.forall_fin_succ, sub_eq_zero]
  have w167635 : ∀ y' ∈ w492572, F y' = 0 → w405265 X y' := by
    intro y' hy' hF
    obtain ⟨hb', hG⟩ := (hF0 y').1 hF
    refine (w557215 y').2 ⟨fun h0 => by simp [h0] at hb', fun j => ?_⟩
    have hle : Ideal.span (Set.range fun a => G (μ a)) ≤ RingHom.ker (MvPolynomial.eval y') :=
      Ideal.span_le.2 (by rintro _ ⟨a, rfl⟩; exact hG a)
    have := (RingHom.mem_ker).1 (hle (w477261 j))
    rw [MvPolynomial.eval_mul] at this
    exact (mul_eq_zero.1 this).resolve_left hy'.1
  have key : ∀ y' ∈ w492572, w405265 X y' → y' b = 1 → ∀ i, ∃ v : Fin (X.M + 1) → ℂ,
      fderiv ℂ F y' v = 0 ∧ fderiv ℂ ζ y' v = Pi.single i 1 ∧
        ∀ l, w271602 X (D i (X.x l / X.x b)) y' (v l) := by
    intro y' hy' w575759 hb' i
    obtain ⟨q, ev, -, w000881⟩ := w225687 ℂ K X y' b w575759 (by rw [hb']; exact one_ne_zero)
    have hx : X.x = fun l => X.x b * w168260.v455516 X b l :=
      funext fun l => (mul_div_cancel₀ _ (X.x_ne b)).symm
    have w269974 : ∀ (P : MvPolynomial (Fin (X.M + 1)) ℂ) e, P.IsHomogeneous e →
        MvPolynomial.aeval X.x P =
          X.x b ^ e * MvPolynomial.aeval (w168260.v455516 X b) P := by
      intro P e hP
      conv_lhs => rw [hx]
      exact w168260.w306198 hP _ _
    let v : Fin (X.M + 1) → ℂ := fun l =>
      MvPolynomial.eval y' (w697402 i l) / MvPolynomial.eval y' (HD i l)
    have w573381 : ∀ l, w271602 X (D i (w168260.v455516 X b l)) y' (v l) := fun l =>
      ⟨w697402 i l, HD i l, w121947 i l, w378007 i l, w375064 i l, by simpa using hy'.2.2.1 i l, w404953 i l,
        by simp [v]⟩
    have w724196 := w168260.w923787 w000881 hb'
    have hchain : ∀ P, w271602 X (D i (MvPolynomial.aeval (w168260.v455516 X b) P)) y'
        (∑ l, MvPolynomial.eval y' (MvPolynomial.pderiv l P) * v l) := fun P => by
      rw [w168260.v201910]
      exact w168260.w304694 w000881 _ _ _ fun l _ =>
        w168260.w349372 w000881 (w724196 _) (w573381 l)
    have w579418 : w271602 X (0 : K) y' 0 := by
      simpa using w168260.w195598 (X := X) (y := y') (0 : ℂ)
    have ha : ∀ a, ∑ l, MvPolynomial.eval y' (MvPolynomial.pderiv l (G (μ a))) * v l = 0 := by
      intro a
      obtain ⟨e, he⟩ := hhom (μ a)
      have h0 : MvPolynomial.aeval X.x (G (μ a)) = 0 :=
        (w437219 K X).1 _ e he fun y'' w417329 => by
        simpa using ((w557215 y'').1 w417329).2 (μ a)
      have h1 : MvPolynomial.aeval (w168260.v455516 X b) (G (μ a)) = 0 := by
        rw [w269974 _ e he] at h0
        exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ (X.x_ne b))
      have := hchain (G (μ a))
      rw [h1, map_zero] at this
      exact w168260.w532635 w000881 this w579418
    have hvb : v b = 0 := by
      have : w168260.v455516 X b b = 1 := div_self (X.x_ne b)
      have h2 := w573381 b
      rw [this, Derivation.map_one_eq_zero] at h2
      exact w168260.w532635 w000881 h2 w579418
    have hc : ∀ j, (if i = j then 1 else 0) * MvPolynomial.eval y' (w134706 j) +
        ζ y' j * ∑ l, MvPolynomial.eval y' (MvPolynomial.pderiv l (w134706 j)) * v l =
          ∑ l, MvPolynomial.eval y' (MvPolynomial.pderiv l (w985113 j)) * v l := by
      intro j
      have w525928 : w271602 X (z j) y' (ζ y' j) :=
        ⟨w985113 j, w134706 j, w337609 j, w137131 j, w387121 j, by simpa using hy'.2.1 j, hzeq j, by simp [ζ]⟩
      have w613953 : MvPolynomial.aeval (w168260.v455516 X b) (w134706 j) ≠ 0 := fun h0 =>
        hy'.2.1 j (w168260.w532635 w000881 (w724196 (w134706 j)) (h0 ▸ w579418))
      have heq : z j * MvPolynomial.aeval (w168260.v455516 X b) (w134706 j) =
          MvPolynomial.aeval (w168260.v455516 X b) (w985113 j) := by
        rw [hzeq j, w269974 _ _ (w137131 j), w269974 _ _ (w387121 j),
          mul_div_mul_left _ _ (pow_ne_zero _ (X.x_ne b)), div_mul_cancel₀ _ w613953]
      have hδ : w271602 X (D i (z j)) y' (if i = j then 1 else 0) := by
        rw [w637352.1 i j]
        split_ifs
        · simpa using w168260.w195598 (X := X) (y := y') (1 : ℂ)
        · exact w579418
      have hL := w168260.w211902 w000881 (w168260.w349372 w000881 w525928 (hchain (w134706 j)))
        (w168260.w349372 w000881 (w724196 (w134706 j)) hδ)
      have hD := congrArg (D i) heq
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hD
      rw [hD] at hL
      have := w168260.w532635 w000881 hL (hchain (w985113 j))
      linear_combination this
    refine ⟨v, ?_, ?_, w573381⟩
    · have w142556 : DifferentiableAt ℂ F y' := w849022.differentiable one_ne_zero y'
      funext k
      rw [w168260.v827298 w142556]
      refine Fin.cases ?_ (fun a => ?_) k
      · show fderiv ℂ (Φ 0) y' v = 0
        rw [(hΦ 0 y').fderiv]
        simpa using hvb
      · show fderiv ℂ (Φ a.succ) y' v = 0
        rw [(hΦ _ y').fderiv]
        simpa [w168260.w278055] using ha a
    · have w052822 : DifferentiableAt ℂ ζ y' :=
        (w047451.differentiableOn one_ne_zero).differentiableAt (w547309.mem_nhds hy')
      funext j
      rw [w168260.v827298 w052822]
      have hd : HasFDerivAt (fun x => ζ x j) (fderiv ℂ (fun x => ζ x j) y') y' :=
        (differentiableAt_pi.1 w052822 j).hasFDerivAt
      have h1 := hd.mul (w168260.w538091 (w134706 j) y')
      have h2 : HasFDerivAt (fun x => MvPolynomial.eval x (w985113 j))
          (ζ y' j • w168260.v592540 (w134706 j) y' +
            MvPolynomial.eval y' (w134706 j) • fderiv ℂ (fun x => ζ x j) y') y' := by
        refine h1.congr_of_eventuallyEq ?_
        filter_upwards [w547309.mem_nhds hy'] with x hx
        exact (div_mul_cancel₀ _ (hx.2.1 j)).symm
      have h3 := congrArg (· v) (h2.unique (w168260.w538091 (w985113 j) y'))
      simp only [add_apply, smul_apply, smul_eq_mul,
        w168260.w278055] at h3
      have h4 := hc j
      have hH := hy'.2.1 j
      have h5 : MvPolynomial.eval y' (w134706 j) *
          (fderiv ℂ (fun x => ζ x j) y' v - if i = j then 1 else 0) = 0 := by
        linear_combination h3 - h4
      rcases mul_eq_zero.1 h5 with h0 | h0
      · exact absurd h0 hH
      rw [sub_eq_zero] at h0
      rw [h0, Pi.single_apply]
      simp [eq_comm]
  have hsurj : Function.Surjective (fderiv ℂ F y) := by
    apply w168260.w774402
    have hrows : (fun k l => fderiv ℂ F y (Pi.single l 1) k) =
        Fin.cons (fun l => (Pi.single l (1 : ℂ) : Fin (X.M + 1) → ℂ) b)
          (fun a l => MvPolynomial.eval y (MvPolynomial.pderiv l (G (μ a)))) := by
      funext k l
      rw [w168260.v827298 (w849022.differentiable one_ne_zero y)]
      refine Fin.cases ?_ (fun a => ?_) k
      · show fderiv ℂ (Φ 0) y _ = _
        rw [(hΦ 0 y).fderiv]
        simp
      · show fderiv ℂ (Φ a.succ) y _ = _
        rw [(hΦ _ y).fderiv]
        simp [w168260.w278055, Pi.single_apply]
    rw [hrows, linearIndependent_finCons]
    refine ⟨hind, fun hmem => ?_⟩
    have hE : ∀ u ∈ Submodule.span ℂ
        (Set.range fun a l => MvPolynomial.eval y (MvPolynomial.pderiv l (G (μ a)))),
        ∑ l, u l * y l = 0 := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨a, rfl⟩ := hu
        obtain ⟨e, he⟩ := hhom (μ a)
        have := congrArg (MvPolynomial.eval y) he.sum_X_mul_pderiv
        simpa [map_sum, mul_comm, ((w557215 y).1 hy).2 (μ a)] using this
      | zero => simp
      | add u w _ _ hu hw => simp [add_mul, Finset.sum_add_distrib, hu, hw]
      | smul c u _ hu => simp [mul_assoc, ← Finset.mul_sum, hu]
    have := hE _ hmem
    simp [Pi.single_apply, hyb] at this
  obtain ⟨U, W, ψ, hU, hW, w072924, w819034, hψ, w018716, w031074⟩ :=
    implicit (X.M + 1) (r + 1) n F ζ y w492572 (by omega) w547309 w499603 w849022.contDiffOn w047451 hsurj
      (fun i => let ⟨v, h1, h2, _⟩ := key y w499603 hy hyb i; ⟨v, h1, h2⟩)
  have point : ∀ w ∈ U, w405265 X (ψ w) ∧ ψ w b = 1 ∧ ψ w ∈ W := fun w hw =>
    ⟨w167635 _ (w819034 (w031074 w hw).1) (w031074 w hw).2.1, ((hF0 _).1 (w031074 w hw).2.1).1, (w031074 w hw).1⟩
  refine ⟨U, W, ψ, ⟨w637352, ⟨hU, hW⟩, hψ, point, ?_, ?_, ?_, ?_⟩, w072924, ?_⟩
  · intro y' w192457 w575759 hb'
    exact w018716 y' w192457 ((hF0 y').2 ⟨hb', fun a => ((w557215 y').1 w575759).2 _⟩)
  · intro C w734784 hC
    have w181343 : {w ∈ U | ψ w ∈ C} = ζ '' (C ∩ {y' | F y' = 0}) := by
      ext w
      constructor
      · rintro ⟨w616946, w932404⟩
        exact ⟨ψ w, ⟨w932404, (w031074 w w616946).2.1⟩, (w031074 w w616946).2.2.1⟩
      · rintro ⟨y', ⟨w467894, hF⟩, rfl⟩
        obtain ⟨w, hw, rfl⟩ := w018716 y' (w734784 w467894) hF
        rw [(w031074 w hw).2.2.1]
        exact ⟨hw, w467894⟩
    rw [w181343]
    exact (hC.inter_right (isClosed_eq w849022.continuous continuous_const)).image_of_continuousOn
      (w047451.continuousOn.mono fun y' hy' => w819034 (w734784 hy'.1))
  · intro w hw i
    have h1 := congrFun (w031074 w hw).2.2.1 i
    exact ⟨w985113 i, w134706 i, w337609 i, w137131 i, w387121 i, by simpa using (w819034 (w031074 w hw).1).2.1 i, hzeq i,
      by rw [← h1]; simp [ζ]⟩
  · intro w hw i l
    obtain ⟨v, w599514, w663548, w573381⟩ := key (ψ w) (w819034 (w031074 w hw).1) (point w hw).1 (point w hw).2.1 i
    rw [(w031074 w hw).2.2.2 (Pi.single i 1) v w599514 w663548]
    exact w573381 l
  · intro t ht w hw
    exact ⟨_, GT t ht, w527224 t ht, eT t ht, w232560 t ht, hHT t ht,
      by simpa using (w819034 (w031074 w hw).1).2.2.2 ⟨t, ht⟩, w971312 t ht, rfl⟩

end w439130.w691679
