import P.M91589

noncomputable section

open Metric Set Topology Filter

namespace w439130.w705092.v746865
open w772194 (v506607 w142498 w984732)

variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n : ℕ}

private lemma w154765 {Q : MvPolynomial (Fin n) ℂ} (hQ : Q ≠ 0) {S : Set (v506607 n)}
    {w : v506607 n} (hS : S ∈ 𝓝 w) : ∃ ζ ∈ S, MvPolynomial.eval ζ Q ≠ 0 := by
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hS
  refine hQ (MvPolynomial.funext_set (fun i => ball (w i) ε)
    (fun i => infinite_of_mem_nhds (w i) (ball_mem_nhds (w i) hε)) fun x hx => ?_)
  rw [map_zero]
  apply hcon x
  apply hball
  rw [ball_pi w hε]
  exact hx

private lemma w111741 (H : MvPolynomial (Fin n) ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ : v506607 n, ‖MvPolynomial.eval ζ H‖ ≤ C * (1 + w142498 ζ) ^ H.totalDegree := by
  refine ⟨∑ s ∈ H.support, ‖H.coeff s‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun ζ => ?_⟩
  have w654061 : 0 ≤ w142498 ζ := Finset.sum_nonneg fun _ _ => by positivity
  have hT : 1 ≤ 1 + w142498 ζ := by linarith
  have w721131 : ∀ i, ‖ζ i‖ ≤ 1 + w142498 ζ := fun i => by
    have hi : ‖ζ i‖ ^ 2 ≤ w142498 ζ :=
      Finset.single_le_sum (f := fun j => ‖ζ j‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)
    nlinarith [sq_nonneg (‖ζ i‖ - 1)]
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s hs => ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ∏ i, ‖ζ i ^ s i‖ ≤ ∏ i, (1 + w142498 ζ) ^ s i := by
        simp_rw [norm_pow]
        gcongr with i
        exact w721131 i
    _ = (1 + w142498 ζ) ^ ∑ i, s i := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (1 + w142498 ζ) ^ H.totalDegree := by
        refine pow_le_pow_right₀ hT ?_
        have := MvPolynomial.le_totalDegree hs
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this

private lemma v511997 {R : Subalgebra k K} (φ : w703009 R) : φ.val 1 = 1 := by
  simp only [w703009.val, R.one_mem, ↓reduceDIte]
  exact map_one (show R →ₐ[k] ℂ from φ)

private lemma v939105 {R : Subalgebra k K} {a b : K} (ha : a ∈ R) (hb : b ∈ R) (φ : w703009 R) :
    φ.val (a * b) = φ.val a * φ.val b := by
  simp only [w703009.val, ha, hb, R.mul_mem ha hb, ↓reduceDIte]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨a, ha⟩ ⟨b, hb⟩

private lemma w650348 {R : Subalgebra k K} {z : Fin n → K} {D : Fin n → Derivation k K K}
    (h : ∀ i j, D j (z i) ∈ R) :
    v511422 D z ∈ R ∧ ∀ φ : w703009 R, φ.val (v511422 D z) = (Matrix.of fun i j => φ.val (D j (z i))).det := by
  let M : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => ⟨D j (z i), h i j⟩
  have e : ((M.det : R) : K) = v511422 D z := by
    change (R.val : R →+* K) M.det = _
    rw [RingHom.map_det]
    rfl
  refine ⟨e ▸ M.det.2, fun φ => ?_⟩
  have hmem : v511422 D z ∈ R := e ▸ M.det.2
  simp only [w703009.val, hmem, ↓reduceDIte]
  have e' : (⟨v511422 D z, hmem⟩ : R) = M.det := Subtype.ext e.symm
  rw [e', show (show R →ₐ[k] ℂ from φ) M.det = ((show R →ₐ[k] ℂ from φ) : R →+* ℂ) M.det from rfl,
    RingHom.map_det]
  congr 1
  ext i j
  simp [M, h i j]
  rfl

private lemma w328856 (R : Subalgebra k K) : T2Space (w703009 R) := by
  refine T2Space.of_injective_continuous (f := fun (φ : w703009 R) (s : K) => φ.val s) (fun φ ψ hφψ => ?_)
    continuous_induced_dom
  refine AlgHom.ext (φ₁ := (show R →ₐ[k] ℂ from φ)) (φ₂ := (show R →ₐ[k] ℂ from ψ)) fun s => ?_
  have := congrFun hφψ s
  simpa [w703009.val, s.2] using this

private lemma w756654 {R : Subalgebra k K} {ι : Type} (s : ι → K) :
    Continuous (w703009.v821038 s : w703009 R → ι → ℂ) :=
  continuous_pi fun i => (continuous_apply (s i)).comp
    (continuous_induced_dom (f := fun (φ : w703009 R) (t : K) => φ.val t))

private lemma w740536 {R : Subalgebra k K} {U : w166840 (w703009 R) n} {z : Fin n → K}
    {D : Fin n → Derivation k K K} (hD : v028177 U D) (hz : ∀ i, z i ∈ R) (w938110 : ∀ i, U.w750543 (w703009.val (z i)))
    {O : Set (v506607 n)} {σ : v506607 n → w703009 R} (hσ : U.w166675 O σ) {ζ : v506607 n} (hζ : ζ ∈ O) :
    (fderiv ℂ (w703009.v821038 z ∘ σ) ζ).det = (σ ζ).val (v511422 D z) := by
  have hdiff : ∀ i, DifferentiableAt ℂ (w703009.val (z i) ∘ σ) ζ := fun i =>
    ((w938110 i) O σ hσ ζ hζ).differentiableAt (hσ.1.mem_nhds hζ)
  have hF : (w703009.v821038 z ∘ σ) = fun w i => (w703009.val (z i) ∘ σ) w := rfl
  rw [hF, fderiv_pi hdiff, ContinuousLinearMap.det, ← LinearMap.det_toMatrix',
    (w650348 fun i j => (hD (z i) (hz i) j).1).2]
  congr 1
  ext i j
  rw [LinearMap.toMatrix'_apply]
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.pi_apply, Matrix.of_apply]
  exact (hD (z i) (hz i) j).2 O σ hσ ζ hζ

private lemma w113339 (w998366 : w110100) {X : Type} [TopologicalSpace X] {U : w166840 X n}
    (hU : U.w169128) {f : Fin n → X → ℂ} (hf : ∀ i, U.w418478 (f i)) (H : MvPolynomial (Fin n) ℂ) :
    U.w418478 fun x => MvPolynomial.eval (fun i => f i x) H := by
  obtain ⟨w724196, w633072, -⟩ := w998366 n X U hU
  induction H using MvPolynomial.induction_on with
  | C a => simpa using w724196 (MvPolynomial.C a)
  | add p q hp hq =>
    convert (w633072 _ _ hp hq).1 using 1
    funext x
    simp
  | mul_X p i hp =>
    convert (w633072 _ _ hp (hf i)).2 using 1
    funext x
    simp

private lemma w199205 (w727006 : v602443) {R : Subalgebra k K} {U : w166840 (w703009 R) n}
    {ξ z : Fin n → K} {D : Fin n → Derivation k K K} (hU : w126579 U ξ D) (hz : ∀ i, z i ∈ R)
    (w713276 : ∀ φ : w703009 R, φ.val (v511422 D z) ≠ 0) : U.Indep (fun i => w703009.val (z i)) 1 := by
  intro Q hQ
  obtain ⟨w660042, hconn⟩ := hU.w023062
  obtain ⟨x₀, hx₀⟩ := hconn.nonempty
  have w826227 := w660042.2.1 x₀ hx₀
  have hopen : IsOpen {ζ : v506607 n | MvPolynomial.eval ζ U.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen _ w826227
  obtain ⟨-, -, w345188, -⟩ := w727006.w793227 n (w703009 R) U w660042
  obtain ⟨σ, hσ, hbij⟩ := w345188 (ball (U.p x₀) r) isOpen_ball (convex_ball _ _) fun ζ hζ => hball hζ
  obtain ⟨i, -, hi⟩ := (hbij _ (mem_ball_self hr)).surjOn (show x₀ ∈ U.v288850 (U.p x₀) from ⟨hx₀, rfl⟩)
  have w938110 : ∀ j, U.w750543 (w703009.val (z j)) := fun j => (hU.w998366 _ (hz j)).1
  have w253060 : AnalyticAt ℂ (w703009.v821038 z ∘ σ i) (U.p x₀) := by
    have : ∀ j, AnalyticAt ℂ (w703009.val (z j) ∘ σ i) (U.p x₀) := fun j =>
      ((w727006.w519636.w357069 n _ isOpen_ball).1 _ (w938110 j _ _ (hσ i))).1 _ (mem_ball_self hr)
    exact AnalyticAt.pi this
  have w090100 : (fderiv ℂ (w703009.v821038 z ∘ σ i) (U.p x₀)).det ≠ 0 := by
    rw [w740536 hU.w218442 hz w938110 (hσ i) (mem_ball_self hr)]
    exact w713276 _
  let e := (LinearMap.equivOfDetNeZero _ w090100).toContinuousLinearEquiv
  have hstrict : HasStrictFDerivAt (w703009.v821038 z ∘ σ i) (e : v506607 n →L[ℂ] v506607 n) (U.p x₀) :=
    w253060.hasStrictFDerivAt
  have hmem : (w703009.v821038 z ∘ σ i) '' ball (U.p x₀) r ∈ 𝓝 ((w703009.v821038 z ∘ σ i) (U.p x₀)) := by
    rw [← hstrict.map_nhds_eq_of_equiv]
    exact image_mem_map (ball_mem_nhds _ hr)
  obtain ⟨w, ⟨ζ, hζ, rfl⟩, hw⟩ := w154765 hQ hmem
  refine ⟨σ i ζ, ((hσ i).2.2 ζ hζ).1, one_ne_zero, ?_⟩
  simp only [Pi.one_apply, div_one]
  exact hw

private lemma w275723 {X : Type} [TopologicalSpace X] {V : w166840 X n} (hV : V.w169128) {q : X → v506607 n}
    (hq : ∀ x ∈ V.Ω, V.p x = q x) {H : MvPolynomial (Fin n) ℂ} (hH : H ≠ 0)
    (w285364 : ∀ x ∈ V.Ω, MvPolynomial.eval (q x) H ≠ 0) : (⟨V.Ω, q, V.Δ * H⟩ : w166840 X n).w169128 := by
  obtain ⟨hΔ, w976298, hcov, hfin⟩ := hV
  refine ⟨mul_ne_zero hΔ hH, fun x hx => ?_, fun ξ hξ => ?_, fun ξ => (hfin ξ).subset ?_⟩
  · show MvPolynomial.eval (q x) (V.Δ * H) ≠ 0
    rw [MvPolynomial.eval_mul, ← hq x hx]
    exact mul_ne_zero (w976298 x hx) (by rw [hq x hx]; exact w285364 x hx)
  · have hres : (V.Ω.domRestrict q : V.Ω → v506607 n) = V.Ω.domRestrict V.p :=
      funext fun x => (hq x.1 x.2).symm
    have w474137 : MvPolynomial.eval ξ (V.Δ * H) ≠ 0 := hξ
    rw [MvPolynomial.eval_mul] at w474137
    show IsEvenlyCovered (V.Ω.domRestrict q) ξ _
    rw [hres]
    exact hcov ξ (left_ne_zero_of_mul w474137)
  · rintro x ⟨hx, w781178⟩
    exact ⟨hx, by rw [mem_preimage, hq x hx]; exact w781178⟩

private lemma w234660 {X : Type} [TopologicalSpace X] {V : w166840 X n} (hΔ : V.Δ ≠ 0) {q : X → v506607 n}
    (hq : ∀ x ∈ V.Ω, V.p x = q x) {H : MvPolynomial (Fin n) ℂ} (hH : H ≠ 0) {f : X → ℂ} (hf : V.w418478 f) :
    (⟨V.Ω, q, V.Δ * H⟩ : w166840 X n).w418478 f := by
  obtain ⟨w938110, a, C, hC⟩ := hf
  obtain ⟨C', w975611, hC'⟩ := w111741 H
  refine ⟨fun O σ hσ => w938110 O σ ⟨hσ.1, hσ.2.1, fun ξ hξ => ⟨(hσ.2.2 ξ hξ).1, ?_⟩⟩, a, C' ^ a * max C 0,
    fun x hx => ?_⟩
  · rw [hq _ (hσ.2.2 ξ hξ).1]
    exact (hσ.2.2 ξ hξ).2
  · show ‖MvPolynomial.eval (q x) (V.Δ * H)‖ ^ a * ‖f x‖ ≤
      C' ^ a * max C 0 * (1 + w142498 (q x)) ^ (a * ((V.Δ * H).totalDegree + 1))
    have h1 := hC x hx
    rw [hq x hx] at h1
    have hT : 1 ≤ 1 + w142498 (q x) := by
      have : 0 ≤ w142498 (q x) := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    rw [MvPolynomial.eval_mul, norm_mul, mul_pow, MvPolynomial.totalDegree_mul_of_isDomain hΔ hH]
    have h2 : ‖MvPolynomial.eval (q x) H‖ ^ a ≤ (C' * (1 + w142498 (q x)) ^ H.totalDegree) ^ a :=
      pow_le_pow_left₀ (norm_nonneg _) (hC' _) _
    have h3 : ‖MvPolynomial.eval (q x) V.Δ‖ ^ a * ‖f x‖ ≤
        max C 0 * (1 + w142498 (q x)) ^ (a * (V.Δ.totalDegree + 1)) :=
      h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    calc ‖MvPolynomial.eval (q x) V.Δ‖ ^ a * ‖MvPolynomial.eval (q x) H‖ ^ a * ‖f x‖
        = ‖MvPolynomial.eval (q x) H‖ ^ a * (‖MvPolynomial.eval (q x) V.Δ‖ ^ a * ‖f x‖) := by ring
      _ ≤ (C' * (1 + w142498 (q x)) ^ H.totalDegree) ^ a *
          (max C 0 * (1 + w142498 (q x)) ^ (a * (V.Δ.totalDegree + 1))) :=
        mul_le_mul h2 h3 (by positivity) (by positivity)
      _ = C' ^ a * max C 0 * (1 + w142498 (q x)) ^ (a * (V.Δ.totalDegree + H.totalDegree + 1)) := by
        rw [mul_pow, ← pow_mul]
        rw [show a * (V.Δ.totalDegree + H.totalDegree + 1) = H.totalDegree * a + a * (V.Δ.totalDegree + 1) by ring,
          pow_add]
        ring

private lemma w042210 (w364208 : w742713) {X : Type} [TopologicalSpace X] [T2Space X] {V : w166840 X n}
    (hV : V.w169128) {q : X → v506607 n} (hqc : Continuous q) (hq : ∀ x ∈ V.Ω, V.p x = q x) {x : X}
    (hx : x ∈ closure V.Ω) (hΔ : MvPolynomial.eval (q x) V.Δ ≠ 0) : x ∈ V.Ω := by
  obtain ⟨-, -, w800729, -⟩ := w364208 n X V hV
  have hopen : IsOpen {ζ : v506607 n | MvPolynomial.eval ζ V.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval V.Δ) continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen (q x) hΔ
  obtain ⟨σ, hσ, hbij⟩ := w800729 (ball (q x) ε) isOpen_ball (convex_ball _ _) fun ξ hξ => hball hξ
  have hr : ε / 2 < ε := half_lt_self hε
  have hsub : closedBall (q x) (ε / 2) ⊆ ball (q x) ε := closedBall_subset_ball hr
  set C : Set X := ⋃ i, σ i '' closedBall (q x) (ε / 2)
  have hC : IsCompact C := isCompact_iUnion fun i =>
    (isCompact_closedBall (q x) (ε / 2)).image_of_continuousOn ((hσ i).2.1.mono hsub)
  have w634210 : C ⊆ V.Ω := by
    rintro _ ⟨_, ⟨i, rfl⟩, ζ, hζ, rfl⟩
    exact ((hσ i).2.2 ζ (hsub hζ)).1
  have w610499 : V.Ω ∩ q ⁻¹' ball (q x) (ε / 2) ⊆ C := by
    rintro y ⟨hy, w415551⟩
    have w598112 : q y ∈ ball (q x) ε := ball_subset_ball hr.le w415551
    have w423081 : y ∈ V.v288850 (q y) := ⟨hy, by simp [hq y hy]⟩
    obtain ⟨i, -, hi⟩ := (hbij (q y) w598112).surjOn w423081
    exact mem_iUnion.2 ⟨i, q y, ball_subset_closedBall w415551, hi⟩
  have hxq : x ∈ q ⁻¹' ball (q x) (ε / 2) := mem_ball_self (half_pos hε)
  have w005232 : x ∈ closure (q ⁻¹' ball (q x) (ε / 2) ∩ V.Ω) :=
    (isOpen_ball.preimage hqc).inter_closure ⟨hxq, hx⟩
  rw [inter_comm] at w005232
  exact w634210 (hC.isClosed.closure_subset_iff.2 w610499 w005232)

theorem w877245 : w036368 := by
  intro w727006 _ k K _ _ _ _ n R U ξ z D hU hz w083319 hinv
  have w185153 : ∀ i j, D j (z i) ∈ R := fun i j => (hU.w218442 (z i) (hz i) j).1
  obtain ⟨w627974, -⟩ := w650348 w185153
  have w713276 : ∀ φ : w703009 R, φ.val (v511422 D z) ≠ 0 := by
    intro φ h
    have := v939105 w627974 hinv φ
    rw [mul_inv_cancel₀ w083319, v511997, h, zero_mul] at this
    exact one_ne_zero this
  have hind : U.Indep (fun i => w703009.val (z i)) 1 := w199205 w727006 hU hz w713276
  refine ⟨hind, fun H hH => ?_⟩
  have w639213 : ∀ i, U.w418478 (w703009.val (z i)) := fun i => hU.w998366 _ (hz i)
  have w615434 : U.w418478 fun φ : w703009 R => MvPolynomial.eval (φ.v821038 z) H :=
    w113339 w727006.w998366 hU.w023062.1 w639213 H
  have hgne : ∃ x ∈ U.Ω, MvPolynomial.eval (x.v821038 z) H ≠ 0 := by
    obtain ⟨x, hx, -, hQ⟩ := hind H hH
    simp only [Pi.one_apply, div_one] at hQ
    exact ⟨x, hx, hQ⟩
  have w313712 : U.w418478 (1 : w703009 R → ℂ) := by
    have := hU.w998366 1 R.one_mem
    convert this using 1
    funext φ
    exact (v511997 φ).symm
  obtain ⟨-, w795422⟩ := w727006.w456633 n (w703009 R) U (fun φ => MvPolynomial.eval (φ.v821038 z) H) hU.w023062 w615434 hgne
  obtain ⟨V, J, w295866, hV⟩ := w795422 (fun i => w703009.val (z i)) 1 w639213 w313712 hind
  have w534393 : ∀ x ∈ V.Ω, V.p x = x.v821038 z := fun x hx => funext fun i => by
    simpa [w703009.v821038] using (hV x hx).2.2 i
  obtain ⟨hVs, w536982, ⟨h, w146983, w691811, w721131⟩, w159164, -, -, -⟩ := w295866
  have w760078 : ∀ x ∈ V.Ω, MvPolynomial.eval (x.v821038 z) H ≠ 0 := fun x hx => (hV x hx).1
  have := w328856 R
  refine ⟨⟨V.Ω, w703009.v821038 z, V.Δ * H⟩, w703009.val (v511422 D z), ⟨w275723 hVs w534393 hH w760078, w536982,
    ⟨h, w146983, w691811, fun i => ?_⟩, fun f hf => w234660 hVs.1 w534393 hH (w159164 f hf),
    w234660 hVs.1 w534393 hH (w159164 _ (hU.w998366 _ w627974)), fun x _ => w713276 x,
    fun O σ hσ ζ hζ _ => w740536 hU.w218442 hz (fun i => (w639213 i).1) hσ hζ⟩, ?_, ?_,
    fun φ _ => ⟨rfl, rfl⟩⟩
  · obtain ⟨f, hf, hfe⟩ := w721131 i
    refine ⟨f, hf, fun x hx => ?_⟩
    show x.v821038 z i * h x = f x
    rw [← w534393 x hx]
    exact hfe x hx
  · ext x
    constructor
    · intro hx
      have hxU : x ∈ U.Ω := by rw [w691811] at hx; exact hx.1
      refine ⟨hxU, ?_⟩
      rw [MvPolynomial.eval_mul]
      exact mul_ne_zero (by rw [← w534393 x hx]; exact hVs.2.1 x hx) (w760078 x hx)
    · rintro ⟨hxU, hx⟩
      rw [MvPolynomial.eval_mul] at hx
      have w692779 : x ∈ closure V.Ω := by
        obtain ⟨y, hy⟩ := w536982
        have hy' := hy
        rw [w691811] at hy'
        have := (w727006.w793227 n (w703009 R) U hU.w023062.1).2.2.2.2.2.2.1 hU.w023062.2.isPreconnected h w146983.1
          ⟨y, hy'.1, hy'.2⟩ |>.1 hxU
        rwa [w691811]
      exact w042210 w727006.w793227 hVs (w756654 z) w534393 w692779 (left_ne_zero_of_mul hx)
  · intro ζ hζ
    rw [MvPolynomial.eval_mul] at hζ
    exact right_ne_zero_of_mul hζ

end w439130.w705092.v746865
