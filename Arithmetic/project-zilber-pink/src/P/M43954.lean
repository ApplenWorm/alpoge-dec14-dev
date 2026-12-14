import Mathlib
import P.M71941
import P.M48577
import P.M82588
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w228282.w468798
open Matrix Complex Filter Topology Metric w810138 w810138.w468798
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

structure w337312 {g : ℕ} {m : Type} [Fintype m] (U : w369767 g m) (𝓜 : Subalgebra ℂ (w541248 g → ℂ))
    (X : w612121 g → w541248 g → w541248 g) (G : w541248 g → v460876 g ℂ) : Prop where
  w861585 : ∀ p q, (fun v => X p v q) ∈ 𝓜
  w534912 : ∀ i j, (fun v => G v i j) ∈ 𝓜
  w809759 : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, ∀ p, fderiv ℂ (w177209 γ) v (X p v) = X p (w177209 γ v)
  w163620 : ∀ γ ∈ U.Γ, ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ U.Ω, G (w177209 γ v) = ε • (w154094 ℂ γ * G v)
  flag : ∀ v ∈ U.Ω, (G v).toBlocks₁₂ = sym v * (G v).toBlocks₂₂

theorem w012349 (w345179 : w490032) (w976346 : w639729) {g : ℕ} {m : Type} [Fintype m] {U : w369767 g m} {f : w612121 g → m}
    {𝓜 : Subalgebra ℂ (w541248 g → ℂ)} (hM : w833607 U f 𝓜) (W : w541248 g → w300491 g) (ι : w541248 g → ℂ) (n : ℕ) (hn : 0 < n)
    (hW : ∀ i j, (fun v => W v i j) ∈ 𝓜) (hι : ι ∈ 𝓜) (w451795 : ∀ γ ∈ U.Γ, ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ U.Ω,
      W (w177209 γ v) = ε • (den γ.1 (sym v) * W v) ∧ ι (w177209 γ v) * (den γ.1 (sym v)).det ^ n = ι v) :
    ∃ X G, w337312 U 𝓜 X G ∧ ∀ v1 ∈ U.Ω, (W v1).det ≠ 0 → ι v1 ≠ 0 →
      LinearIndependent ℂ (fun p => X p v1) ∧ (G v1).det ≠ 0 := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  let W' : w541248 g → w300491 g := fun v => (ι v * (W v).det ^ n) • (W v).adjugate
  have hW' : w087111 𝓜 W' := (w087111.v179057 hW).smul (𝓜.mul_mem hι (𝓜.pow_mem (w087111.det hW) n))
  have w012486 : ∀ v, W' v * W v = (ι v * (W v).det ^ (n + 1)) • (1 : w300491 g) := fun v => by
    simp only [W', Matrix.smul_mul, adjugate_mul, smul_smul]
    rw [pow_succ, mul_assoc]
  let L : w541248 g → w541248 g →ₗ[ℂ] w541248 g := fun v =>
    w349199 ∘ₗ LinearMap.mulRight ℂ (W' v) ∘ₗ LinearMap.mulLeft ℂ (W' v)ᵀ ∘ₗ w574846
  have hL : ∀ v z, sym (L v z) = (W' v)ᵀ * sym z * W' v := fun v z =>
    w809892 (A := (W' v)ᵀ * sym z * W' v) (by simp only [transpose_mul, w620206, transpose_transpose, Matrix.mul_assoc])
  let X : w612121 g → w541248 g → w541248 g := fun p v => L v (Pi.single p 1)
  have hX : ∀ p q, (fun v => X p v q) ∈ 𝓜 := fun p q =>
    ((hW'.v159054.mul (w087111.const (sym (Pi.single p 1)))).mul hW') q.1.1 q.1.2
  have hsym : w087111 𝓜 (sym (g := g)) := fun i j => by
    simp only [w740389]
    exact (hM.co _).1
  let w101355 : w541248 g → Matrix (w768082 g) (Fin g) ℂ := fun v => fromRows (sym v * W v) (W v)
  have w755951 : w087111 𝓜 w101355 := by
    rintro (i | i) j
    exacts [hsym.mul hW i j, hW i j]
  have hinv : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, ∀ p, fderiv ℂ (w177209 γ) v (X p v) = X p (w177209 γ v) := by
    intro γ hγ v w573381 p
    obtain ⟨ε, hε, hl⟩ := w451795 γ hγ
    obtain ⟨h1, h2⟩ := hl v w573381
    have hj := U.w795163 γ hγ v w573381
    set j := den γ.1 (sym v) with w080892
    have h3 : W' (w177209 γ v) * j = (ε ^ (g * n + (g - 1))) • W' v := by
      simp only [W']
      rw [h1, adjugate_smul, adjugate_mul_distrib, det_smul, det_mul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.mul_assoc, adjugate_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, smul_smul, smul_smul, ← h2,
        Fintype.card_fin]
      congr 1
      ring
    have h4 : jᵀ * sym (X p (w177209 γ v)) * j = sym (X p v) := by
      rw [hL, hL]
      calc _ = (W' (w177209 γ v) * j)ᵀ * sym (Pi.single p 1) * (W' (w177209 γ v) * j) := by
            simp only [transpose_mul, Matrix.mul_assoc]
        _ = _ := by
            rw [h3, transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_pow, ← sq,
              hε, one_pow, one_smul]
    have h5 := w976346 g γ v (X p v) hj
    rw [← h4] at h5
    have hu : IsUnit j := (isUnit_iff_isUnit_det j).2 hj.isUnit
    have hu' : IsUnit jᵀ := (isUnit_iff_isUnit_det _).2 (by rw [det_transpose]; exact hj.isUnit)
    exact w401125 (hu'.mul_left_cancel (hu.mul_right_cancel h5))
  refine ⟨X, fun v => fromCols (of fun i a => w069117 ℂ w101355 v (X ⟨(a, a), le_rfl⟩ v) i a) (w101355 v), ⟨hX, ?_, hinv,
    fun γ hγ => ?_, fun v _ => rfl⟩, fun v1 hv1 hd w637900 => ?_⟩
  · rintro i (a | a)
    exacts [hM.field (hX _) (w755951 i a), w755951 i a]
  · obtain ⟨ε, hε, hl⟩ := w451795 γ hγ
    have h1 : ∀ v ∈ U.Ω, w101355 (w177209 γ v) = (ε • w154094 ℂ γ) * w101355 v := fun v w573381 => by
      have h2 : ∀ y, w101355 y = fromRows (sym y) (1 : w300491 g) * W y := fun y => by
        rw [fromRows_mul, Matrix.one_mul]
      rw [h2, h2, (hl v w573381).1, Matrix.smul_mul, ← Matrix.mul_assoc (w154094 ℂ γ),
        ((w345179 g v).2 γ (U.w795163 γ hγ v w573381)).2.2.1, Matrix.mul_smul, Matrix.mul_assoc]
    have han : w906474 ℂ w101355 U.Ω := fun i j => hM.w464246 _ (w755951 i j)
    refine ⟨ε, hε, fun v w573381 => ?_⟩
    rw [← Matrix.smul_mul, mul_fromCols, h1 v w573381]
    congr 1
    ext i a
    rw [of_apply, ← hinv γ hγ v w573381, w575911 w345179 han han hγ _ h1 w573381]
    rfl
  have hφ : ι v1 * (W v1).det ^ (n + 1) ≠ 0 := mul_ne_zero w637900 (pow_ne_zero _ hd)
  have hd' : (W' v1).det ≠ 0 := fun h0 => by
    have := congrArg det (w012486 v1)
    rw [det_mul, h0, zero_mul, det_smul, det_one, mul_one] at this
    exact pow_ne_zero _ hφ this.symm
  constructor
  · have hu : IsUnit (W' v1) := (isUnit_iff_isUnit_det _).2 hd'.isUnit
    have hu' : IsUnit (W' v1)ᵀ := (isUnit_iff_isUnit_det _).2 (by rw [det_transpose]; exact hd'.isUnit)
    have := (Pi.basisFun ℂ (w612121 g)).linearIndependent.map' (L v1) (LinearMap.ker_eq_bot.2 fun z z' h => by
      have h2 := congrArg sym h
      rw [hL, hL] at h2
      exact w401125 (hu'.mul_left_cancel (hu.mul_right_cancel h2)))
    simpa [Function.comp_def] using this
  · have hG : fromCols (of fun i a => w069117 ℂ w101355 v1 (X ⟨(a, a), le_rfl⟩ v1) i a) (w101355 v1) =
        fromBlocks 1 (sym v1) 0 1 * fromBlocks ((ι v1 * (W v1).det ^ (n + 1)) • (W' v1)ᵀ) 0
          (of fun i a => w069117 ℂ W v1 (X ⟨(a, a), le_rfl⟩ v1) i a) (W v1) := by
      rw [fromBlocks_multiply]
      simp only [Matrix.one_mul, Matrix.zero_mul, zero_add]
      ext (i | i) (a | a)
      · show w069117 ℂ (fun v => sym v * W v) v1 (X ⟨(a, a), le_rfl⟩ v1) i a = _
        rw [w917986 (f := sym) (w339855 analyticAt_id) (fun i j => hM.w464246 _ (hW i j) v1 hv1)]
        have h1 := w647851 (g := g) (differentiableAt_id (x := v1)) (X ⟨(a, a), le_rfl⟩ v1)
        rw [fderiv_id] at h1
        rw [show w069117 ℂ sym v1 _ = sym (X ⟨(a, a), le_rfl⟩ v1) from h1, hL, w697300, Matrix.mul_assoc,
          w012486, Matrix.mul_smul, Matrix.mul_one, Matrix.add_apply, Matrix.smul_apply, mul_single_apply_same,
          mul_one]
        rfl
      all_goals rfl
    beta_reduce
    rw [hG, det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_smul, det_transpose, det_one]
    exact mul_ne_zero (by simp) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hφ) hd') hd)

theorem w169480 : w882964 := by
  intro w345179 w976346 n0 g m _ U f 𝓜 hM W₀ ι n hn w783065 hι w451795
  obtain ⟨X, G, hF, w167635⟩ := w012349 w345179 w976346 hM W₀ ι n hn w783065 hι w451795
  let x : w541248 g → w612121 g → ℂ := fun v p => U.x v (f p)
  have hx : ∀ v ∈ U.Ω, ∀ z k, fderiv ℂ x v z k = fderiv ℂ (fun y => U.x y (f k)) v z := fun v w573381 z k => by
    rw [(hasFDerivAt_pi'.1 (analyticAt_pi_iff.2 fun p => hM.w464246 _ (hM.co p).2 v w573381 :
      AnalyticAt ℂ x v).differentiableAt.hasFDerivAt k).fderiv]
    rfl
  let Ξ : w541248 g → Matrix (w612121 g) (w612121 g) ℂ := fun v => of fun p k => fderiv ℂ (fun y => U.x y (f k)) v (X p v)
  let N : w541248 g → v460876 g ℂ := fun v => (G v)ᵀ * Matrix.J (Fin g) ℂ * G v
  let Y : w612121 g → w541248 g → v460876 g ℂ := fun p v => (G v)ᵀ * Matrix.J (Fin g) ℂ * w069117 ℂ G v (X p v)
  have hG : w087111 𝓜 G := hF.w534912
  have w943557 : w087111 𝓜 Ξ := fun p k => hM.field (hF.w861585 p) (hM.co k).2
  have hN : w087111 𝓜 N := (hG.v159054.mul (w087111.const _)).mul hG
  have hY : ∀ p, w087111 𝓜 (Y p) := fun p =>
    (hG.v159054.mul (w087111.const _)).mul fun i j => hM.field (hF.w861585 p) (hG i j)
  have han : w906474 ℂ G U.Ω := fun i j => hM.w464246 _ (hG i j)
  have hinv : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, Ξ (w177209 γ v) = Ξ v ∧ N (w177209 γ v) = N v ∧ ∀ p, Y p (w177209 γ v) = Y p v := by
    intro γ hγ v w573381
    obtain ⟨ε, hε, hl⟩ := hF.w163620 γ hγ
    have h1 : ∀ A B : v460876 g ℂ, (ε • (w154094 ℂ γ * A))ᵀ * Matrix.J (Fin g) ℂ * (ε • (w154094 ℂ γ * B)) =
        Aᵀ * Matrix.J (Fin g) ℂ * B := fun A B => by
      conv_rhs => rw [← w435973 ℂ γ]
      simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, hε, one_smul, transpose_mul,
        Matrix.mul_assoc]
    refine ⟨?_, by simp only [N, hl v w573381, h1], fun p => ?_⟩
    · ext p k
      have hk : w906474 ℂ (fun y => of fun (_ _ : Unit) => U.x y (f k)) U.Ω := fun _ _ => hM.w464246 _ (hM.co k).2
      have := w575911 w345179 hk hk hγ 1 (fun y hy => by rw [Matrix.one_mul, (U.w050415 γ hγ y hy).2]) w573381 (X p v)
      rw [Matrix.one_mul, hF.w809759 γ hγ v w573381] at this
      exact congrFun (congrFun this ()) ()
    · simp only [Y]
      rw [← hF.w809759 γ hγ v w573381, w575911 w345179 han han hγ (ε • w154094 ℂ γ)
        (fun y hy => by rw [hl y hy, Matrix.smul_mul]) w573381, hl v w573381, Matrix.smul_mul (a := ε) (w154094 ℂ γ), h1]
  have hL : ∀ v ∈ U.Ω, ∀ t : w612121 g → ℂ, fderiv ℂ x v (∑ p, t p • X p v) = t ᵥ* Ξ v := fun v w573381 t => by
    funext k
    rw [hx v w573381]
    simp only [map_sum, map_smul, smul_eq_mul, vecMul, dotProduct, Ξ, of_apply]
  let W : Set (w541248 g) := {v | v ∈ U.Ω ∧ (Ξ v).det ≠ 0 ∧ (G v).det ≠ 0}
  have w909655 : IsOpen W := isOpen_iff_mem_nhds.2 fun v w573381 =>
    Filter.Eventually.and (U.isOpen.mem_nhds w573381.1)
      (((hM.w464246 _ w943557.det v w573381.1).continuousAt.eventually_ne w573381.2.1).and
        ((hM.w464246 _ hG.det v w573381.1).continuousAt.eventually_ne w573381.2.2))
  have hsur : ∀ v ∈ W, ∀ y, fderiv ℂ x v (∑ p, (y ᵥ* (Ξ v)⁻¹) p • X p v) = y := fun v w573381 y => by
    rw [hL v w573381.1, vecMul_vecMul, nonsing_inv_mul _ w573381.2.1.isUnit, vecMul_one]
  have hinj : ∀ v ∈ W, Function.Injective (fderiv ℂ x v) := fun v w573381 =>
    (LinearMap.injective_iff_surjective (f := (fderiv ℂ x v).toLinearMap)).2 fun y => ⟨_, hsur v w573381 y⟩
  have w070265 : ∀ v ∈ W, (N v).det ≠ 0 := fun v w573381 => by
    simp only [N, det_mul, det_transpose]
    exact mul_ne_zero (mul_ne_zero w573381.2.2 (isUnit_det_J (Fin g) ℂ).ne_zero) w573381.2.2
  obtain ⟨-, w920755, w633072, hiv, -⟩ := n0 _ _ W x
  let 𝓐 : Subalgebra ℂ (w541248 g → ℂ) :=
    { carrier := {φ | AnalyticOnNhd ℂ φ W ∧ w073487 W x φ}
      mul_mem' := fun h h' => ⟨h.1.mul h'.1, (w633072 _ _ h.2 h'.2).2⟩
      add_mem' := fun h h' => ⟨h.1.add h'.1, (w633072 _ _ h.2 h'.2).1⟩
      algebraMap_mem' := fun c => ⟨analyticOnNhd_const, by
        show w073487 W x fun _ => c
        simpa using w920755 (MvPolynomial.C c)⟩ }
  have hA : ∀ {n : Type} {F : w541248 g → Matrix n n ℂ}, w087111 𝓜 F →
      (∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, F (w177209 γ v) = F v) → w087111 𝓐 F := fun h h' i j =>
    ⟨(hM.w464246 _ (h i j)).mono fun _ w573381 => w573381.1,
      (hM.alg _ (h i j) fun γ hγ v w573381 => by simp only [h' γ hγ v w573381]).mono fun _ w573381 => w573381.1⟩
  have hI : ∀ φ ∈ 𝓐, (∀ v ∈ W, φ v ≠ 0) → (fun v => (φ v)⁻¹) ∈ 𝓐 := fun φ h h0 =>
    ⟨fun v w573381 => (h.1 v w573381).inv (h0 v w573381), hiv φ h.2 h0⟩
  have w852789 := hA w943557 fun γ hγ v w573381 => (hinv γ hγ v w573381).1
  have w466947 := hA hN fun γ hγ v w573381 => (hinv γ hγ v w573381).2.1
  have hB : ∀ k, w087111 𝓐 fun v => ∑ p, (Ξ v)⁻¹ k p • ((N v)⁻¹ * Y p v) := fun k i j => by
    simp only [Matrix.sum_apply]
    exact w971496 _ fun p => ((w466947.v308409 (hI _ w466947.det w070265)).mul
      (hA (hY p) fun γ hγ v w573381 => (hinv γ hγ v w573381).2.2 p)).smul
        (w852789.v308409 (hI _ w852789.det fun v w573381 => w573381.2.1) k p) i j
  have w697356 : ∀ v, v ∈ W ↔ v ∈ U.Ω ∧ (Ξ v).det * (N v).det ≠ 0 := fun v =>
    ⟨fun w573381 => ⟨w573381.1, mul_ne_zero w573381.2.1 (w070265 v w573381)⟩, fun w573381 => ⟨w573381.1, left_ne_zero_of_mul w573381.2, fun h0 =>
      w573381.2 (by simp only [N, det_mul, h0, mul_zero])⟩⟩
  refine ⟨fun v => (Ξ v).det * (N v).det, 𝓜.mul_mem w943557.det hN.det,
    fun γ hγ v w573381 => by simp only [(hinv γ hγ v w573381).1, (hinv γ hγ v w573381).2.1],
    fun v1 hv1 hd w637900 hch => ((w697356 v1).1 ⟨hv1, fun h0 => ?_, (w167635 v1 hv1 hd w637900).2⟩).2, fun v1 hv1 hδ => ?_⟩
  · obtain ⟨t, ht, h1⟩ := exists_vecMul_eq_zero_iff.2 h0
    rw [← hL v1 hv1, ← map_zero (fderiv ℂ x v1)] at h1
    exact ht (funext (Fintype.linearIndependent_iff.1 (w167635 v1 hv1 hd w637900).1 t (hch h1)))
  refine ⟨⟨G, 1, f, W, fun k v => ∑ p, (Ξ v)⁻¹ k p • ((N v)⁻¹ * Y p v), han, fun γ hγ v w573381 => ?_, hF.flag, w909655,
    (w697356 v1).2 ⟨hv1, hδ⟩, fun _ w573381 => w573381.1, hinj, analyticOnNhd_const,
    fun v w573381 => ⟨one_ne_zero, w573381.2.2⟩, fun k i j => (hB k i j).1, fun v w573381 w => ?_,
    fun j => (hM.w846424 j).mono fun _ w573381 => w573381.1, fun k i j => (hB k i j).2⟩, rfl, rfl, Set.ext w697356, hG,
    fun γ hγ => ⟨fun v w573381 k => by
      simp only [(hinv γ hγ v w573381.1).1, (hinv γ hγ v w573381.1).2.1, (hinv γ hγ v w573381.1).2.2], hF.w163620 γ hγ⟩⟩
  · obtain ⟨ε, hε, hl⟩ := hF.w163620 γ hγ
    exact ⟨ε, fun h => by simp [h] at hε, hl v w573381⟩
  · simp only [Pi.one_apply, inv_one, one_smul]
    have h1 : G v * ((N v)⁻¹ * ((G v)ᵀ * Matrix.J (Fin g) ℂ)) = 1 :=
      mul_eq_one_comm.1 (by rw [Matrix.mul_assoc]; exact nonsing_inv_mul _ (w070265 v w573381).isUnit)
    have h2 : ∀ p, G v * ((N v)⁻¹ * Y p v) = w069117 ℂ G v (X p v) := fun p => by
      simp only [Y]
      rw [← Matrix.mul_assoc (N v)⁻¹, ← Matrix.mul_assoc (G v), h1, Matrix.one_mul]
    conv_lhs => rw [← hinj v w573381 (hsur v w573381 (fderiv ℂ x v w)), w256645]
    simp only [Finset.mul_sum, Finset.smul_sum, Matrix.mul_smul, h2, smul_smul, ← hx v w573381.1]
    rw [Finset.sum_comm]
    simp only [vecMul, dotProduct, Finset.sum_smul]


theorem w566689 : w681391 := by
  intro w711191 w958031 c1 w712515 w519286 f1 w207706 w816711 g m _ U P hP w512847
  set Z := MvPolynomial.zeroLocus ℂ P with w508491
  have w307406 : MvPolynomial.vanishingIdeal ℂ Z = P := MvPolynomial.IsPrime.vanishingIdeal_zeroLocus P
  have w713276 : Z.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h
    rw [h, MvPolynomial.vanishingIdeal_empty] at w307406
    exact hP.ne_top w307406.symm
  obtain ⟨s, hind, halg⟩ := (w711191 _ m Z id).1 w713276
  let e := s.equivFin.symm
  let i : Fin s.card → m := fun k => (e k).1
  have w105903 : w804539 Z fun z => z ∘ i := hind.v063066 e.injective
  have w067769 : ∀ j, w073487 Z (fun z => z ∘ i) fun z => z j := fun j =>
    w073487.w112018 e.symm.injective (by simpa [i] using halg j)
  choose R hR w221876 using w067769
  obtain ⟨Q, hQ⟩ := w958031 (Fin s.card) (m ⊕ Empty) (Sum.elim R Empty.elim) (by
    rintro (j | j)
    exacts [hR j, j.elim])
  have heq : ∀ z ∈ Z, ∀ j, w634623 (Q.P (.inl j)) (z ∘ i) (z j) = 0 := fun z hz j => by
    obtain ⟨n, hn, c, hc⟩ := hQ (.inl j)
    have h1 := congrArg (fun A => w634623 A (z ∘ i) (z j)) hc
    have h2 := w221876 j z hz
    simp only [w634623, Polynomial.map_pow, Polynomial.map_mul, Polynomial.eval_pow, Polynomial.eval_mul,
      Sum.elim_inl] at h1 h2 ⊢
    rw [h2, zero_mul] at h1
    exact pow_eq_zero_iff hn.ne' |>.1 h1
  have hdom := f1 m _ Z i ⟨fun j => Q.P (.inl j), Q.h, Q.ne, fun j => Q.lc _, fun j => Q.sep _⟩ w105903 heq
  rw [w307406] at hdom
  have w005232 : IsClosed Z := by
    have : Z = ⋂ p ∈ P, {x | MvPolynomial.eval x p = 0} := by
      ext x
      simp [w508491, MvPolynomial.mem_zeroLocus_iff, MvPolynomial.aeval_eq_eval]
    rw [this]
    exact isClosed_biInter fun p _ => isClosed_eq (MvPolynomial.continuous_eval p) continuous_const
  obtain ⟨w579066, σ, hσ, w000881⟩ := w207706 g m _ U Q Z i w005232 w512847 heq hdom
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hσ.eventually_analyticAt.and w000881.eventually_nhds)
  have w800729 : ∀ w ∈ ball w579066 r, (w, σ w) ∈ w364208 U Q := fun w hw =>
    ⟨σ, (hball w hw).1, rfl, (hball w hw).2.mono fun _ h => h.1⟩
  have h0 := mem_ball_self (x := w579066) hr
  obtain ⟨Γ, hΓ, hcov⟩ := w712515 g _ _ Q.h _ U.Γ (c1 g m _ _ U Q) (w579066, σ w579066) (w800729 _ h0)
  have hgr : ∀ᶠ w in 𝓝 w579066, (w, σ w) ∈ connectedComponentIn (w364208 U Q) (w579066, σ w579066) := by
    have hc : IsPreconnected ((fun w => (w, σ w)) '' ball w579066 r) := (convex_ball w579066 r).isPreconnected.image _
      (fun w hw => (continuousAt_id.prodMk (hball w hw).1.continuousAt).continuousWithinAt)
    have := hc.subset_connectedComponentIn (x := (w579066, σ w579066)) ⟨_, h0, rfl⟩
      (by rintro _ ⟨w, hw, rfl⟩; exact w800729 w hw)
    exact Filter.mem_of_superset (ball_mem_nhds _ hr) fun w hw => this ⟨w, hw, rfl⟩
  have w976298 : ∀ p ∈ connectedComponentIn (w364208 U Q) (w579066, σ w579066), p.2.1 ∈ U.Ω := fun p hp => by
    obtain ⟨s, -, h2, h3⟩ := connectedComponentIn_subset _ _ hp
    have := h3.self_of_nhds.2.1
    rwa [h2] at this
  have hconn := isConnected_connectedComponentIn_iff.2 (w800729 _ h0)
  have hx : ∀ p ∈ connectedComponentIn (w364208 U Q) (w579066, σ w579066), ∀ j,
      AnalyticAt ℂ (fun q : w052118 g (Fin s.card) Empty => U.x q.2.1 j) p := fun p hp =>
    analyticAt_pi_iff.1 (AnalyticAt.comp (f := fun q : w052118 g (Fin s.card) Empty => q.2.1) (U.w464246 _ (w976298 p hp))
      (analyticAt_fst.comp analyticAt_snd))
  have hS : ∀ p ∈ connectedComponentIn (w364208 U Q) (w579066, σ w579066),
      p.2.1 ∈ U.Ω ∧ U.x p.2.1 ∈ Z ∧ U.x p.2.1 ∘ i = p.1 := fun p hp => by
    refine ⟨w976298 p hp, fun f hf => ?_, funext fun k => sub_eq_zero.1 ?_⟩
    · exact w519286 g _ _ _ _ Γ hcov hconn.isPreconnected (fun q => MvPolynomial.aeval (U.x q.2.1) f)
        (fun q hq => (AnalyticAt.aeval_mvPolynomial (hx q hq) f).restrictScalars)
        ⟨w579066, σ, hσ.continuousAt, (hgr.and w000881).mono fun w hw => ⟨hw.1, hw.2.2.1 f hf⟩⟩ p hp
    · exact w519286 g _ _ _ _ Γ hcov hconn.isPreconnected (fun q => U.x q.2.1 (i k) - q.1 k)
        (fun q hq => ((hx q hq _).sub (analyticAt_pi_iff.1 analyticAt_fst k)).restrictScalars)
        ⟨w579066, σ, hσ.continuousAt, (hgr.and w000881).mono fun w hw =>
          ⟨hw.1, sub_eq_zero.2 (congrFun hw.2.2.2 k)⟩⟩ p hp
  exact ⟨_, i, Q, _, Γ, hΓ, hcov, hconn, fun p hp => ⟨by
      obtain ⟨s, -, h2, h3⟩ := connectedComponentIn_subset _ _ hp
      exact h2 ▸ h3.self_of_nhds, (hS p hp).2⟩,
    w816711 g m U _ P i Q.h _ Γ hP w105903 (fun j => ⟨R j, hR j, w221876 j⟩) hΓ hcov hconn.nonempty hS⟩


end w228282.w468798
