import Mathlib
import P.M92900
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w810138.w468798
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ} {m : Type} [Fintype m] {U : w369767 g m} {f : w612121 g → m} {𝓜 : Subalgebra ℂ (w541248 g → ℂ)}

theorem w833607.field (h : w833607 U f 𝓜) {X : w541248 g → w541248 g} (hX : ∀ q, (fun v => X v q) ∈ 𝓜) {φ : w541248 g → ℂ}
    (hφ : φ ∈ 𝓜) : (fun v => fderiv ℂ φ v (X v)) ∈ 𝓜 := by
  have : (fun v => fderiv ℂ φ v (X v)) = fun v => ∑ q, X v q * fderiv ℂ φ v (Pi.single q 1) := by
    funext v
    conv_lhs => rw [pi_eq_sum_univ' (X v)]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [this]
  exact w971496 _ fun q => 𝓜.mul_mem (hX q) (h.w107538 φ hφ _)

theorem w575911 (w345179 : w490032) {k l n : Type} [Fintype k] {F : w541248 g → Matrix k n ℂ} {F' : w541248 g → Matrix l n ℂ}
    (hF : w906474 ℂ F U.Ω) (hF' : w906474 ℂ F' U.Ω) {γ : w467740 g} (hγ : γ ∈ U.Γ) (A : Matrix l k ℂ)
    (h : ∀ v ∈ U.Ω, F' (w177209 γ v) = A * F v) {v : w541248 g} (w573381 : v ∈ U.Ω) (z : w541248 g) :
    w069117 ℂ F' (w177209 γ v) (fderiv ℂ (w177209 γ) v z) = A * w069117 ℂ F v z := by
  rw [← w716633 (fun i j => (hF' i j _ (U.w050415 γ hγ v w573381).1).differentiableAt)
    ((w345179 g v).2 γ (U.w795163 γ hγ v w573381)).1.differentiableAt,
    w741565 (Filter.mem_of_superset (U.isOpen.mem_nhds w573381) h), w650030 _ fun i j => hF i j v w573381]

theorem w950680 : w196486 := by
  intro _ _ w345179 w976346 g m _ U f 𝓜 hM v1 hv1 W ι n hn hW hι hd w637900 w451795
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
  have hφ : ι v1 * (W v1).det ^ (n + 1) ≠ 0 := mul_ne_zero w637900 (pow_ne_zero _ hd)
  have hd' : (W' v1).det ≠ 0 := fun h0 => by
    have := congrArg det (w012486 v1)
    rw [det_mul, h0, zero_mul, det_smul, det_one, mul_one] at this
    exact pow_ne_zero _ hφ this.symm
  refine ⟨X, fun v => fromCols (of fun i a => w069117 ℂ w101355 v (X ⟨(a, a), le_rfl⟩ v) i a) (w101355 v), hX, ?_, hinv,
    fun γ hγ => ?_, fun v _ => rfl, ?_, ?_⟩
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
    rw [hG, det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_smul, det_transpose, det_one]
    exact mul_ne_zero (by simp) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hφ) hd') hd)

theorem w073487.mono {E d : Type} {D D' : Set E} {a : E → d → ℂ} {φ : E → ℂ} (h : w073487 D a φ) (hD : D' ⊆ D) :
    w073487 D' a φ := h.imp fun _ hP => ⟨hP.1, fun w hw => hP.2 w (hD hw)⟩

theorem w120722 : w975420 := by
  intro _ w345179 n0 g m _ U f 𝓜 hM v1 hv1 hch X G hF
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
  refine ⟨⟨G, 1, f, W, fun k v => ∑ p, (Ξ v)⁻¹ k p • ((N v)⁻¹ * Y p v), han, fun γ hγ v w573381 => ?_, hF.flag, w909655,
    ⟨hv1, fun h0 => ?_, hF.det⟩, fun _ w573381 => w573381.1, hinj, analyticOnNhd_const,
    fun v w573381 => ⟨one_ne_zero, w573381.2.2⟩, fun k i j => (hB k i j).1, fun v w573381 w => ?_,
    fun j => (hM.w846424 j).mono fun _ w573381 => w573381.1, fun k i j => (hB k i j).2⟩, rfl, rfl, rfl⟩
  · obtain ⟨ε, hε, hl⟩ := hF.w163620 γ hγ
    exact ⟨ε, fun h => by simp [h] at hε, hl v w573381⟩
  · obtain ⟨t, ht, h1⟩ := exists_vecMul_eq_zero_iff.2 h0
    rw [← hL v1 hv1, ← map_zero (fderiv ℂ x v1)] at h1
    exact ht (funext (Fintype.linearIndependent_iff.1 hF.ind t (hch h1)))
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

end w810138.w468798
