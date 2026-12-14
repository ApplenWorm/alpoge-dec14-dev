import P.M60607
import P.M86570

namespace w595962.v240081.w024326

open w242173.K w123946 Matrix w544855

variable {g k m q q' : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : w544855 g k Γ} {σ : Γ}
  {ψ ψ' : Fin m → V (Fin g) → ℂ} {f : (Fin g → ℂ) → Fin m → ℂ} {Λ : AddSubgroup (Fin g → ℂ)}
  {D C : Matrix (Fin m) (Fin m) ℂ} {ι : Type} [Fintype ι] {Φ Φ' : ι → V (Fin g) → ℂ}

theorem w839084 (X : w544855 g k Γ) (z : Fin g → ℂ) : ∃ x, w443008 X.Ω x = z := by
  obtain ⟨R, hR⟩ := X.w499241.w867373
  exact ⟨R.symm z, by rw [← hR]; exact R.apply_symm_apply z⟩

theorem w129767 (X : w544855 g k Γ) (x y : V (Fin g)) : w443008 X.Ω (x - y) = w443008 X.Ω x - w443008 X.Ω y := by
  obtain ⟨R, hR⟩ := X.w499241.w867373
  rw [← hR, map_sub]

theorem w163904 (hκ : ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ (ψ · a) = κ • f (w443008 X.Ω a))
    (hD : ∀ x, (ψ' · x) = D *ᵥ (ψ · x)) (hC : ∀ x, (ψ · x) = C *ᵥ (ψ' · x)) (z : Fin g → ℂ) :
    C *ᵥ (D *ᵥ f z) = f z := by
  obtain ⟨x, rfl⟩ := w839084 X z
  obtain ⟨κ, w568087, e⟩ := hκ x
  have := hC x
  rw [hD, e, mulVec_smul, mulVec_smul] at this
  exact (smul_right_injective _ w568087 this).symm

theorem w503821 (q : ℕ) {l : w811617 (Fin g)} (hl : l ∈ X.lattice) (x : V (Fin g)) :
    ∃ e : ℂ, e ≠ 0 ∧ ∀ F, w463289 X.Ω X.lattice q F → F (x + v382633 l) = e * F x := by
  refine ⟨(ex ((q : ℝ) * sym (v382633 l) x))⁻¹, inv_ne_zero (w384488 _), fun F h => ?_⟩
  have := congrFun (h.2 l hl) x
  rw [v159054] at this
  rw [← this, ← mul_assoc, inv_mul_cancel₀ (w384488 _), one_mul]

omit [Fintype ι] in
theorem w407750 (hψ' : ∀ j, w463289 X.Ω X.lattice q (ψ' j))
    (w488929 : ∀ j, w276763 σ.1 (X.action σ) (ψ j) (ψ' j)) (w763155 : ∀ i, w463289 X.Ω X.lattice q' (Φ' i))
    (w897715 : ∀ i, w276763 σ.1 (X.action σ) (Φ i) (Φ' i)) (a : w811617 (Fin g)) :
    ∃ a', (∀ j, σ.1 (ψ j (v382633 a)) = ψ' j (v382633 a')) ∧ ∀ i, σ.1 (Φ i (v382633 a)) = Φ' i (v382633 a') := by
  obtain ⟨n, n₀, ha⟩ := X.w385762 a
  obtain ⟨a', h⟩ := X.w292467 σ (n := 2 * n) (by positivity) a
  exact ⟨a', fun j => w134051 (hψ' j) (w488929 j) n₀ ha h, fun i => w134051 (w763155 i) (w897715 i) n₀ ha h⟩

omit [Fintype ι] in
theorem v403105 (hκ : ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ (ψ · a) = κ • f (w443008 X.Ω a))
    (hD : ∀ x, (ψ' · x) = D *ᵥ (ψ · x)) {φ : ι → (Fin g → ℂ) → ℂ}
    (w607904 : ∀ i a, Φ' i a = ex (((q' : ℝ) : ℂ) * (w040329 a.1 ⬝ᵥ w443008 X.Ω a)) * φ i (w443008 X.Ω a)) (x : V (Fin g)) :
    ∃ s : ℂ, s ≠ 0 ∧ (fun p : Fin m × ι => ψ' p.1 x * Φ' p.2 x) =
      s • fun p => (D *ᵥ f (w443008 X.Ω x)) p.1 * φ p.2 (w443008 X.Ω x) := by
  obtain ⟨κ, w568087, e⟩ := hκ x
  refine ⟨κ * ex (((q' : ℝ) : ℂ) * (w040329 x.1 ⬝ᵥ w443008 X.Ω x)), mul_ne_zero w568087 (w384488 _), funext fun p => ?_⟩
  have h₁ : ψ' p.1 x = κ * (D *ᵥ f (w443008 X.Ω x)) p.1 := by
    have := congrFun (hD x) p.1
    rw [e, mulVec_smul] at this
    exact this
  rw [Pi.smul_apply, h₁, w607904, smul_eq_mul]
  ring

theorem v439092 (E : w100347 f Λ) (hΛ : ∀ a, w443008 X.Ω a ∈ Λ ↔ a ∈ X.v610481)
    (hκ : ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ (ψ · a) = κ • f (w443008 X.Ω a))
    (hD : ∀ x, (ψ' · x) = D *ᵥ (ψ · x)) (hC : ∀ x, (ψ · x) = C *ᵥ (ψ' · x))
    (hψ' : ∀ j, w463289 X.Ω X.lattice q (ψ' j)) (w763155 : ∀ i, w463289 X.Ω X.lattice q' (Φ' i))
    (ne' : ∀ x, ∃ i, Φ' i x ≠ 0) {φ : ι → (Fin g → ℂ) → ℂ} (hφ : ∀ i, Differentiable ℂ (φ i))
    (w607904 : ∀ i a, Φ' i a = ex (((q' : ℝ) : ℂ) * (w040329 a.1 ⬝ᵥ w443008 X.Ω a)) * φ i (w443008 X.Ω a)) :
    Cone Set.univ fun z (p : Fin m × ι) => (D *ᵥ f z) p.1 * φ p.2 z := by
  obtain ⟨R, hR⟩ := X.w499241.w867373
  have w044465 (z : Fin g → ℂ) : w443008 X.Ω (R.symm z) = z := by rw [← hR]; exact R.apply_symm_apply z
  have w359147 := w163904 hκ hD hC
  let w407988 : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ) := LinearMap.toContinuousLinearMap D.mulVecLin
  let w056596 : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ) := LinearMap.toContinuousLinearMap C.mulVecLin
  have w296422 (v) : w407988 v = D *ᵥ v := by simp [w407988]
  have w874950 (v) : w056596 v = C *ᵥ v := by simp [w056596]
  have w792998 (u) : HasFDerivAt (fun z => D *ᵥ f z) (w407988.comp (fderiv ℂ f u)) u := by
    have := w407988.hasFDerivAt.comp u (E.differentiable u).hasFDerivAt
    simpa only [Function.comp_def, w296422] using this
  have w396564 : Differentiable ℂ fun z => D *ᵥ f z := fun u => (w792998 u).differentiableAt
  have w506766 : Differentiable ℂ fun z (p : Fin m × ι) => (D *ᵥ f z) p.1 * φ p.2 z :=
    differentiable_pi.2 fun p => (differentiable_pi.1 w396564 p.1).mul (hφ p.2)
  have w008234 (z) : D *ᵥ f z ≠ 0 := fun o => E.ne_zero z (by rw [← w359147 z, o, mulVec_zero])
  have φ₀ (z) : ∃ i, φ i z ≠ 0 := by
    obtain ⟨i, hi⟩ := ne' (R.symm z)
    refine ⟨i, fun o => hi ?_⟩
    rw [w607904, w044465, o, mul_zero]
  refine ⟨isOpen_univ, isPreconnected_univ, w605986 isOpen_univ w506766.differentiableOn,
    fun z _ o => ?_, ?_, fun u _ t c ht => ?_⟩
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 (w008234 z)
    obtain ⟨i, hi⟩ := φ₀ z
    exact mul_ne_zero hj hi (congrFun o (j, i))
  · obtain ⟨K, hK, cover⟩ := E.compact
    refine ⟨K, hK, Set.subset_univ _, fun z _ => ?_⟩
    obtain ⟨w, hw, hzw⟩ := cover z
    have mem : R.symm z - R.symm w ∈ X.v610481 := (hΛ _).1 (by rwa [w129767, w044465, w044465])
    obtain ⟨l, hl, el⟩ := w544855.w030019.1 mem
    have w337609 : R.symm z = R.symm w + v382633 l := by rw [el]; abel
    obtain ⟨e₁, -, h₁⟩ := w503821 q hl (R.symm w)
    obtain ⟨e₂, -, h₂⟩ := w503821 q' hl (R.symm w)
    obtain ⟨s, s₀, hs⟩ := v403105 hκ hD w607904 (R.symm z)
    obtain ⟨t, -, ht⟩ := v403105 hκ hD w607904 (R.symm w)
    rw [w044465] at hs ht
    refine ⟨w, hw, s⁻¹ * (e₁ * e₂) * t, funext fun p => ?_⟩
    have a₁ := congrFun hs p
    have a₂ := congrFun ht p
    simp only [Pi.smul_apply, smul_eq_mul] at a₁ a₂ ⊢
    rw [w337609, h₁ _ (hψ' _), h₂ _ (w763155 _)] at a₁
    have a₃ : (D *ᵥ f z) p.1 * φ p.2 z = s⁻¹ * (e₁ * ψ' p.1 (R.symm w) * (e₂ * Φ' p.2 (R.symm w))) := by
      rw [a₁, inv_mul_cancel_left₀ s₀]
    rw [a₃]
    linear_combination (s⁻¹ * e₁ * e₂) * a₂
  · obtain ⟨i₀, hi₀⟩ := φ₀ u
    have d₁ : HasFDerivAt (fun z (p : Fin m × ι) => (D *ᵥ f z) p.1 * φ p.2 z) (fderiv ℂ _ u) u :=
      (w506766 u).hasFDerivAt
    have key (j) : (D *ᵥ fderiv ℂ f u t) j * φ i₀ u + (D *ᵥ f u) j * fderiv ℂ (φ i₀) u t =
        c * ((D *ᵥ f u) j * φ i₀ u) := by
      have a := hasFDerivAt_pi'.1 d₁ (j, i₀)
      have b := ((ContinuousLinearMap.proj j).hasFDerivAt.comp u (w792998 u)).mul ((hφ i₀) u).hasFDerivAt
      have := congrArg (· t) (a.unique b)
      have h := congrFun ht (j, i₀)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, _root_.add_apply,
        _root_.smul_apply, smul_eq_mul, w296422, Function.comp_apply] at this
      simp only [Pi.smul_apply, smul_eq_mul] at h
      rw [this] at h
      linear_combination h
    have e : D *ᵥ fderiv ℂ f u t = ((c * φ i₀ u - fderiv ℂ (φ i₀) u t) / φ i₀ u) • D *ᵥ f u := by
      funext j
      have := key j
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination this
    have d₂ : HasFDerivAt f (w056596.comp (w407988.comp (fderiv ℂ f u))) u := by
      have := w056596.hasFDerivAt.comp u (w792998 u)
      simpa only [Function.comp_def, w874950, w359147] using this
    refine E.w808836 u t ((c * φ i₀ u - fderiv ℂ (φ i₀) u t) / φ i₀ u) ?_
    rw [(E.differentiable u).hasFDerivAt.unique d₂]
    simp only [ContinuousLinearMap.comp_apply, w874950, w296422, e, mulVec_smul, w359147]

theorem v950857 (E : w100347 f Λ) (hΛ : ∀ a, w443008 X.Ω a ∈ Λ ↔ a ∈ X.v610481)
    (hκ : ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ (ψ · a) = κ • f (w443008 X.Ω a))
    (hD : ∀ x, (ψ' · x) = D *ᵥ (ψ · x)) (hC : ∀ x, (ψ · x) = C *ᵥ (ψ' · x))
    (hψ : ∀ j, w463289 X.Ω X.lattice q (ψ j)) (hψ' : ∀ j, w463289 X.Ω X.lattice q (ψ' j))
    (w488929 : ∀ j, w276763 σ.1 (X.action σ) (ψ j) (ψ' j))
    (hΦ : ∀ i, w463289 X.Ω X.lattice q' (Φ i)) (w763155 : ∀ i, w463289 X.Ω X.lattice q' (Φ' i))
    (w897715 : ∀ i, w276763 σ.1 (X.action σ) (Φ i) (Φ' i)) (ne' : ∀ x, ∃ i, Φ' i x ≠ 0) (a : V (Fin g)) :
    ∃ u c, ∀ j i, σ.1 (ψ j a * Φ i a) = c * (ψ' j u * Φ' i u) := by
  choose φ hφ w607904 using fun i => (w763155 i).1
  have K := v439092 E hΛ hκ hD hC hψ' w763155 ne' hφ w607904
  by_cases v₀ : (fun p : Fin m × ι => σ.1 (ψ p.1 a * Φ p.2 a)) = 0
  · exact ⟨0, 0, fun j i => by simpa using congrFun v₀ (j, i)⟩
  obtain ⟨z, -, c, hc⟩ := K.w407061 v₀ fun P hP => by
    let H : V (Fin g) → ℂ := fun x =>
      MvPolynomial.eval (fun p : Fin m × ι => ψ p.1 x * Φ p.2 x) (P.map (σ.1.symm : ℂ →+* ℂ))
    have key (x) : σ.1 (H x) = MvPolynomial.eval (fun p : Fin m × ι => σ.1 (ψ p.1 x * Φ p.2 x)) P := by
      have e : (σ.1 : ℂ →+* ℂ).comp (σ.1.symm : ℂ →+* ℂ) = RingHom.id ℂ := by ext; simp
      have := MvPolynomial.hom_eval₂ P (σ.1.symm : ℂ →+* ℂ) (σ.1 : ℂ →+* ℂ)
        (fun p : Fin m × ι => ψ p.1 x * Φ p.2 x)
      rw [e] at this
      simpa [H, MvPolynomial.eval_map] using this
    have Hc : Continuous H := (MvPolynomial.continuous_eval _).comp
      (continuous_pi fun p => (hψ p.1).1.v887515.mul (hΦ p.2).1.v887515)
    have H₀ : H = 0 := Hc.ext_on w602049 continuous_zero fun x hx => (w840024 hx).elim fun b e => by
      rw [← e]
      obtain ⟨b', h₁, h₂⟩ := w407750 hψ' w488929 w763155 w897715 b
      obtain ⟨s, -, hs⟩ := v403105 hκ hD w607904 (v382633 b')
      refine σ.1.injective ?_
      rw [key, Pi.zero_apply, map_zero]
      have : (fun p : Fin m × ι => σ.1 (ψ p.1 (v382633 b) * Φ p.2 (v382633 b))) =
          s • fun p => (D *ᵥ f (w443008 X.Ω (v382633 b'))) p.1 * φ p.2 (w443008 X.Ω (v382633 b')) := by
        rw [← hs]
        funext p
        rw [map_mul, h₁, h₂]
      rw [this]
      exact hP _ trivial s
    have := key a
    rw [H₀, Pi.zero_apply, map_zero] at this
    exact this.symm
  obtain ⟨u, rfl⟩ := w839084 X z
  obtain ⟨s, s₀, hs⟩ := v403105 hκ hD w607904 u
  refine ⟨u, c * s⁻¹, fun j i => ?_⟩
  have e₁ := congrFun hc (j, i)
  have e₂ := congrFun hs (j, i)
  simp only [Pi.smul_apply, smul_eq_mul] at e₁ e₂
  rw [e₁, e₂]
  field_simp

theorem w290939 (E : w100347 f Λ) (hΛ : ∀ a, w443008 X.Ω a ∈ Λ ↔ a ∈ X.v610481)
    (hκ : ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ (ψ · a) = κ • f (w443008 X.Ω a))
    (hD : ∀ x, (ψ' · x) = D *ᵥ (ψ · x)) (hC : ∀ x, (ψ · x) = C *ᵥ (ψ' · x)) {u u' : V (Fin g)} {c c' : ℂ}
    (c₀ : c ≠ 0) (h : c • (ψ' · u) = c' • (ψ' · u')) : u - u' ∈ X.v610481 := by
  obtain ⟨κ, w568087, e⟩ := hκ u
  obtain ⟨κ', -, e'⟩ := hκ u'
  have := congrArg (C *ᵥ ·) h
  simp only [hD, e, e', mulVec_smul, w163904 hκ hD hC] at this
  rw [smul_smul, smul_smul] at this
  refine (hΛ _).1 ?_
  rw [w129767]
  refine (E.fibre _ _).1 ⟨(c * κ)⁻¹ * (c' * κ'), ?_⟩
  rw [mul_smul, ← this, ← mul_smul, inv_mul_cancel₀ (mul_ne_zero c₀ w568087), one_smul]

end w595962.v240081.w024326
