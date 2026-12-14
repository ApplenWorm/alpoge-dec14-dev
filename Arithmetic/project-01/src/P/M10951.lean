import P.M52004
import P.M06476
import P.M82723
import P.M73764
import P.M12673

namespace w892023

open w217432 w123946 w242173.K Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : w870640} [NumberField M] {E : ℚ → w340002} {θ : w811617 n → w340002}
  {Φ : v419327 M →* AddMonoid.End (w811617 n ⧸ w829584 n)} {e : w340002 →+* ℂ} {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (w811617 n)} {R : Finset (w811617 n)} {F : V n → ℂ}
section
open Complex

theorem w488116 (h : w421579 Ω) : ∃ J : V n → V n, (∀ a, w443008 Ω (J a) = Complex.I • w443008 Ω a) ∧
    (∀ a b, sym (J a) (J b) = sym a b ∧ sym (J a) b = sym (J b) a) ∧
      ∀ a ≠ 0, 0 < sym (J a) a := by
  obtain ⟨E, hE⟩ := h.w867373
  choose J w513829 using fun a => E.surjective (Complex.I • w443008 Ω a)
  rw [hE] at w513829
  have d := w080561 h.1
  have im : ∀ a b : V n, (w040329 a.1 ⬝ᵥ w443008 Ω b).im = a.1 ⬝ᵥ Ω.map im *ᵥ b.1 := fun a b => by
    rw [w581028, ← w892125]
    simp [w443008, w040329]
  refine ⟨J, w513829, fun a b => ?_, fun a ha => ?_⟩
  · have e₁ := d (J a) (J b)
    have e₂ := d (J a) b
    have e₃ := d (J b) a
    simp only [w513829, dotProduct_smul, smul_eq_mul] at e₁ e₂ e₃
    have : (sym (J a) (J b) : ℂ) = sym a b + Complex.I * (sym (J a) b - sym (J b) a) := by
      linear_combination -e₁ + Complex.I * e₂ - Complex.I * e₃ + d a b +
        (w040329 b.1 ⬝ᵥ w443008 Ω a - w040329 a.1 ⬝ᵥ w443008 Ω b) * I_mul_I
    exact ⟨by simpa using congrArg Complex.re this, by simpa [sub_eq_zero] using (congrArg Complex.im this).symm⟩
  · have e₁ := congrArg Complex.re (d (J a) a)
    have e₂ := im (J a) (J a)
    simp only [w513829, dotProduct_smul, smul_eq_mul, add_re, I_mul_re, I_mul_im, ofReal_re, im] at e₁ e₂
    have p := fun x => h.2.posSemidef.dotProduct_mulVec_nonneg x
    simp only [star_trivial] at p
    refine (add_nonneg (p a.1) (p (J a).1)).lt_of_ne' (fun q => ha ?_) |>.trans_eq (by linarith)
    have z : ∀ x : n → ℝ, x ⬝ᵥ Ω.map Complex.im *ᵥ x = 0 → x = 0 := fun x e => by_contra fun n =>
      (h.2.dotProduct_mulVec_pos n).ne' e
    have a1 := z a.1 (by linarith [p a.1, p (J a).1])
    have a2 := z (J a).1 (by linarith [p a.1, p (J a).1])
    refine Prod.ext a1 (funext fun i => ?_)
    have := (congrArg (fun v => (v i).im) (w513829 a)).symm
    simpa [w443008, a1, a2, w040329, mulVec, dotProduct] using this

variable (Ω) in
noncomputable def w500374 (T : V n → V n) : Matrix n n ℂ :=
  (Matrix.of fun j => w443008 Ω (T (Pi.single j 1, 0)))ᵀ

variable (Ω) in
noncomputable def w722225 (T : V n → V n) : Matrix n n ℂ :=
  (Matrix.of fun j => w443008 Ω (T (0, Pi.single j 1)))ᵀ

omit [DecidableEq n] in
theorem w693915 {T : V n →ₗ[ℝ] V n} (hs : ∀ a b, sym (T a) (T b) = sym a b) :
    Function.Bijective T := by
  have : Function.Injective T := (injective_iff_map_eq_zero T).2 fun a ha => by
    have e := hs a (-a.2, a.1)
    rw [ha] at e
    simp only [sym, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, dotProduct_neg, sub_neg_eq_add,
      sub_zero] at e
    have h₁ : 0 ≤ a.1 ⬝ᵥ a.1 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have h₂ : 0 ≤ a.2 ⬝ᵥ a.2 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    exact Prod.ext (dotProduct_self_eq_zero.1 (by linarith)) (dotProduct_self_eq_zero.1 (by linarith))
  exact ⟨this, LinearMap.injective_iff_surjective.1 this⟩

theorem w442675 (h : w421579 Ω) {T₀ : V n →ₗ[ℝ] V n} (k : ∀ a b, sym (T₀ a) (T₀ b) = sym a b) :
    (w722225 Ω T₀).det ≠ 0 ∧ w421579 ((w722225 Ω T₀)⁻¹ * w500374 Ω T₀) ∧
      ∀ a, w443008 Ω (T₀ a) = w722225 Ω T₀ *ᵥ w443008 ((w722225 Ω T₀)⁻¹ * w500374 Ω T₀) a := by
  obtain ⟨T, rfl⟩ : ∃ T : V n ≃ₗ[ℝ] V n, T₀ = T := ⟨.ofBijective T₀ (w693915 k), rfl⟩
  replace k : ∀ a b, sym (T a) (T b) = sym a b := k
  obtain ⟨J, w630743, w367541, w030712⟩ := w488116 h
  obtain ⟨E, hE⟩ := h.w867373
  let φ := T.trans E.toLinearEquiv
  have w953518 : ∀ a, φ a = w443008 Ω (T a) := fun a => congrFun hE _
  let K := fun a => T.symm (J (T a))
  have φK : ∀ a, φ (K a) = Complex.I • φ a := fun a => by rw [w953518, w953518, T.apply_symm_apply, w630743]
  have k' : ∀ a b, sym (T.symm a) b = sym a (T b) := fun a b => by
    rw [← k, T.apply_symm_apply]
  have w475049 : ∀ a b, sym (K a) (K b) = sym a b ∧ sym (K a) b = sym (K b) a := fun a b =>
    ⟨by rw [k', T.apply_symm_apply, (w367541 _ _).1, k], by rw [k', k', (w367541 _ _).2]⟩
  have w303567 : ∀ a ≠ 0, 0 < sym (K a) a := fun a ha => k' _ _ ▸ w030712 _ (by simpa using ha)
  have e : ∀ a : V n, φ a = w500374 Ω T.toLinearMap *ᵥ w040329 a.1 + w722225 Ω T.toLinearMap *ᵥ w040329 a.2 :=
    fun a => by
      conv_lhs => rw [show a = ∑ i, a.1 i • (Pi.single i 1, 0) + ∑ i, a.2 i • (0, Pi.single i 1) by
        ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]]
      simp only [map_add, map_sum, map_smul]
      simp only [w953518]
      ext i
      simp [w500374, w722225, mulVec, dotProduct, w040329, mul_comm]
  generalize w500374 Ω T.toLinearMap = A, w722225 Ω T.toLinearMap = N at e ⊢
  have c0 : w040329 (0 : n → ℝ) = 0 := w047628.w279812
  have u : IsUnit N := mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero N.mulVecLin).2
    fun v q => by
      have s : v = w040329 (fun i => (v i).re) + Complex.I • w040329 fun i => (v i).im := by
        ext i
        simp [w040329, mul_comm Complex.I]
      generalize (fun i => (v i).re) = x, (fun i => (v i).im) = y at s
      subst s
      have z : (0, x) + K (0, y) = 0 := φ.map_eq_zero_iff.1 (by
        rw [map_add, φK, e, e]
        simpa [c0, mulVec_add, mulVec_smul] using q)
      have w253539 : ((0, y) : V n) = 0 := by_contra fun m => (w303567 _ m).ne' (by
        rw [eq_neg_of_add_eq_zero_right z]
        simp [sym])
      obtain rfl : y = 0 := congrArg Prod.snd w253539
      simp only [mulVecLin_apply, c0, smul_zero, add_zero] at q ⊢
      have : φ (0, x) = 0 := by rw [e, c0, mulVec_zero, zero_add, q]
      rw [show x = 0 from congrArg Prod.snd (φ.map_eq_zero_iff.1 this), c0])
  have u' := (isUnit_iff_isUnit_det _).1 u
  have p : ∀ a, N *ᵥ w443008 (N⁻¹ * A) a = φ a := fun a => by
    rw [w443008, mulVec_add, mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ u', e]
  generalize N⁻¹ * A = W at p
  have w : ∀ x, K (0, W.map im *ᵥ x) = (x, -(W.map Complex.re *ᵥ x)) := fun x =>
    φ.injective (by
      rw [φK, ← p, ← p, ← mulVec_smul]
      congr 1
      ext i
      apply Complex.ext <;> simp [w443008, w040329, mulVec, dotProduct])
  have s1 : ∀ i j, (W i j).re = (W j i).re ∧ (W i j).im = (W j i).im := fun i j => by
    have := w475049 (0, W.map im *ᵥ Pi.single i 1) (0, W.map im *ᵥ Pi.single j 1)
    simp only [w] at this
    simpa [sym, sub_eq_zero, neg_add_eq_zero] using this
  refine ⟨u'.ne_zero, ⟨Matrix.ext fun i j => Complex.ext (s1 j i).1 (s1 j i).2,
    .of_dotProduct_mulVec_pos (Matrix.ext fun i j => by simpa using (s1 j i).2) fun x hx => ?_⟩,
    fun a => (w953518 a).symm.trans (p a).symm⟩
  have := w303567 (0, W.map im *ᵥ x) fun q => hx (by
    have := w x
    rw [q] at this
    have z : φ (K 0) = 0 := by rw [φK, map_zero, smul_zero]
    rw [φ.map_eq_zero_iff.1 z] at this
    exact (congrArg Prod.fst this).symm)
  rw [w] at this
  simpa [sym] using this

end

omit [Fintype n] [DecidableEq n] in
theorem w715514 (a b : w811617 n) : v382633 (a + b) = v382633 a + v382633 b := by ext <;> simp [v382633]

omit [DecidableEq n] in
theorem w134848 (a b : w811617 n) : sym (v382633 a) (v382633 b) = w419095 a b := by simp [sym, w419095, v382633, dotProduct]

theorem w983094 : DenseRange (v382633 : w811617 n → V n) :=
  w602049.mono fun _ => w663529.w831424

theorem w716444 {T : w811617 n ≃ₗ[ℚ] w811617 n} (h : ∀ a b, w419095 (T a) (T b) = w419095 a b) :
    ∃ T' : V n →L[ℝ] V n, (∀ a, T' (v382633 a) = v382633 (T a)) ∧ ∀ a b, sym (T' a) (T' b) = sym a b := by
  let r : w811617 n →ₗ[ℚ] V n := (AddMonoidHom.mk' v382633 w715514).toRatLinearMap
  let b := (Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n)
  let b' := (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)
  let T' := LinearMap.toContinuousLinearMap (b.constr ℝ fun i => v382633 (T (b' i)))
  have e : ∀ a, T' (v382633 a) = v382633 (T a) := LinearMap.congr_fun (b'.ext
    (f₁ := (T'.toLinearMap.restrictScalars ℚ).comp r) (f₂ := r.comp T.toLinearMap) fun i => by
      have : v382633 (b' i) = b i := by
        rcases i with i | i <;> ext j <;> simp [v382633, b, b', Pi.single_apply, apply_ite]
      change b.constr ℝ _ (v382633 (b' i)) = _
      rw [this, b.constr_basis]
      rfl)
  refine ⟨T', e, fun x y => w983094.induction_on₂ (p := fun x y => sym (T' x) (T' y) = sym x y)
    (isClosed_eq (by unfold sym; fun_prop) (by unfold sym; fun_prop)) (fun a b => ?_) x y⟩
  rw [e, e, w134848, w134848, h]

end w892023
