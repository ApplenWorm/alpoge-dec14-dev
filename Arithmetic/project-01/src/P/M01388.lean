import P.M55648
import P.M62099
import P.M28293

namespace w595962

open w242173.K w807688 Module

variable {K : w870640} [NumberField K] {A : w589644 K} {σ : K →+* ℂ} {g k N m d : ℕ}

open Matrix MvPolynomial CategoryTheory

private theorem w079990 {L ι : Type} [Field L] (i : L →+* ℂ) {z : ι → Fin m → L} {y : ι → L} {c : Fin m → ℂ}
    (h : ∀ j, ∑ l, c l * i (z j l) = i (y j)) : ∃ x : Fin m → L, ∀ j, ∑ l, x l * z j l = y j := by
  have := mt (w357067.K.w672972.v249343 i (fun _ : ι => True) (fun (o : Option (Fin m)) j => o.elim (y j) (z j))
    fun o => o.elim 1 0).2 fun k => by
      simpa using k (fun o => o.elim (-1) c) fun j _ => by simp [h]
  simp only [not_forall] at this
  obtain ⟨x, hx, x₀⟩ := this
  have x₀ : x none ≠ 0 := by simpa using x₀
  refine ⟨fun l => -(x none)⁻¹ * x (some l), fun j => ?_⟩
  have := hx j trivial
  simp only [Fintype.sum_option, Option.elim] at this
  simp only [mul_assoc, ← Finset.mul_sum, ← neg_eq_iff_add_eq_zero.2 this]
  field_simp

private theorem w227578 {L ι β : Type} [Field L] (i : L →+* ℂ) {z : ι → Fin m → L} {C : Matrix β (Fin m) ℂ} {o : ι}
    (ne : C *ᵥ (i ∘ z o) ≠ 0) (h : ∀ τ : RingAut ℂ, (∀ x, τ (i x) = i x) →
      ∃ t : ℂ, ∀ j, C.map τ *ᵥ (i ∘ z j) = t • C *ᵥ (i ∘ z j)) :
    ∃ (M : Matrix β (Fin m) L) (f : ℂ), ∀ j, C *ᵥ (i ∘ z j) = f • M.map i *ᵥ (i ∘ z j) := by
  obtain ⟨b₀, hb⟩ := Function.ne_iff.1 ne
  choose _ y hy using fun j b => w242173.K.w985020 1 i.fieldRange
    (x := (C *ᵥ (i ∘ z j)) b / (C *ᵥ (i ∘ z o)) b₀) fun τ hτ => by
      obtain ⟨t, ht⟩ := h τ fun x => hτ _ ⟨x, rfl⟩
      have e (j b) : τ ((C *ᵥ (i ∘ z j)) b) = t * (C *ᵥ (i ∘ z j)) b := by
        refine Eq.trans ?_ (congrFun (ht j) b)
        simp [mulVec, dotProduct, fun x => hτ _ ⟨x, rfl⟩]
      rw [map_div₀, e, e]
      exact mul_div_mul_left _ _ fun t₀ => hb (τ.injective (by simp [e, t₀]))
  choose M hM using fun b => w079990 i (y := (y · b)) (z := z)
    (c := fun l => C b l / (C *ᵥ (i ∘ z o)) b₀) fun j => by
      simp [hy, mulVec, dotProduct, Finset.sum_div, div_mul_eq_mul_div]
  refine ⟨of M, (C *ᵥ (i ∘ z o)) b₀, fun j => funext fun b => ?_⟩
  have : (of M).map i *ᵥ (i ∘ z j) = fun b => i (y j b) := funext fun b => by
    simp [← hM, mulVec, dotProduct]
  rw [this, Pi.smul_apply, hy, one_pow, pow_one, smul_eq_mul, mul_div_cancel₀ _ hb]

private theorem w480838 (w : Fin m → ℂ) :
    ∃ Q : MvPolynomial (Fin m) ℂ, Q.IsHomogeneous 1 ∧ ∀ x, eval x Q = w ⬝ᵥ x :=
  ⟨∑ l, C (w l) * X l, IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _, fun x => by simp [dotProduct]⟩

namespace w095571

variable (X : w095571 A σ g k N m)

private def v724479 : w123946.v209447 A.X (Fin m) :=
  let c := X.w961102
  ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩

omit [NumberField K] in
private theorem v066753 {R : Type} [Field R] (ψ : R →+* ℂ) {P} {y : Fin m → R} (h : X.w961102.w375031 P y) {x}
    (e : (X.exp (X.linear *ᵥ w443008 X.Ω x)).v207258 = w756521 ψ ≫ P) : ∃ u : ℂ, u ≠ 0 ∧ (X.form · x) = u • ψ ∘ y := by
  obtain ⟨u, hu⟩ := (w123946.v209447.w588642.smul X.v724479 (w123946.v209447.w588642.map X.v724479 ψ h)).1 (e ▸ X.w817967 x)
  exact ⟨u, u.ne_zero, hu⟩

omit [NumberField K] in
private theorem w466679 (l) : X.exp (X.linear *ᵥ w443008 X.Ω ((k : ℝ) • w502884 l)) = 0 := by
  rw [w371225, mulVec_smul, Complex.ofReal_natCast, Nat.cast_smul_eq_nsmul, map_nsmul]
  exact X.exponent _ ⟨Sum.elim l.1 l.2, (w357067.w664428.w996971 X.Ω (Sum.elim l.1 l.2)).symm⟩

omit [NumberField K] in
private theorem w960212 (l) : w884518 (2 * k) X.Ω (N ^ 2) (X.form l) :=
  ⟨X.w357069 l, fun v => X.periodic l _ (by
    rw [← X.w466679 (2 • v)]
    congr 3
    ext <;> simp [w502884] <;> ring)⟩

omit [NumberField K] in
private theorem w437027 (w : Fin m → ℂ) : w884518 (2 * k) X.Ω (N ^ 2) fun x => w ⬝ᵥ (X.form · x) := by
  obtain ⟨Q, hQ, e⟩ := w480838 w
  simpa only [e, one_mul] using w884518.w004672 X.w960212 hQ

omit [NumberField K] in
private theorem w286643 (Q : w300491 A σ) : ∃ x, X.exp (X.linear *ᵥ w443008 X.Ω x) = Q := by
  obtain ⟨v, rfl⟩ := X.w930496.surj Q
  obtain ⟨w, rfl⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 X.det_ne_zero.isUnit) v
  obtain ⟨R, hR⟩ := X.w499241.w867373
  obtain ⟨x, rfl⟩ := R.surjective w
  exact ⟨x, by rw [hR]⟩

private theorem w712243 {P : w300491 A (RingHom.id K)} (dense : w127876 P) {a : V (Fin g)}
    (mor : ∀ n : ℕ, (X.exp (X.linear *ᵥ w443008 X.Ω (n • a))).v207258 = w756521 σ ≫ (n • P).v207258) {Q : MvPolynomial (Fin m) ℂ} {n : ℕ}
    (hQ : Q.IsHomogeneous n) (zero : ∀ j : ℕ, eval (X.form · (j • a)) Q = 0) (x) : eval (X.form · x) Q = 0 := by
  choose f hf e using X.w357069
  obtain ⟨R, hR⟩ := X.w499241.w867373
  let W := (X.linear.toLinearEquiv' (X.linear.invertibleOfIsUnitDet X.det_ne_zero.isUnit)).toContinuousLinearEquiv
  have value (x) : ∃ κ : ℂ, κ ≠ 0 ∧ (X.form · x) = κ • fun l => f l (W.symm (W (w443008 X.Ω x))) :=
    ⟨_, w384488 _, funext fun l => by rw [W.symm_apply_apply]; exact e l x⟩
  have co (v) : X.w961102.w375031 (X.exp v).v207258 fun l => f l (W.symm v) := by
    obtain ⟨v, rfl⟩ := W.surjective v
    obtain ⟨x, rfl⟩ := hR ▸ R.surjective v
    obtain ⟨κ, w568087, q⟩ := value x
    exact (w123946.v209447.w588642.smul X.v724479 (X.w817967 x)).2 ⟨(Units.mk0 κ w568087)⁻¹, by rw [q]; exact (inv_smul_smul _ _).symm⟩
  obtain ⟨κ, -, q⟩ := value x
  rw [q, w310208 hQ]
  refine mul_eq_zero_of_right _ (w748901 (A := w357067.w664428.w321856 A) (P := fun n : ℕ => (n • P :))
    (u := X.exp) (t := X.parameter) ⟨X.w930496.1, X.w930496.2, X.w930496.3, X.w930496.4⟩ σ (f := fun v l => f l (W.symm v))
    (differentiable_pi.2 fun l => (hf l).comp W.symm.differentiable) (fun v h => ?_) (fun τ v _ p b c => ?_) dense
    (z := fun n => W (w443008 X.Ω (n • a))) mor hQ (fun n => ?_) _)
  · obtain ⟨l, -, u, -⟩ := co v
    exact u.ne_zero (congrFun h l)
  · obtain ⟨u, hu⟩ := (w123946.v209447.w588642.smul X.v724479 (co v)).1 (p ▸ w123946.v209447.w588642.map X.v724479 (τ : ℂ →+* ℂ) (co v))
    rw [map_div₀]
    exact (congrArg₂ _ (congrFun hu c) (congrFun hu b)).trans (mul_div_mul_left _ _ u.ne_zero)
  · obtain ⟨κ, w568087, q⟩ := value (n • a)
    have := zero n
    rw [q, w310208 hQ] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ w568087)

end w095571

theorem w095571.w813160 (X : w095571 A σ g k N m) (N₀ : N ≠ 0) (w376869 : 8 ∣ N) (hK : finrank ℚ K ≤ d)
    {P : w300491 A (RingHom.id K)} (dense : w127876 P) {z : ℕ → Fin m → K}
    (hz : ∀ j, X.w961102.w375031 (j • P).v207258 (z j)) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : IsGalois K L) (Y : w821546 K L g k N m),
      finrank ℚ L ≤ w849611 g k N d ∧ Y.Ω = X.Ω ∧ Y.form = X.form ∧ Y.z = z := by
  obtain ⟨e, rfl⟩ : ∃ e : w340002 →+* ℂ, e.comp (algebraMap K w340002) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ w340002 := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K w340002 := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : w340002 →ₐ[K] ℂ).comp_algebraMap⟩
  have hN : Even N := even_iff_two_dvd.2 (.trans (by decide) w376869)
  obtain ⟨R, hR⟩ := X.w499241.w867373
  let j : V (Fin g) →+ w357067.w664428.w632472 (w357067.w664428.w321856 A) e :=
    (X.exp.comp X.linear.mulVecLin.toAddMonoidHom).comp R.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = X.exp (X.linear *ᵥ w443008 X.Ω a) := by rw [← hR]; rfl
  have exponent (l) : j (k • w502884 l) = 0 := by rw [hj, ← Nat.cast_smul_eq_nsmul ℝ]; exact X.w466679 l
  obtain ⟨L, _, _, le, deg, fix⟩ := w097010 (A := w357067.w664428.w321856 A) (j := j) ⟨X.dim_eq, X.w499241, ⟨fun a z => by
    obtain ⟨l, q⟩ := X.kernel _ ((hj a).symm.trans z)
    exact w239205.T.w118873.2 ⟨_, R.injective (by rw [hR, w357067.w664428.w996971]; exact q.symm)⟩, k, X.ne_zero,
      fun l q => (w239205.T.w118873.1 q).elim fun v q => q ▸ exponent v⟩, _, _, _, _,
    ⟨X.w930496.1, X.w930496.2, X.w930496.3, X.w930496.4⟩, X.det_ne_zero, hj⟩ X.ne_zero exponent N₀ w376869
  let _ : Algebra K L := (IntermediateField.inclusion le).toRingHom.toAlgebra
  have : IsGalois K L := IsGalois.tower_top_of_isGalois ℚ K L
  let i := e.comp (algebraMap L w340002)
  obtain ⟨a, ha⟩ := X.w286643 (w300491.map A _ (RingHom.comp_id _) P)
  have mor (n : ℕ) : (X.exp (X.linear *ᵥ w443008 X.Ω (n • a))).v207258 = w756521 (e.comp (algebraMap K w340002)) ≫ (n • P).v207258 := by
    rw [← hj, map_nsmul, hj]
    exact congrArg w807688.w300491.v207258 ((congrArg (n • ·) ha).trans (map_nsmul _ n P).symm)
  choose κ w568087 hκ using fun n => X.v066753 _ (hz n) (mor n)
  replace hκ (n) : (X.form · (n • a)) = κ n • i ∘ algebraMap K L ∘ z n := hκ n
  choose C hC using fun b => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (X.w223354 b)
  replace hC (x) : of C *ᵥ (X.form · x) = v779970 N X.Ω ((N : ℝ) • x) := funext fun b => by
    simpa [mulVec, dotProduct] using congrFun (hC b) x
  obtain ⟨M, f, hM⟩ := w227578 i (z := fun n => algebraMap K L ∘ z n) (C := of C) (o := 0)
    (fun h => w971493 X.w499241 hN N₀ _ (by rw [← hC (0 • a), hκ, mulVec_smul, h, smul_zero])) fun τ hτ => by
      have hL (z) (m : z ∈ L) : τ.symm (e z) = e z := τ.symm_apply_eq.2 (hτ ⟨z, m⟩).symm
      have hσ (z) (m : z ∈ K) : τ.symm (e z) = e z := hL z (le m)
      obtain ⟨t, ht⟩ := w884518.v403105 (ψ := fun b x => C b ⬝ᵥ (X.form · x))
        (ψ' := fun b x => (τ ∘ C b) ⬝ᵥ (X.form · x)) X.w499241 (mul_ne_zero two_ne_zero X.ne_zero)
        (fun b => X.w437027 _) (fun b => X.w437027 _)
        (fun x => Function.ne_iff.1 ((hC x).trans_ne (w971493 X.w499241 hN N₀ _))) fun x hx b c => by
          obtain ⟨y, hy⟩ := X.w286643 (w357067.w664428.w391106 (w357067.w664428.w321856 A) hσ (j x))
          obtain ⟨t, ht⟩ := fix τ.symm hσ hL x y hx (hy.symm.trans (hj y).symm)
          obtain ⟨u, u₀, hu⟩ := X.v066753 (τ.symm : ℂ →+* ℂ) (X.w817967 x) (x := y)
            ((congrArg w807688.w300491.v207258 hy).trans (by rw [hj]; rfl))
          rw [← hC, ← hC, hu] at ht
          have e (b) : C b ⬝ᵥ (X.form · x) = τ t * τ u * (τ ∘ C b) ⬝ᵥ (X.form · x) := by
            simpa [mulVec, dotProduct, Finset.mul_sum, mul_assoc, mul_left_comm] using congrArg τ (congrFun ht b)
          rw [e, e]
          ring
      refine ⟨t, fun n => smul_right_injective _ (w568087 n) ?_⟩
      simp only [smul_comm (κ n) t, ← mulVec_smul, ← hκ]
      rw [mulVec_smul]
      exact _root_.funext fun b => congrFun₂ ht b (n • a)
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, ⟨X.Ω, a, i, X.form, z, M, f, X.w499241,
    X.ne_zero, X.w960212, fun n => ⟨_, w568087 n, hκ n⟩, fun x b => ?_, fun Q n => X.w712243 dense mor⟩,
    deg.trans (Nat.factorial_le (by gcongr)), rfl, rfl, rfl⟩
  obtain ⟨Q, hQ, e⟩ := w480838 (C b - f • i ∘ M b)
  have := X.w712243 dense mor hQ (fun n => by
    rw [e, hκ, dotProduct_smul, sub_dotProduct, smul_dotProduct]
    exact smul_eq_zero_of_right _ (sub_eq_zero.2 (congrFun (hM n) b))) x
  rw [e, sub_dotProduct, smul_dotProduct, sub_eq_zero] at this
  exact (congrFun (hC x) b).symm.trans this

end w595962
