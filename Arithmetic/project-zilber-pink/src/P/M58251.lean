import Mathlib
import P.M24072

set_option autoImplicit false
noncomputable section
namespace w228282.w260135.w675311
open Filter Topology MvPolynomial

variable {n : ℕ} (K : Subfield ℂ) (a : Fin n → ℂ)

abbrev w196953 (n : ℕ) (K : Subfield ℂ) := FractionRing (MvPolynomial (Fin n) K)

def w160708 (p : MvPolynomial (Fin n) K) (w : Fin n → ℂ) : ℂ := eval₂ K.subtype (fun i => a i + w i) p

def w835886 (w : Fin n → ℂ) : MvPolynomial (Fin n) K →+* ℂ := eval₂Hom K.subtype (fun i => a i + w i)

theorem w644735 (w : Fin n → ℂ) (p : MvPolynomial (Fin n) K) : w835886 K a w p = w160708 K a p w := rfl

theorem w599056 (p : MvPolynomial (Fin n) K) : w160708 K a p 0 = aeval a p := by
  show eval₂ K.subtype (fun i => a i + 0) p = eval₂ (algebraMap K ℂ) a p
  simp only [add_zero]; rfl

theorem w638955 (p : MvPolynomial (Fin n) K) : Continuous (w160708 K a p) := by
  have e : w160708 K a p = (fun v => eval v (map K.subtype p)) ∘ (fun w => a + w) := by
    funext w; simp only [Function.comp, eval_map]; rfl
  rw [e]; exact (continuous_eval _).comp (continuous_const.add continuous_id)

theorem w914880 (p : MvPolynomial (Fin n) K) (w : Fin n → ℂ) : AnalyticAt ℂ (w160708 K a p) w := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have e : w160708 K a (C c) = fun _ => (c : ℂ) := funext fun w => by simp [w160708]
    rw [e]; exact analyticAt_const
  | add p q hp hq =>
    have e : w160708 K a (p + q) = fun w => w160708 K a p w + w160708 K a q w := funext fun w => by simp [w160708]
    rw [e]; exact hp.add hq
  | mul_X p i hp =>
    have e : w160708 K a (p * X i) = fun w => w160708 K a p w * (a i + w i) := funext fun w => by simp [w160708]
    rw [e]
    exact hp.mul (analyticAt_const.add ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt w))

def w133477 : MvPolynomial (Fin n) K →+* Germ (𝓝 (0 : Fin n → ℂ)) ℂ :=
  (Germ.coeRingHom _).comp (Pi.ringHom fun w => w835886 K a w)

theorem w849263 (p : MvPolynomial (Fin n) K) : w133477 K a p = ((w160708 K a p : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) := rfl

variable {K a}

theorem w188640 (hind : AlgebraicIndependent K a) {p : MvPolynomial (Fin n) K} (hp : p ≠ 0) : w160708 K a p 0 ≠ 0 := by
  rw [w599056]; intro h; exact hp (hind (by rw [h, map_zero]))

theorem w622262 (hind : AlgebraicIndependent K a) {p : MvPolynomial (Fin n) K} (hp : p ≠ 0) : IsUnit (w133477 K a p) := by
  have w000881 : ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), w160708 K a p w ≠ 0 := (w638955 K a p).continuousAt.eventually_ne (w188640 hind hp)
  refine isUnit_iff_exists_inv.2 ⟨((fun w => (w160708 K a p w)⁻¹ : (Fin n → ℂ) → ℂ) : Germ _ ℂ), ?_⟩
  rw [w849263, ← Germ.coe_mul, ← Germ.coe_one, Germ.coe_eq]
  filter_upwards [w000881] with w hw
  simp [hw]

def spec (hind : AlgebraicIndependent K a) : w196953 n K →+* Germ (𝓝 (0 : Fin n → ℂ)) ℂ :=
  IsLocalization.lift (M := nonZeroDivisors (MvPolynomial (Fin n) K)) (g := w133477 K a)
    fun y => w622262 hind (nonZeroDivisors.ne_zero y.2)

theorem w452731 (hind : AlgebraicIndependent K a) (p : MvPolynomial (Fin n) K) :
    spec hind (algebraMap _ _ p) = w133477 K a p := IsLocalization.lift_eq _ _

def v034202 (hind : AlgebraicIndependent K a) : w196953 n K →+* ℂ :=
  (IntermediateField.val _).toRingHom.comp hind.aevalEquivField.toRingEquiv.toRingHom

theorem w421054 (hind : AlgebraicIndependent K a) (p : MvPolynomial (Fin n) K) :
    v034202 hind (algebraMap _ _ p) = aeval a p := hind.aevalEquivField_algebraMap_apply_coe p

theorem rep (hind : AlgebraicIndependent K a) (t : w196953 n K) :
    ∃ f : (Fin n → ℂ) → ℂ, AnalyticAt ℂ f 0 ∧ f 0 = v034202 hind t ∧ spec hind t = ↑f := by
  obtain ⟨⟨p, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (MvPolynomial (Fin n) K)) t
  have hs : (s : MvPolynomial (Fin n) K) ≠ 0 := nonZeroDivisors.ne_zero s.2
  have h0 := w188640 hind hs
  have w000881 := (w638955 K a s).continuousAt.eventually_ne h0
  have key := IsLocalization.mk'_spec (w196953 n K) p s
  refine ⟨fun w => w160708 K a p w / w160708 K a s w, (w914880 K a p 0).div (w914880 K a s 0) h0, ?_, ?_⟩
  · have h1 := congrArg (v034202 hind) key
    rw [map_mul, w421054, w421054] at h1
    show w160708 K a p 0 / w160708 K a s 0 = _
    rw [w599056] at h0 ⊢; rw [w599056]
    exact (eq_div_of_mul_eq h0 h1).symm
  · have h1 := congrArg (spec hind) key
    rw [map_mul, w452731, w452731] at h1
    have h2 : ((fun w => w160708 K a p w / w160708 K a s w : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) * w133477 K a s = w133477 K a p := by
      rw [w849263, w849263, ← Germ.coe_mul, Germ.coe_eq]
      filter_upwards [w000881] with w hw
      simp [hw]
    exact (w622262 hind hs).mul_left_inj.1 (h1.trans h2.symm)

theorem w595776 (hind : AlgebraicIndependent K a) :
    (spec hind).comp (algebraMap (MvPolynomial (Fin n) K) (w196953 n K)) = w133477 K a := IsLocalization.lift_comp _

variable (K a) in
def w547448 (y : (Fin n → ℂ) → ℂ) : Polynomial (MvPolynomial (Fin n) K) →+* Germ (𝓝 (0 : Fin n → ℂ)) ℂ :=
  (Germ.coeRingHom _).comp (Pi.ringHom fun w => (Polynomial.evalRingHom (y w)).comp (Polynomial.mapRingHom (w835886 K a w)))

theorem w945839 (y : (Fin n → ℂ) → ℂ) :
    Polynomial.eval₂RingHom (w133477 K a) (y : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) = w547448 K a y := by
  refine Polynomial.ringHom_ext (fun c => ?_) ?_
  · rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    show ((fun w => w835886 K a w c : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) =
      ((fun w => Polynomial.eval (y w) (Polynomial.map (w835886 K a w) (Polynomial.C c)) : (Fin n → ℂ) → ℂ) : Germ _ ℂ)
    rw [Germ.coe_eq]
    exact Filter.Eventually.of_forall fun w => by simp
  · rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    show ((y : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) =
      ((fun w => Polynomial.eval (y w) (Polynomial.map (w835886 K a w) Polynomial.X) : (Fin n → ℂ) → ℂ) : Germ _ ℂ)
    rw [Germ.coe_eq]
    exact Filter.Eventually.of_forall fun w => by simp

theorem w335210 (w819175 : w810138.w468798.v458626) {κ : Type} [Fintype κ] (x : κ → ℂ) (j : Fin n → κ) (ha : ∀ i, x (j i) = a i)
    (hind : AlgebraicIndependent K a)
    (halg : ∀ k, ∃ P : Polynomial (w196953 n K), P ≠ 0 ∧ P.eval₂ (v034202 hind) (x k) = 0) :
    ∃ Y : (Fin n → ℂ) → κ → ℂ, (∀ k, AnalyticAt ℂ (fun w => Y w k) 0) ∧ Y 0 = x ∧
      (∀ i, ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), Y w (j i) = x (j i) + w i) ∧
      ∀ P : MvPolynomial κ K, eval₂ K.subtype x P = 0 →
        ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), eval₂ K.subtype (Y w) P = 0 := by
  classical
  letI : Algebra (w196953 n K) ℂ := (v034202 hind).toAlgebra
  have w922145 : algebraMap (w196953 n K) ℂ = v034202 hind := rfl
  haveI : CharZero (w196953 n K) := RingHom.charZero (v034202 hind)
  have hint : ∀ k, IsIntegral (w196953 n K) (x k) := fun k => by
    obtain ⟨P, hP, h⟩ := halg k
    exact IsAlgebraic.isIntegral (show IsAlgebraic (w196953 n K) (x k) from ⟨P, hP, by rw [Polynomial.aeval_def]; exact h⟩)
  set E := IntermediateField.adjoin (w196953 n K) (Set.range x) with hE
  haveI : FiniteDimensional (w196953 n K) E :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨k, rfl⟩; exact hint k)
  obtain ⟨α, hα⟩ := Field.exists_primitive_element (w196953 n K) E
  set α' : ℂ := (α : ℂ) with hα'
  have w026671 : IsIntegral (w196953 n K) α := IsIntegral.of_finite (w196953 n K) α
  have w229893 : IsIntegral (w196953 n K) α' := w026671.map (IntermediateField.val E)
  have hR : ∀ k, ∃ w879198 : Polynomial (w196953 n K), Polynomial.aeval α' w879198 = x k := by
    intro k
    have hk : (⟨x k, IntermediateField.subset_adjoin _ _ ⟨k, rfl⟩⟩ : E) ∈
        IntermediateField.adjoin (w196953 n K) ({α} : Set E) := by rw [hα]; trivial
    rw [← IntermediateField.mem_toSubalgebra, IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      w026671.isAlgebraic, Algebra.adjoin_singleton_eq_range_aeval] at hk
    obtain ⟨w879198, w937202⟩ := hk
    refine ⟨w879198, ?_⟩
    have h2 := congrArg (fun z : E => (z : ℂ)) w937202
    simp only at h2
    rw [← h2]
    exact Polynomial.aeval_algHom_apply (IntermediateField.val E) α w879198
  choose R hR using hR
  set m := minpoly (w196953 n K) α' with hm
  have hsep : m.Separable := (minpoly.irreducible w229893).separable
  have w152759 : Polynomial.aeval α' m = 0 := minpoly.aeval _ _
  have hdm : Polynomial.aeval α' (Polynomial.derivative m) ≠ 0 := hsep.aeval_derivative_ne_zero w152759
  obtain ⟨b, w774095, w367314⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors (MvPolynomial (Fin n) K)) m
  set w566685 := IsLocalization.integerNormalization (nonZeroDivisors (MvPolynomial (Fin n) K)) m with w944736
  have w055743 : b ≠ 0 := nonZeroDivisors.ne_zero w774095
  have w532205 : w566685.map (algebraMap _ (w196953 n K)) = Polynomial.C (algebraMap _ (w196953 n K) b) * m := by
    rw [w367314, ← algebraMap_smul (w196953 n K) b m, Polynomial.smul_eq_C_mul]
  let sh : MvPolynomial (Fin n) K →+* MvPolynomial (Fin n) ℂ :=
    eval₂Hom (MvPolynomial.C.comp K.subtype) fun i => MvPolynomial.C (a i) + MvPolynomial.X i
  have w800729 : ∀ w, (MvPolynomial.eval w).comp sh = w835886 K a w := by
    intro w
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · simp [sh, w835886]
    · simp [sh, w835886]
  set mt := w566685.map sh with hmt
  have w000881 : ∀ w y, w810138.w468798.w634623 mt w y = (w566685.map (w835886 K a w)).eval y := by
    intro w y; simp only [w810138.w468798.w634623, hmt, Polynomial.map_map, w800729]
  have w783849 : w835886 K a 0 = (v034202 hind).comp (algebraMap (MvPolynomial (Fin n) K) (w196953 n K)) := by
    refine RingHom.ext fun p => ?_
    rw [w644735, w599056, RingHom.comp_apply, w421054]
  have w639494 : w566685.map (w835886 K a 0) = Polynomial.C (v034202 hind (algebraMap _ _ b)) * m.map (v034202 hind) := by
    rw [w783849, ← Polynomial.map_map, w532205, Polynomial.map_mul, Polynomial.map_C]
  have w238746 : v034202 hind (algebraMap _ (w196953 n K) b) ≠ 0 := by
    rw [w421054]; intro h; exact w055743 (hind (by rw [h, map_zero]))
  have w859767 : w810138.w468798.w634623 mt 0 α' = 0 := by
    rw [w000881, w639494, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map, ← w922145,
      ← Polynomial.aeval_def, w152759, mul_zero]
  have w520811 : w810138.w468798.w634623 (Polynomial.derivative mt) 0 α' ≠ 0 := by
    have e : w810138.w468798.w634623 (Polynomial.derivative mt) 0 α' = (Polynomial.derivative (w566685.map (w835886 K a 0))).eval α' := by
      simp only [w810138.w468798.w634623, hmt, Polynomial.derivative_map, Polynomial.map_map, w800729]
    rw [e, w639494, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.derivative_map, Polynomial.eval_map, ← w922145, ← Polynomial.aeval_def]
    exact mul_ne_zero w238746 hdm
  obtain ⟨y, w837999, hy0, w556797, -⟩ := w819175 (Fin n) mt 0 α' w859767 w520811
  set w236753 := Polynomial.eval₂RingHom (spec hind) ((y : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) with hSP
  have w326342 : w236753 m = 0 := by
    have h1 : w236753 (w566685.map (algebraMap _ (w196953 n K))) = w547448 K a y w566685 := by
      rw [hSP, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_map, w595776, ← Polynomial.coe_eval₂RingHom,
        w945839]
    have h2 : w547448 K a y w566685 = 0 := by
      show ((fun w => (w566685.map (w835886 K a w)).eval (y w) : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) = 0
      rw [← Germ.coe_zero, Germ.coe_eq]
      filter_upwards [w556797] with w hw
      rw [w000881] at hw; simpa using hw
    have h4 : w236753 (Polynomial.C (algebraMap _ (w196953 n K) b)) * w236753 m = 0 := by rw [← map_mul, ← w532205, h1, h2]
    rw [hSP, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, w452731, ← Polynomial.coe_eval₂RingHom, ← hSP] at h4
    exact (w622262 hind w055743).mul_right_eq_zero.1 h4
  have key : ∀ G : Polynomial (w196953 n K), Polynomial.aeval α' G = 0 → w236753 G = 0 := by
    intro G hG
    obtain ⟨H, rfl⟩ := minpoly.dvd (w196953 n K) α' hG
    rw [map_mul, w326342, zero_mul]
  choose f w628694 w029106 w596599 using rep hind
  let Y : (Fin n → ℂ) → κ → ℂ := fun w k =>
    ∑ i ∈ Finset.range ((R k).natDegree + 1), f ((R k).coeff i) w * y w ^ i
  have w206874 : ∀ k, AnalyticAt ℂ (fun w => Y w k) 0 := fun k => by
    have h := Finset.analyticAt_sum (Finset.range ((R k).natDegree + 1))
      (fun i _ => (w628694 ((R k).coeff i)).mul (w837999.pow i))
    convert h using 1
    funext w
    simp [Y, Finset.sum_apply]
  have w597482 : Y 0 = x := by
    funext k
    simp only [Y, w029106, hy0]
    rw [← hR k, Polynomial.aeval_def, w922145, Polynomial.eval₂_eq_sum_range]
  have w290384 : ∀ k, ((fun w => Y w k : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) = w236753 (R k) := by
    intro k
    rw [hSP, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
    have e : (fun w => Y w k) = ∑ i ∈ Finset.range ((R k).natDegree + 1), (f ((R k).coeff i) * y ^ i) := by
      funext w; simp [Y, Finset.sum_apply]
    calc ((fun w => Y w k : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ)
        = Germ.coeRingHom (𝓝 (0 : Fin n → ℂ)) (∑ i ∈ Finset.range ((R k).natDegree + 1), (f ((R k).coeff i) * y ^ i)) := by
          rw [e]; rfl
      _ = ∑ i ∈ Finset.range ((R k).natDegree + 1), Germ.coeRingHom (𝓝 (0 : Fin n → ℂ)) (f ((R k).coeff i)) *
            Germ.coeRingHom (𝓝 (0 : Fin n → ℂ)) y ^ i := by simp only [map_sum, map_mul, map_pow]
      _ = _ := by simp only [w596599]; rfl
  have w990265 : ∀ P : MvPolynomial κ K, (fun w => eval₂ K.subtype (Y w) P) =
      eval₂ ((Pi.constRingHom (Fin n → ℂ) ℂ).comp K.subtype) (fun k w => Y w k) P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c => funext w; simp
    | add p q hp hq => rw [eval₂_add, ← hp, ← hq]; funext w; simp [eval₂_add]
    | mul_X p k hp => rw [eval₂_mul, eval₂_X, ← hp]; funext w; simp [eval₂_mul]
  set φ : K →+* Polynomial (w196953 n K) :=
    (Polynomial.C).comp ((algebraMap (MvPolynomial (Fin n) K) (w196953 n K)).comp MvPolynomial.C) with hφ
  have hrel : ∀ P : MvPolynomial κ K, ((fun w => eval₂ K.subtype (Y w) P : (Fin n → ℂ) → ℂ) :
      Germ (𝓝 (0 : Fin n → ℂ)) ℂ) = w236753 (eval₂ φ R P) := by
    intro P
    have e1 : (Germ.coeRingHom (𝓝 (0 : Fin n → ℂ))).comp ((Pi.constRingHom (Fin n → ℂ) ℂ).comp K.subtype) =
        w236753.comp φ := by
      ext1 c
      show ((fun _ => (c : ℂ) : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) = w236753 (φ c)
      rw [hφ, hSP]
      simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, w452731, w849263]
      congr 1
      funext w
      simp [w160708]
    have e2 : (⇑(Germ.coeRingHom (𝓝 (0 : Fin n → ℂ))) ∘ fun k w => Y w k) = ⇑w236753 ∘ R := funext w290384
    calc ((fun w => eval₂ K.subtype (Y w) P : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ)
        = Germ.coeRingHom (𝓝 (0 : Fin n → ℂ)) (eval₂ ((Pi.constRingHom (Fin n → ℂ) ℂ).comp K.subtype)
            (fun k w => Y w k) P) := by rw [← w990265]; rfl
      _ = _ := by rw [MvPolynomial.eval₂_comp_left, e1, e2, ← MvPolynomial.eval₂_comp_left]
  refine ⟨Y, w206874, w597482, fun i => ?_, fun P hP => ?_⟩
  · have hG : Polynomial.aeval α' (R (j i) - Polynomial.C (algebraMap (MvPolynomial (Fin n) K) (w196953 n K) (MvPolynomial.X i))) = 0 := by
      rw [map_sub, hR, Polynomial.aeval_C, w922145, w421054, aeval_X, ha, sub_self]
    have h1 := key _ hG
    rw [map_sub, sub_eq_zero, ← w290384, hSP, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, w452731, w849263,
      Germ.coe_eq] at h1
    filter_upwards [h1] with w hw
    rw [hw]; simp [w160708, ha]
  · have hG : Polynomial.aeval α' (eval₂ φ R P) = 0 := by
      have e := MvPolynomial.eval₂_comp_left (Polynomial.aeval α').toRingHom φ R P
      have e1 : (Polynomial.aeval α').toRingHom.comp φ = K.subtype := by
        ext1 c
        show Polynomial.aeval α' (φ c) = (c : ℂ)
        rw [hφ, RingHom.comp_apply, RingHom.comp_apply, Polynomial.aeval_C, w922145, w421054, MvPolynomial.aeval_C]
        rfl
      have e2 : (⇑(Polynomial.aeval α').toRingHom ∘ R) = x := funext hR
      rw [e1, e2] at e
      exact e.trans hP
    have h1 := key _ hG
    rw [← hrel, ← Germ.coe_zero, Germ.coe_eq] at h1
    exact h1

end w228282.w260135.w675311
