module
public import P.M05803

@[expose] public section

namespace w439130.w611278.v276569

open MvPolynomial

variable {τ : Type*}

private noncomputable def w284714 (W : τ → ℕ) :
    MvPolynomial τ ℚ →ₐ[ℚ] Polynomial (MvPolynomial τ ℚ) :=
  aeval fun i => Polynomial.C (X i) * Polynomial.X ^ W i

private lemma w485995 (W : τ → ℕ) (μ : τ →₀ ℕ) (a : ℚ) :
    w284714 W (monomial μ a) =
      Polynomial.C (monomial μ a) * Polynomial.X ^ Finsupp.weight W μ := by
  rw [w284714, aeval_monomial, monomial_eq, Finsupp.weight_apply]
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod,
    ← pow_mul, Finset.prod_pow_eq_pow_sum, map_mul, Polynomial.algebraMap_apply, algebraMap_eq,
    smul_eq_mul, mul_comm (W _)]
  ring

private lemma w926219 (W : τ → ℕ) (P : MvPolynomial τ ℚ) (m : ℕ) :
    (w284714 W P).coeff m = weightedHomogeneousComponent W m P := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial μ a =>
    rw [w485995, Polynomial.coeff_C_mul_X_pow,
      weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_monomial W μ a rfl)]
  | add P Q hP hQ => simp [hP, hQ]

private lemma w697989 (W : τ → ℕ) {F : MvPolynomial τ ℚ} {n : ℕ}
    (hF : F.IsWeightedHomogeneous W n) :
    w284714 W F = Polynomial.C F * Polynomial.X ^ n := by
  ext1 m
  rw [w926219, Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · exact h ▸ hF.weightedHomogeneousComponent_same
  · exact hF.weightedHomogeneousComponent_ne m h

private lemma w008465 (W : τ → ℕ) (P : MvPolynomial τ ℚ) :
    (w284714 W P).eval 1 = P := by
  have : (Polynomial.evalRingHom 1).comp (w284714 W).toRingHom = RingHom.id _ :=
    MvPolynomial.ringHom_ext (fun a => by simp [w284714]) (fun i => by simp [w284714])
  exact DFunLike.congr_fun this P

section Twist

variable {σ : Type} (w : σ → ℕ) (𝔭 : Ideal (MvPolynomial σ ℚ))

private noncomputable abbrev w469312 :
    MvPolynomial σ ℚ →+* FractionRing (MvPolynomial σ ℚ ⧸ 𝔭) :=
  (algebraMap _ _).comp (Ideal.Quotient.mk 𝔭)

private lemma w237742 (P : MvPolynomial σ ℚ) : w469312 𝔭 P = 0 ↔ P ∈ 𝔭 := by
  rw [RingHom.comp_apply, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

variable (hhom : ∀ P ∈ 𝔭, ∀ m, weightedHomogeneousComponent w m P ∈ 𝔭)
include hhom

private noncomputable def w355145 :
    (MvPolynomial σ ℚ ⧸ 𝔭) →+* Polynomial (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) :=
  Ideal.Quotient.lift 𝔭 ((Polynomial.mapRingHom (w469312 𝔭)).comp (w284714 w).toRingHom)
    fun P hP => by
      ext1 m
      simp [Polynomial.coeff_map, w926219,
        (w237742 𝔭 _).mpr (hhom P hP m)]

private lemma w461111 (P : MvPolynomial σ ℚ) :
    w355145 w 𝔭 hhom (Ideal.Quotient.mk 𝔭 P) = (w284714 w P).map (w469312 𝔭) :=
  rfl

private lemma w212191 : Function.Injective (w355145 w 𝔭 hhom) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
  have := congr_arg (Polynomial.eval 1) hx
  rw [w461111, Polynomial.eval_map, Polynomial.eval₂_at_one, w008465,
    Polynomial.eval_zero] at this
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ((w237742 𝔭 P).mp this)

variable [𝔭.IsPrime]

private noncomputable def w036143 : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭) →+*
    FractionRing (Polynomial (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))) :=
  IsFractionRing.lift (g := (algebraMap _ _).comp (w355145 w 𝔭 hhom))
    ((IsFractionRing.injective _ _).comp (w212191 w 𝔭 hhom))

private lemma w176793 (x : MvPolynomial σ ℚ ⧸ 𝔭) :
    w036143 w 𝔭 hhom (algebraMap _ _ x) = algebraMap _ _ (w355145 w 𝔭 hhom x) :=
  IsFractionRing.lift_algebraMap _ x

private lemma w248223 {F : MvPolynomial σ ℚ} {n : ℕ}
    (hF : F.IsWeightedHomogeneous w n) :
    w036143 w 𝔭 hhom (w469312 𝔭 F) =
      algebraMap _ _ (Polynomial.C (w469312 𝔭 F) * Polynomial.X ^ n) := by
  rw [RingHom.comp_apply, w176793, w461111,
    w697989 w hF, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X]
  rfl

end Twist

section Weights

variable {σ : Type} {w : σ → ℕ} {𝔭 : Ideal (MvPolynomial σ ℚ)} [𝔭.IsPrime]

private lemma w256319
    (hhom : ∀ P ∈ 𝔭, ∀ m, weightedHomogeneousComponent w m P ∈ 𝔭)
    {s h : MvPolynomial σ ℚ} {m d : ℕ} (hs : s.IsWeightedHomogeneous w m)
    (hh : h.IsWeightedHomogeneous w d) (w228667 : h ∉ 𝔭)
    (hint : IsIntegral (MvPolynomial σ ℚ ⧸ 𝔭) (w469312 𝔭 s / w469312 𝔭 h))
    (w521534 : w469312 𝔭 s ≠ 0) : d ≤ m := by
  set G := w036143 w 𝔭 hhom
  have hcomp : (algebraMap _ _).comp (w355145 w 𝔭 hhom) = G.comp (algebraMap _ _) :=
    RingHom.ext fun x => (w176793 w 𝔭 hhom x).symm
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hint.map_of_comp_eq _ G hcomp)
  have w767044 : w469312 𝔭 h ≠ 0 := fun h0 => w228667 ((w237742 𝔭 h).mp h0)
  have w579870 : Polynomial.C (w469312 𝔭 h) * Polynomial.X ^ d ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr w767044) (pow_ne_zero _ Polynomial.X_ne_zero)
  rw [map_div₀, w248223 w 𝔭 hhom hs,
    w248223 w 𝔭 hhom hh,
    eq_div_iff ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr w579870), ← map_mul] at hz
  have hdvd : Polynomial.X ^ d ∣ Polynomial.C (w469312 𝔭 s) * Polynomial.X ^ m :=
    ⟨z * Polynomial.C (w469312 𝔭 h), by
      rw [← IsFractionRing.injective _ _ hz]
      ring⟩
  by_contra hlt
  have := Polynomial.X_pow_dvd_iff.mp hdvd m (not_le.mp hlt)
  simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte] at this
  exact w521534 this

private lemma w244338
    (hhom : ∀ P ∈ 𝔭, ∀ m, weightedHomogeneousComponent w m P ∈ 𝔭)
    {s h : MvPolynomial σ ℚ} {m d : ℕ} (hs : s.IsWeightedHomogeneous w m)
    (hh : h.IsWeightedHomogeneous w d) (w228667 : h ∉ 𝔭)
    (hint : IsIntegral (MvPolynomial σ ℚ ⧸ 𝔭) (w469312 𝔭 s / w469312 𝔭 h)) :
    w036143 w 𝔭 hhom (w469312 𝔭 s / w469312 𝔭 h) = algebraMap _ _
      (Polynomial.C (w469312 𝔭 s / w469312 𝔭 h) * Polynomial.X ^ (m - d)) := by
  by_cases w521534 : w469312 𝔭 s = 0
  · simp [w521534]
  have w767044 : w469312 𝔭 h ≠ 0 := fun h0 => w228667 ((w237742 𝔭 h).mp h0)
  have w579870 : Polynomial.C (w469312 𝔭 h) * Polynomial.X ^ d ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr w767044) (pow_ne_zero _ Polynomial.X_ne_zero)
  rw [map_div₀, w248223 w 𝔭 hhom hs,
    w248223 w 𝔭 hhom hh,
    div_eq_iff ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr w579870), ← map_mul]
  congr 1
  rw [mul_mul_mul_comm, ← Polynomial.C_mul, div_mul_cancel₀ _ w767044, ← pow_add,
    Nat.sub_add_cancel (w256319 hhom hs hh w228667 hint w521534)]

end Weights

private lemma w090396 {τ A B : Type*} [CommRing A] [CommRing B] (W : τ → ℕ)
    (f : MvPolynomial τ ℚ →+* A) (G : A →+* B) (ι : Polynomial A →+* B)
    (hι : Function.Injective ι)
    (hG : G.comp f = ι.comp ((Polynomial.mapRingHom f).comp (w284714 W).toRingHom))
    {P : MvPolynomial τ ℚ} (hP : f P = 0) (m : ℕ) :
    f (weightedHomogeneousComponent W m P) = 0 := by
  have w282145 := DFunLike.congr_fun hG P
  simp only [RingHom.comp_apply, hP, map_zero, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Polynomial.coe_mapRingHom] at w282145
  have : (w284714 W P).map f = 0 := hι (by rw [← w282145, map_zero])
  rw [← w926219, ← Polynomial.coeff_map, this, Polynomial.coeff_zero]

section Presentation

variable {σ η : Type} (𝔭 : Ideal (MvPolynomial σ ℚ))
  (w189907 : η → integralClosure (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)))

private noncomputable def v863302 : MvPolynomial (σ ⊕ η) ℚ →+*
    integralClosure (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) :=
  eval₂Hom ((algebraMap _ _).comp ((Ideal.Quotient.mk 𝔭).comp C))
    (Sum.elim (fun i => algebraMap _ _ (Ideal.Quotient.mk 𝔭 (X i))) w189907)

private lemma w803053 (P : MvPolynomial σ ℚ) :
    v863302 𝔭 w189907 (rename Sum.inl P) = algebraMap _ _ (Ideal.Quotient.mk 𝔭 P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [rename_C, v863302, eval₂Hom_C, RingHom.comp_apply]
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add, map_add]
  | mul_X P i hP =>
    rw [map_mul, map_mul, hP, rename_X, map_mul, map_mul]
    simp only [v863302, eval₂Hom_X', Sum.elim_inl]

private lemma w764920 (a : ℚ) :
    (v863302 𝔭 w189907 (C a) : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) = w469312 𝔭 (C a) := by
  rw [← rename_C Sum.inl, w803053, Subalgebra.coe_algebraMap]
  rfl

private lemma w164119 (i : σ) :
    (v863302 𝔭 w189907 (X (Sum.inl i)) : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) =
      w469312 𝔭 (X i) := by
  rw [← rename_X Sum.inl, w803053, Subalgebra.coe_algebraMap]
  rfl

private lemma w127076 (y : η) : v863302 𝔭 w189907 (X (Sum.inr y)) = w189907 y := by
  simp only [v863302, eval₂Hom_X', Sum.elim_inr]

private lemma w222060 :
    (RingHom.ker (v863302 𝔭 w189907)).comap (rename Sum.inl) = 𝔭 := by
  ext P
  rw [Ideal.mem_comap, RingHom.mem_ker, w803053, ← ZeroMemClass.coe_eq_zero,
    Subalgebra.coe_algebraMap]
  exact w237742 𝔭 P

private lemma w799041 (y : η) :
    ∃ q : Polynomial (MvPolynomial σ ℚ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) ∈ RingHom.ker (v863302 𝔭 w189907) := by
  obtain ⟨p, w527694, hpe⟩ := (w189907 y).2
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.mem_lifts_of_surjective Ideal.Quotient.mk_surjective p) w527694
  refine ⟨q, hqm, ?_⟩
  have hcomp : (v863302 𝔭 w189907).comp (rename Sum.inl).toRingHom =
      (algebraMap _ _).comp (Ideal.Quotient.mk 𝔭) := RingHom.ext (w803053 𝔭 w189907)
  rw [RingHom.mem_ker, Polynomial.hom_eval₂, hcomp, ← Polynomial.eval₂_map, hq,
    w127076, ← Polynomial.aeval_def, ← ZeroMemClass.coe_eq_zero,
    Polynomial.aeval_subalgebra_coe]
  exact hpe

private lemma w308166 [𝔭.IsPrime] {y : η} {P Q : MvPolynomial σ ℚ}
    (hQ : Q ∉ 𝔭)
    (hy : (w189907 y : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) = w469312 𝔭 P / w469312 𝔭 Q) :
    X (Sum.inr y) * rename Sum.inl Q - rename Sum.inl P ∈ RingHom.ker (v863302 𝔭 w189907) := by
  rw [RingHom.mem_ker, ← ZeroMemClass.coe_eq_zero, map_sub, map_mul, w127076,
    w803053, w803053, AddSubgroupClass.coe_sub,
    MulMemClass.coe_mul, hy, Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ fun h0 => hQ ((w237742 𝔭 Q).mp h0))

private lemma w846261 {w083519 : Finset
      (integralClosure (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)))}
    (w480907 : Submodule.span (MvPolynomial σ ℚ ⧸ 𝔭) (w083519 : Set (integralClosure
      (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)))) = ⊤)
    (hmem : ∀ g ∈ w083519, g ∈ (v863302 𝔭 w189907).range) :
    Function.Surjective (v863302 𝔭 w189907) := by
  intro x
  have hx := w480907 ▸ Submodule.mem_top (x := x)
  induction hx using Submodule.span_induction with
  | mem g hg => exact hmem g hg
  | zero => exact ⟨0, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, rfl⟩ := hx
    obtain ⟨Q, rfl⟩ := hy
    exact ⟨P + Q, map_add _ P Q⟩
  | smul a x _ hx =>
    obtain ⟨P, rfl⟩ := hx
    obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨rename Sum.inl Q * P, by rw [map_mul, w803053, Algebra.smul_def]⟩

private lemma w347997 [𝔭.IsPrime] (w : σ → ℕ) (wt : η → ℕ)
    (hhom : ∀ P ∈ 𝔭, ∀ m, weightedHomogeneousComponent w m P ∈ 𝔭)
    (w421934 : ∀ y, w036143 w 𝔭 hhom (w189907 y) = algebraMap _ _
      (Polynomial.C (w189907 y : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) * Polynomial.X ^ wt y))
    {P : MvPolynomial (σ ⊕ η) ℚ} (hP : P ∈ RingHom.ker (v863302 𝔭 w189907)) (m : ℕ) :
    weightedHomogeneousComponent (Sum.elim w wt) m P ∈ RingHom.ker (v863302 𝔭 w189907) := by
  let ψ := (integralClosure (MvPolynomial σ ℚ ⧸ 𝔭)
    (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))).val.toRingHom.comp (v863302 𝔭 w189907)
  have hG : (w036143 w 𝔭 hhom).comp ψ =
      (algebraMap _ (FractionRing (Polynomial (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))))).comp
        ((Polynomial.mapRingHom ψ).comp (w284714 (Sum.elim w wt)).toRingHom) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun v => ?_)
    · simp only [ψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.coe_mapRingHom, Subalgebra.coe_val,
        w697989 _ (isWeightedHomogeneous_C (Sum.elim w wt) a),
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
      rw [w764920,
        w248223 w 𝔭 hhom (isWeightedHomogeneous_C w a)]
    · simp only [ψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.coe_mapRingHom, Subalgebra.coe_val,
        w697989 _ (isWeightedHomogeneous_X ℚ (Sum.elim w wt) v),
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
      rcases v with i | y
      · rw [w164119,
          w248223 w 𝔭 hhom (isWeightedHomogeneous_X ℚ w i),
          Sum.elim_inl]
      · rw [w127076, w421934, Sum.elim_inr]
  rw [RingHom.mem_ker, ← ZeroMemClass.coe_eq_zero] at hP ⊢
  exact w090396 _ ψ _ _ (IsFractionRing.injective _ _) hG hP m

end Presentation

theorem w778115 : w917512 := by
  intro hfin w762077 σ _ w 𝔭 w233979 hhom
  obtain ⟨w245098, -, hic, -⟩ := hfin ℚ (MvPolynomial σ ℚ ⧸ 𝔭)
    (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))
  obtain ⟨w083519, w480907⟩ := w245098.fg_top
  choose h d hh w228667 T s hs hsum hint using fun g : w083519 => w762077 σ w 𝔭 hhom (g : _) g.1.2
  let w189907 (y : Σ g : w083519, T g) :
      integralClosure (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) :=
    ⟨w469312 𝔭 (s y.1 y.2) / w469312 𝔭 (h y.1), hint y.1 y.2 y.2.2⟩
  have hsurj : Function.Surjective (v863302 𝔭 w189907) := by
    refine w846261 𝔭 w189907 w480907 fun g hg =>
      ⟨∑ m ∈ (T ⟨g, hg⟩).attach, X (Sum.inr ⟨⟨g, hg⟩, m⟩), Subtype.ext ?_⟩
    rw [map_sum, AddSubmonoidClass.coe_finsetSum]
    simp only [w127076, w189907]
    exact (Finset.sum_attach _ _).trans (hsum ⟨g, hg⟩).symm
  exact ⟨Σ g : w083519, T g, inferInstance, fun y => y.2 - d y.1,
    RingHom.ker (v863302 𝔭 w189907), RingHom.ker_isPrime _, w222060 𝔭 w189907,
    fun P hP m => w347997 𝔭 w189907 w _ hhom
      (fun y => w244338 hhom (hs y.1 y.2) (hh y.1) (w228667 y.1) (hint y.1 y.2 y.2.2)) hP m,
    w799041 𝔭 w189907,
    fun y => ⟨s y.1 y.2, h y.1, w228667 y.1, w308166 𝔭 w189907 (w228667 y.1) rfl⟩,
    IsIntegrallyClosed.of_equiv (h := hic) (RingHom.quotientKerEquivOfSurjective hsurj).symm⟩

end w439130.w611278.v276569
