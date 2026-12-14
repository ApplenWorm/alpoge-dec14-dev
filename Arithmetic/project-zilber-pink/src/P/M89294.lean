import Mathlib

set_option autoImplicit false
noncomputable section
namespace w399838.M.w321247
open MvPolynomial Set Function TrivSqZeroExt
variable {C A B κ τ ρ : Type} [CommRing C] [CommRing A] [CommRing B] [Algebra A B] [DecidableEq κ] [Fintype κ] [Fintype ρ]
  (ι : C →+* A) (z : κ → A) (I : τ → κ) (r : ρ → MvPolynomial κ C) (a : A) [IsLocalization.Away a B]

theorem w225675 (C : Type) [CommRing C] [IsDomain C] [IsIntegrallyClosed C] (n : ℕ) : IsIntegrallyClosed (MvPolynomial (Fin n) C) := by
  induction n with
  | zero => exact .of_equiv (isEmptyRingEquiv C (Fin 0)).symm
  | succ n _ => exact .of_equiv (finSuccEquiv C n).toRingEquiv.symm
def w121925 : Prop := ∀ j, ∃ (N : ℕ) (x : ρ → A), ∀ i, ∑ l, eval₂Hom ι z (pderiv i (r l)) * x l = a ^ N * (Pi.single j 1 : κ → A) i
variable {ι z I r a} (s : Surjective (eval₂Hom ι z))
include s
theorem w568636 {P : Type} [CommRing P] {f : P →+* A} (u : ((algebraMap A B).comp f).FormallyUnramified) (n : Injective (algebraMap A B))
    (e : ∀ p, ∃ q, f p = eval₂Hom ι (z ∘ I) q) (h1 : RingHom.ker (eval₂Hom ι z) ≤ Ideal.span {g ∈ range r | eval₂Hom ι z g = 0})
    (h2 : ∀ b, X (I b) ∈ range r) : w121925 ι z r a := fun j => by
  let v : MvPolynomial κ C → κ → B := fun g i => algebraMap A B (eval₂Hom ι z (pderiv i g))
  let W := Submodule.span B (range fun l => v (r l))
  let ψ : MvPolynomial κ C →+* TrivSqZeroExt B ((κ → B) ⧸ W) := eval₂Hom ((inlHom _ _).comp ((algebraMap A B).comp ι))
    fun i => inl (algebraMap A B (z i)) + inr (W.mkQ (Pi.single i 1))
  have p : ∀ g, (ψ g).fst = algebraMap A B (eval₂Hom ι z g) ∧ (ψ g).snd = W.mkQ (v g) := fun g => by
    induction g using MvPolynomial.induction_on with
    | C c => exact ⟨by simp [ψ], by simp [ψ, v, ← Pi.zero_def]⟩
    | add p q a b => exact ⟨by simp only [map_add, fst_add, a, b], by
        rw [map_add, snd_add, a.2, b.2, ← map_add]; exact congrArg _ (funext fun i => by simp [v])⟩
    | mul_X p i a =>
      have : ψ (X i) = inl (algebraMap A B (z i)) + inr (W.mkQ (Pi.single i 1)) := eval₂Hom_X' _ _ i
      refine ⟨by simp [a.1, this], ?_⟩
      rw [map_mul, snd_mul, a.1, a.2, this, op_smul_eq_smul]
      simp only [snd_add, fst_add, snd_inl, snd_inr, fst_inl, fst_inr, add_zero, zero_add]
      rw [← map_smul, ← map_smul, ← map_add]
      refine congrArg _ (funext fun k => ?_)
      by_cases t : i = k
      · subst t; simp [v, Algebra.smul_def]
      · simp [v, t, Ne.symm t, Algebra.smul_def]
  have w : ∀ g ∈ range r, (ψ g).snd = 0 := fun _ ⟨l, t⟩ =>
    (p _).2.trans ((Submodule.Quotient.mk_eq_zero W).2 (Submodule.subset_span ⟨l, congrArg v t⟩))
  let φ := RingHom.liftOfSurjective _ s ⟨ψ, h1.trans (Ideal.span_le.2 fun g t =>
    TrivSqZeroExt.ext ((p g).1.trans ((congrArg _ t.2).trans (map_zero _))) (w g t.1))⟩
  have q : ∀ g, φ (eval₂Hom ι z g) = ψ g := RingHom.liftOfSurjective_comp_apply _ s _
  have w087246 : ∀ x, (φ x).fst = algebraMap A B x := s.forall.2 fun g => (congrArg _ (q g)).trans (p g).1
  let χ : B →+* _ := IsLocalization.Away.lift a (g := φ) (isUnit_iff_isUnit_fst.2 ((w087246 a).symm ▸ IsLocalization.Away.algebraMap_isUnit a))
  have c : ∀ x, χ (algebraMap A B x) = φ x := IsLocalization.Away.lift_eq a _
  let := ((algebraMap A B).comp f).toAlgebra
  let := ((inlHom B ((κ → B) ⧸ W)).comp ((algebraMap A B).comp f)).toAlgebra
  have : Algebra.FormallyUnramified P B := u
  have k : φ.comp (eval₂Hom ι (z ∘ I)) = (inlHom _ _).comp ((algebraMap A B).comp (eval₂Hom ι (z ∘ I))) := ringHom_ext
    (fun c => TrivSqZeroExt.ext (w087246 _) (by simpa [ψ] using congrArg snd (q (.C c))))
    fun b => TrivSqZeroExt.ext (w087246 _) (by simpa using (congrArg snd (q (X (I b)))).trans (w _ (h2 b)))
  have t := Algebra.FormallyUnramified.ext' (R := P) (fstHom B B ((κ → B) ⧸ W)).toRingHom ⟨2, by
      rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
      exact fun x (u : x.fst = 0) y (u' : y.fst = 0) => TrivSqZeroExt.ext (by simp [u]) (by simp [u, u'])⟩
    ⟨χ, fun x => (c _).trans ((e x).elim fun y t => ((congrArg φ t).trans (DFunLike.congr_fun k y)).trans
      (congrArg (fun x => inl (algebraMap A B x)) t.symm))⟩ ⟨inlHom _ _, fun _ => rfl⟩
    (DFunLike.congr_fun (IsLocalization.ringHom_ext (.powers a) (j := (fstHom B B _).toRingHom.comp χ) (k := RingHom.id B)
      (RingHom.ext fun x => (congrArg fst (c x)).trans (w087246 x))))
  obtain ⟨⟨_, N, rfl⟩, m⟩ := multiple_mem_span_of_mem_localization_span (.powers a) B _ (v (X j)) ((Submodule.Quotient.mk_eq_zero W).1
    ((p _).2.symm.trans (congrArg snd ((q _).symm.trans ((c _).symm.trans (DFunLike.congr_fun t _))))))
  obtain ⟨x, m⟩ := (Submodule.mem_span_range_iff_exists_fun A).1 m
  refine ⟨N, x, fun i => n ?_⟩
  have := congrFun m i
  simp only [Finset.sum_apply, Pi.smul_apply, Submonoid.smul_def, v, pderiv_X] at this
  simp only [Algebra.smul_def] at this
  simp only [map_sum, map_mul, mul_comm _ (algebraMap A B (x _)), this]
  by_cases t : i = j
  · subst t; simp
  · simp [t, Ne.symm t]
theorem w121925.w420516 (h : w121925 ι z r a) (h1 : ∀ l, eval₂Hom ι z (r l) = 0 ∨ ∃ b, r l = X (I b)) :
    ((algebraMap A B).comp (eval₂Hom ι (z ∘ I))).FormallyUnramified := by
  let := ((algebraMap A B).comp (eval₂Hom ι (z ∘ I))).toAlgebra
  let D := KaehlerDifferential.D (MvPolynomial τ C) B
  have u := IsLocalization.Away.algebraMap_isUnit (S := B) a
  have p : ∀ g, D (algebraMap A B (eval₂Hom ι z g)) = ∑ i, algebraMap A B (eval₂Hom ι z (pderiv i g)) • D (algebraMap A B (z i)) :=
    fun g => by
      induction g using MvPolynomial.induction_on with
      | C c => simpa [RingHom.algebraMap_toAlgebra] using D.map_algebraMap (.C c)
      | add p q a b => simp only [map_add, a, b, add_smul, Finset.sum_add_distrib]
      | mul_X p i a =>
        simp only [map_mul, Derivation.leibniz, a, map_add, add_smul, Finset.sum_add_distrib, smul_eq_mul, Finset.smul_sum, mul_smul,
          eval₂Hom_X', pderiv_X]
        congr 1
        rw [Finset.sum_eq_single i (fun k _ t => by simp [t.symm]) (by simp)]
        simp
  have w : ∀ j, D (algebraMap A B (z j)) = 0 := fun j => by
    obtain ⟨N, x, e⟩ := h j
    have : ∑ i, algebraMap A B (∑ l, eval₂Hom ι z (pderiv i (r l)) * x l) • D (algebraMap A B (z i)) = 0 := by
      simp only [map_sum, map_mul, Finset.sum_smul, mul_comm _ (algebraMap A B (x _)), mul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [← Finset.smul_sum, ← p]
      rcases h1 l with t | ⟨b, t⟩
      · simp [-coe_eval₂Hom, t]
      · rw [t, show D _ = 0 by simpa [RingHom.algebraMap_toAlgebra] using D.map_algebraMap (X b), smul_zero]
    simp only [e] at this
    rw [Finset.sum_eq_single j (fun k _ t => by simp [t]) (by simp), Pi.single_eq_same, mul_one, map_pow] at this
    exact (u.pow N).smul_eq_zero.1 this
  have w247127 : ∀ x, D (algebraMap A B x) = 0 := s.forall.2 fun g => by simp only [p, w, smul_zero, Finset.sum_const_zero]
  refine ⟨Submodule.subsingleton_iff B |>.1 (subsingleton_of_bot_eq_top (eq_top_iff.2 ((KaehlerDifferential.span_range_derivation _ _).ge.trans
    (Submodule.span_le.2 ?_))))⟩
  rintro _ ⟨b, rfl⟩
  obtain ⟨N, x, e⟩ := IsLocalization.Away.surj a b
  have := congrArg D e
  rw [← map_pow, Derivation.leibniz, w247127, w247127, smul_zero, zero_add, map_pow] at this
  exact (u.pow N).smul_eq_zero.1 this
omit [DecidableEq κ] in
theorem w043178 [Finite τ] (a : A) [IsLocalization.Away a B] (h : (RingHom.ker (eval₂Hom ι z)).FG) :
    ((algebraMap A B).comp (eval₂Hom ι (z ∘ I))).FinitePresentation := by
  refine .of_comp_finiteType MvPolynomial.C ?_ (RingHom.finiteType_algebraMap.2 inferInstance)
  rw [RingHom.comp_assoc, eval₂Hom_comp_C, ← eval₂Hom_comp_C ι z]
  exact (RingHom.finitePresentation_algebraMap.2 (IsLocalization.Away.finitePresentation a)).comp
    ((RingHom.FinitePresentation.of_surjective _ s h).comp (RingHom.finitePresentation_algebraMap.2 inferInstance))

end w399838.M.w321247
