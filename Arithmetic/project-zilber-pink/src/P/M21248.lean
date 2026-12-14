import Mathlib

set_option autoImplicit false
noncomputable section
namespace w399838.Z.w891315
open MvPolynomial

variable {Ω σ ι κ : Type} [Field Ω] (K : Subfield Ω)
theorem v485645 {R : Type} [CommRing R] {f : R →+* Ω} (inj : Function.Injective f) (q : Ideal R) [q.IsPrime] :
    ∃ w : ValuationSubring Ω, ∀ b, f b ∈ w ∧ (w.valuation (f b) < 1 ↔ b ∈ q) := by
  have u : ∀ y : q.primeCompl, IsUnit (f y) := fun y => Ne.isUnit ((map_ne_zero_iff f inj).2 fun z => y.2 (z ▸ q.zero_mem))
  obtain ⟨w, h, l⟩ := IsLocalRing.exists_factor_valuationRing (IsLocalization.lift (S := Localization.AtPrime q) u)
  refine ⟨w, fun b => ?_⟩
  rw [← IsLocalization.lift_eq (S := Localization.AtPrime q) u, ← IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime q) q]
  exact ⟨h _, (w.valuation_lt_one_iff ⟨_, h _⟩).symm.trans (not_congr ⟨l.map_nonunit _, fun a => a.map (RingHom.codRestrict _ w.toSubring h)⟩)⟩
def w639849 (S : Subring (Ω × Ω)) : Prop := (∀ b, (0, b) ∈ S → b = 0) ∧ ∀ c ∈ K, (c, c) ∈ S
theorem w779923 {R : Type} [CommRing R] {S : Subring (Ω × Ω)} (f : R →+* Ω) {η y : σ → Ω} (h : ∀ j, (η j, y j) ∈ S) (P : MvPolynomial σ R)
    (c : ∀ m, (f (P.coeff m), f (P.coeff m)) ∈ S) : (eval₂ f η P, eval₂ f y P) ∈ S := by
  convert eval₂_mem (f := f.prod f) (p := P) (fun m _ => c m) h using 1
  exact Prod.ext (eval₂_comp_left (RingHom.fst Ω Ω) (f.prod f) (fun i => (η i, y i)) P).symm
    (eval₂_comp_left (RingHom.snd Ω Ω) (f.prod f) (fun i => (η i, y i)) P).symm
theorem opt {R : Type} [CommRing R] (f : MvPolynomial σ ℤ →+* R) (z : R) (Q : MvPolynomial (Option σ) ℤ) :
    (optionEquivLeft ℤ σ Q).eval₂ f z = aeval (fun o : Option σ => o.elim z fun i => f (X i)) Q ∧
      (optionEquivLeft ℤ σ Q).derivative = optionEquivLeft ℤ σ (pderiv none Q) := by
  induction Q using induction_on with
  | C a => simp [show Polynomial.eval₂ f z a = a from map_intCast (Polynomial.eval₂RingHom f z) a]
  | add p q u v => simp [u, v, Polynomial.eval₂_add]
  | mul_X p i u => cases i <;> simp [u, optionEquivLeft_X_none, optionEquivLeft_X_some, mul_comm]
variable [IsAlgClosed Ω]
theorem w585816 {D C : Type} [CommRing D] [IsDomain D] [CommRing C] [IsDomain C] [Algebra D C] [Algebra.IsIntegral D C] {χ : D →+* Ω}
    (h : Function.Injective χ) (h' : Function.Injective (algebraMap D C)) : ∃ χ' : C →+* Ω, ∀ d, χ' (algebraMap D C d) = χ d := by
  let := χ.toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective D Ω).2 h
  have := (faithfulSMul_iff_algebraMap_injective D C).2 h'
  let l : C →ₐ[D] Ω := IsAlgClosed.lift
  exact ⟨l.toRingHom, l.commutes⟩
theorem ext {D C : Type} [CommRing D] [CommRing C] [IsDomain C] [Algebra D C] [Algebra.IsIntegral D C] (χ : D →+* Ω)
    (h : RingHom.ker (algebraMap D C) ≤ RingHom.ker χ) : ∃ χ' : C →+* Ω, ∀ d, χ' (algebraMap D C d) = χ d := by
  have := RingHom.ker_isPrime χ
  obtain ⟨q, _, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain _ h
  obtain ⟨l, k⟩ := w585816 (C := C ⧸ q) (RingHom.lift_injective_of_ker_le_ideal _ e.le e.ge) Ideal.algebraMap_quotient_injective
  exact ⟨l.comp (Ideal.Quotient.mk q), fun d => k (Ideal.Quotient.mk _ d)⟩
theorem spec {ξ x : ι → Ω} (h : ∀ P : MvPolynomial ι K, aeval ξ P = 0 → aeval x P = 0) : ∃ S, w639849 K S ∧ (∀ i, (ξ i, x i) ∈ S) ∧
    ∀ z (d : MvPolynomial ι K), aeval x d ≠ 0 → (aeval (R := K) ξ).toRingHom.IsIntegralElem (aeval ξ d * z) → ∃ y, (z, y) ∈ S := by
  let := (aeval (R := K) ξ).toRingHom.toAlgebra
  obtain ⟨χ, e⟩ := ext (C := integralClosure (MvPolynomial ι K) Ω) (aeval (R := K) x).toRingHom fun P u => h P (congrArg Subtype.val u)
  let S : Subring (Ω × Ω) :=
    { carrier := {u | ∃ c d, χ d ≠ 0 ∧ d.1 * u.1 = c.1 ∧ χ d * u.2 = χ c}
      mul_mem' := by
        rintro u v ⟨c, d, n, a, b⟩ ⟨c', d', n', a', b'⟩
        exact ⟨c * c', d * d', by simp [n, n'], by simp [← a, ← a', mul_mul_mul_comm], by simp [← b, ← b', mul_mul_mul_comm]⟩
      one_mem' := ⟨1, 1, by simp⟩
      add_mem' := by
        rintro u v ⟨c, d, n, a, b⟩ ⟨c', d', n', a', b'⟩
        exact ⟨c * d' + c' * d, d * d', by simp [n, n'], by simp [← a, ← a']; ring, by simp [← b, ← b']; ring⟩
      zero_mem' := ⟨0, 1, by simp⟩
      neg_mem' := by
        rintro u ⟨c, d, n, a, b⟩
        exact ⟨-c, d, n, by simp [← a], by simp [← b]⟩ }
  have m : ∀ P : MvPolynomial ι K, (aeval ξ P, aeval x P) ∈ S := fun P =>
    ⟨algebraMap _ _ P, 1, by simp, one_mul _, by rw [map_one, one_mul, e]; rfl⟩
  refine ⟨S, ⟨fun b ⟨c, d, n, a, k⟩ => ?_, fun c u => by have := m (C ⟨c, u⟩); rwa [aeval_C, aeval_C] at this⟩, fun i => by simpa using m (X i), fun z d n i =>
    ⟨_, ⟨_, i⟩, algebraMap _ _ d, (e d).trans_ne n, rfl, mul_div_cancel₀ _ ((e d).trans_ne n)⟩⟩
  rwa [show c = 0 from Subtype.ext (a.symm.trans (mul_zero _)), map_zero, mul_eq_zero_iff_left n] at k
theorem gen {t : ι → Ω} (h : AlgebraicIndependent K t) (x : ι → K) : ∃ S, w639849 K S ∧ (∀ i, (t i, (x i).1) ∈ S) ∧
    ∀ (F : Polynomial Ω), ∀ a ∈ K, ∀ b, (F.eval a, 0) ∈ S → (F.derivative.eval a, b) ∈ S → b ≠ 0 → ∃ r, F.eval r = 0 ∧ (r, a) ∈ S := by
  have := RingHom.ker_isPrime (eval x)
  obtain ⟨V, hV⟩ := v485645 (f := (aeval (R := K) t).toRingHom) h (RingHom.ker (eval x))
  have k : ∀ c ∈ K, V.valuation c ≤ 1 ∧ (V.valuation c < 1 → c = 0) := fun c u => by
    have := hV (C ⟨c, u⟩)
    rw [show (aeval (R := K) t).toRingHom (C ⟨c, u⟩) = c from aeval_C _ _, RingHom.mem_ker, eval_C] at this
    exact ⟨(V.valuation_le_one_iff _).2 this.1, fun l => congrArg Subtype.val (this.2.1 l)⟩
  have m : ∀ a b : Ω, V.valuation a ≤ 1 → V.valuation b < 1 → V.valuation (a * b) < 1 := fun a b u v =>
    (map_mul _ a b).trans_lt ((mul_le_of_le_one_left' u).trans_lt v)
  let S : Subring (Ω × Ω) :=
    { carrier := {u | u.2 ∈ K ∧ V.valuation (u.1 - u.2) < 1}
      mul_mem' := by
        rintro u v ⟨a, b⟩ ⟨a', b'⟩
        refine ⟨mul_mem a a', ?_⟩
        convert V.valuation.map_add_lt (V.valuation.map_add_lt (m _ _ (k _ a).1 b') (m _ _ (k _ a').1 b)) (m _ _ b.le b') using 2
        simp only [Prod.fst_mul, Prod.snd_mul]; ring
      one_mem' := ⟨one_mem K, by simp⟩
      add_mem' := by
        rintro u v ⟨a, b⟩ ⟨a', b'⟩
        exact ⟨add_mem a a', by simpa only [Prod.fst_add, Prod.snd_add, add_sub_add_comm] using V.valuation.map_add_lt b b'⟩
      zero_mem' := ⟨zero_mem K, by simp⟩
      neg_mem' := by
        rintro u ⟨a, b⟩
        exact ⟨neg_mem a, by rwa [Prod.fst_neg, Prod.snd_neg, neg_sub_neg, V.valuation.map_sub_swap]⟩ }
  refine ⟨S, ⟨fun b u => (k b u.1).2 (by simpa using u.2), fun c u => ⟨u, by simp⟩⟩, fun i => ⟨(x i).2, by
    have : V.valuation (aeval t (X i - C (x i))) < 1 := (hV _).2.2 (by simp)
    rwa [map_sub, aeval_X, aeval_C] at this⟩, fun F a u b h0 h1 w277002 => by_contra fun n => w277002 ((k b h1.1).2 ?_)⟩
  have z : F.eval a ≠ 0 := fun z => n ⟨a, z, u, by simp⟩
  have l : F.derivative.eval a / F.eval a ∈ V := (IsAlgClosed.splits F).eval_derivative_div_eval_of_ne_zero z ▸ multiset_sum_mem _ fun w v => by
    obtain ⟨r, v', rfl⟩ := Multiset.mem_map.1 v
    rw [← V.valuation_le_one_iff, one_div, map_inv₀, V.valuation.map_sub_swap]
    exact inv_le_one_of_one_le₀ (not_lt.1 fun y => n ⟨r, Polynomial.isRoot_of_mem_roots v', u, y⟩)
  have := V.valuation.map_sub_lt (m _ _ ((V.valuation_le_one_iff _).2 l) h0.2) h1.2
  simpa [z] using this

end w399838.Z.w891315
