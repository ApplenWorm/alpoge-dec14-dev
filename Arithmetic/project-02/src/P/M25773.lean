module
public import P.M45519
public import P.M38419

@[expose] public section

noncomputable section
namespace w387988.w430892.w736963
open MvPolynomial w439130.V.w618655

variable {E Ω ι : Type} [Field E] [Field Ω] [Algebra E Ω]

theorem w391324 (W : ι → Ω) (x : ι → E) (hWx : w309589 E W x) :
    ∃ (A : Subalgebra E Ω) (φ : A →ₐ[E] E) (hW : ∀ i, W i ∈ A), (∀ i, φ ⟨W i, hW i⟩ = x i) ∧
      (∀ a : A, φ a ≠ 0 → IsUnit a) ∧
      ∀ a : A, ∃ t s : MvPolynomial ι E, aeval x s ≠ 0 ∧ (a : Ω) * aeval W s = aeval W t ∧
        φ a * aeval x s = aeval x t := by
  classical
  let w353206 : MvPolynomial ι E →ₐ[E] E := aeval x
  let w059637 : MvPolynomial ι E →ₐ[E] Ω := aeval W
  let P : Ideal (MvPolynomial ι E) := RingHom.ker w353206.toRingHom
  have : P.IsPrime := RingHom.ker_isPrime _
  have hxu : ∀ s : P.primeCompl, IsUnit (w353206 s) := fun s => Ne.isUnit fun h => s.2 (RingHom.mem_ker.2 h)
  have w527015 : ∀ s : P.primeCompl, IsUnit (w059637 s) := fun s => Ne.isUnit fun h => s.2 (RingHom.mem_ker.2 (hWx _ h))
  let Lp := Localization.AtPrime P
  let w271016 : Lp →ₐ[E] Ω := IsLocalization.liftAlgHom w527015
  let lx : Lp →ₐ[E] E := IsLocalization.liftAlgHom hxu
  have w993194 : ∀ (t : MvPolynomial ι E) (s : P.primeCompl) (v : Ω),
      w271016 (IsLocalization.mk' Lp t s) = v ↔ w059637 t = w059637 s * v := fun t s v => IsLocalization.lift_mk'_spec _ _ _ _
  have w246520 : ∀ (t : MvPolynomial ι E) (s : P.primeCompl) (v : E),
      lx (IsLocalization.mk' Lp t s) = v ↔ w353206 t = w353206 s * v := fun t s v => IsLocalization.lift_mk'_spec _ _ _ _
  let A : Subalgebra E Ω := w271016.range
  let rr : Lp →+* A := (w271016.rangeRestrict : Lp →+* A)
  have w227885 : Function.Surjective rr := w271016.rangeRestrict_surjective
  let w796860 : Lp →+* E := lx
  have w441061 : RingHom.ker rr ≤ RingHom.ker w796860 := by
    intro z hz
    rw [RingHom.mem_ker] at hz ⊢
    obtain ⟨⟨t, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl z
    have h0 : w271016 (IsLocalization.mk' Lp t s) = 0 := congrArg Subtype.val hz
    rw [w993194, mul_zero] at h0
    exact (w246520 t s 0).2 (by rw [mul_zero]; exact hWx _ h0)
  let w787475 : A →+* E := rr.liftOfSurjective w227885 ⟨w796860, w441061⟩
  have w078812 : ∀ z, w787475 (rr z) = lx z := fun z => rr.liftOfSurjective_comp_apply w227885 ⟨w796860, w441061⟩ z
  have w246726 : ∀ p, (rr (algebraMap _ Lp p) : Ω) = w059637 p := fun p => IsLocalization.lift_eq _ _
  have w493489 : ∀ p, w787475 (rr (algebraMap _ Lp p)) = w353206 p := fun p => (w078812 _).trans (IsLocalization.lift_eq _ _)
  have hcomm : ∀ e : E, w787475 (algebraMap E A e) = e := fun e => by
    have h : algebraMap E A e = rr (algebraMap _ Lp (C e)) := Subtype.ext (by rw [w246726]; simp [w059637])
    rw [h, w493489]
    simp [w353206]
  obtain ⟨φ, hφ⟩ : ∃ φ : A →ₐ[E] E, ∀ z, φ z = w787475 z := ⟨{ toRingHom := w787475, commutes' := hcomm }, fun _ => rfl⟩
  have hW : ∀ i, W i ∈ A := fun i => by rw [← show (rr (algebraMap _ Lp (X i)) : Ω) = W i by rw [w246726]; simp [w059637]]; exact (rr _).2
  refine ⟨A, φ, hW, fun i => ?_, fun a ha => ?_, fun a => ?_⟩
  · have e : (⟨W i, hW i⟩ : A) = rr (algebraMap _ Lp (X i)) := Subtype.ext (by rw [w246726]; simp [w059637])
    rw [hφ, e, w493489]
    simp [w353206]
  · obtain ⟨y, rfl⟩ := w227885 a
    obtain ⟨⟨t, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl y
    rw [hφ, w078812] at ha
    have ht : t ∈ P.primeCompl := fun ht =>
      ha ((w246520 t s 0).2 (by rw [mul_zero]; exact RingHom.mem_ker.1 ht))
    exact ((IsLocalization.AtPrime.isUnit_mk'_iff Lp P t s).2 ht).map rr
  · obtain ⟨y, rfl⟩ := w227885 a
    obtain ⟨⟨t, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl y
    refine ⟨t, s, s.2 ∘ fun h => RingHom.mem_ker.2 h, ?_, ?_⟩
    · have h := (w993194 t s (w271016 (IsLocalization.mk' Lp t s))).1 rfl
      rw [mul_comm] at h
      exact h.symm
    · rw [hφ, w078812]
      have h := (w246520 t s (lx (IsLocalization.mk' Lp t s))).1 rfl
      rw [mul_comm] at h
      exact h.symm

theorem w998506 [CharZero E] {e : ℕ} {T : Finset ι} {W : ι → Ω} {x : ι → E} (h : w206673 e W T x)
    (hind : AlgebraicIndependent E fun t : T => W t) {A : Subalgebra E Ω} (φ : A →ₐ[E] E)
    (hloc : ∀ a : A, ∃ t s : MvPolynomial ι E, aeval x s ≠ 0 ∧ (a : Ω) * aeval W s = aeval W t ∧
      φ a * aeval x s = aeval x t) (a : A) (hsize : w854558 e (fun t : T => W t) (a : Ω)) (h0 : (a : Ω) ≠ 0) :
    φ a ≠ 0 := by
  obtain ⟨t, s, hs, hW, hx⟩ := hloc a
  have ht := h.w765690 hind t s hs hW hsize h0
  intro hφ
  rw [hφ, zero_mul] at hx
  exact ht hx.symm

theorem v230108 [IsAlgClosed E] {ν : Type} (A : Subalgebra E Ω) (φ : A →ₐ[E] E)
    (hunit : ∀ a : A, φ a ≠ 0 → IsUnit a) (η : ν → Ω) (R : ν → Polynomial A)
    (hR : ∀ l, (R l).eval₂ (algebraMap A Ω) (η l) = 0) (hlead : ∀ l, φ (R l).leadingCoeff ≠ 0) :
    ∃ (A' : Subalgebra E Ω) (hA : A ≤ A') (φ' : A' →ₐ[E] E) (_ : ∀ l, η l ∈ A'),
      ∀ a : A, φ' ⟨a, hA a.2⟩ = φ a := by
  classical
  have hint : ∀ l, IsIntegral A (η l) := by
    intro l
    obtain ⟨u, hu⟩ := hunit _ (hlead l)
    refine ⟨Polynomial.C (↑u⁻¹ : A) * R l,
      Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [← hu, Units.inv_mul]), ?_⟩
    rw [Polynomial.eval₂_mul, hR l, mul_zero]
  let S' : Subalgebra A Ω := Algebra.adjoin A (Set.range η)
  have hS' : ∀ y : S', IsIntegral A (y : Ω) := fun y =>
    (mem_integralClosure_iff A Ω).1 (Algebra.adjoin_le (Set.range_subset_iff.2 fun l =>
      (mem_integralClosure_iff A Ω).2 (hint l)) y.2)
  obtain ⟨ψ, hψ, -⟩ := w387988.w430892.w100154.v973109 (R := A) (S := S') (F := Ω) (L := E)
    (fun _ _ h => Subtype.ext h) S'.val 1 one_ne_zero (fun y => ⟨0, by simpa using hS' y⟩) φ.toRingHom
    (by simp)
  let A' : Subalgebra E Ω := S'.restrictScalars E
  have hA : A ≤ A' := fun a ha => (Subalgebra.mem_restrictScalars E).2 (S'.algebraMap_mem ⟨a, ha⟩)
  let f : A' →+* S' := RingHom.codRestrict (A'.val : A' →+* Ω) S' fun z => (Subalgebra.mem_restrictScalars E).1 z.2
  have w741467 : ∀ a : A, f ⟨a, hA a.2⟩ = algebraMap A S' a := fun a => Subtype.ext rfl
  have w293929 : ∀ a : A, ψ (algebraMap A S' a) = φ a := fun a => RingHom.congr_fun hψ a
  let φ' : A' →ₐ[E] E :=
    { toRingHom := ψ.comp f
      commutes' := fun e => by
        have h : f (algebraMap E A' e) = algebraMap A S' (algebraMap E A e) := Subtype.ext rfl
        change ψ (f _) = e
        rw [h, w293929, φ.commutes]
        rfl }
  refine ⟨A', hA, φ', fun l => (Subalgebra.mem_restrictScalars E).2 (Algebra.subset_adjoin ⟨l, rfl⟩), fun a => ?_⟩
  change ψ (f _) = φ a
  rw [w741467, w293929]

end w387988.w430892.w736963
