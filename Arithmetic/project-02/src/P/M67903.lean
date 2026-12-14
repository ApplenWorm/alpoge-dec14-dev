import P.M72380

namespace w439130.w893729.w052580.w844756
open MvPolynomial w614923

variable {A S T ι : Type} [CommRing A] [CommRing S] [CommRing T] [Algebra A S] [Algebra A T] [Fintype ι] [DecidableEq ι]

structure v209447 (u : ι → S) (d : ι → Derivation A S S) : Prop where
  smooth : Algebra.Smooth A S
  dual : ∀ i j, d i (u j) = if i = j then 1 else 0
  ext : ∀ (M : Type) [AddCommGroup M] [Module A M] [Module S M] [IsScalarTower A S M] (D : Derivation A S M),
    (∀ i, D (u i) = 0) → D = 0

variable {u : ι → S} {d : ι → Derivation A S S}

theorem v209447.v113546 (h : v209447 u d) {M : Type} [AddCommGroup M] [Module A M] [Module S M] [IsScalarTower A S M]
    (D : Derivation A S M) (s : S) : D s = ∑ i, d i s • D (u i) := by
  have e : ∀ s, (∑ i, (LinearMap.toSpanSingleton S M (D (u i))).compDer (d i)) s = ∑ i, d i s • D (u i) := fun s => by
    have := map_sum (Derivation.coeFnAddMonoidHom (R := A) (A := S) (M := M))
      (fun i => (LinearMap.toSpanSingleton S M (D (u i))).compDer (d i)) Finset.univ
    exact (congr($this s)).trans (Finset.sum_apply _ _ _)
  have := h.ext M (D - ∑ i, (LinearMap.toSpanSingleton S M (D (u i))).compDer (d i)) fun j => by
    rw [Derivation.sub_apply, e]; simp [h.dual]
  have := congr($this s)
  rwa [Derivation.sub_apply, e, Derivation.zero_apply, sub_eq_zero] at this

theorem v209447.v508129 (h : v209447 u d) : (aeval u : MvPolynomial ι A →ₐ[A] S).toRingHom.Etale := by
  algebraize [(aeval u : MvPolynomial ι A →ₐ[A] S).toRingHom]
  have := h.smooth
  have hX : ∀ i, algebraMap (MvPolynomial ι A) S (X i) = u i := fun i => aeval_X u i
  have h1 : Algebra.FormallyUnramified (MvPolynomial ι A) S := by
    constructor
    have := h.ext _ ((KaehlerDifferential.D (MvPolynomial ι A) S).restrictScalars A) fun i => by
      rw [← hX]; exact (KaehlerDifferential.D (MvPolynomial ι A) S).map_algebraMap _
    rw [← Submodule.subsingleton_iff S, ← subsingleton_iff_bot_eq_top, ← KaehlerDifferential.span_range_derivation,
      eq_comm, Submodule.span_eq_bot]
    rintro _ ⟨s, rfl⟩
    exact congr($this s)
  have h2 : Algebra.FormallySmooth (MvPolynomial ι A) S := by
    refine .of_comp_surjective fun C _ _ I hI f => ?_
    algebraize [(algebraMap (MvPolynomial ι A) C).comp (algebraMap A (MvPolynomial ι A))]
    obtain ⟨g, hg⟩ := Algebra.FormallySmooth.comp_surjective _ _ I hI (f.restrictScalars A)
    replace hg : ∀ s, Ideal.Quotient.mk I (g s) = f s := fun s => congr($hg s)
    let ε : ι → C := fun i => algebraMap (MvPolynomial ι A) C (X i) - g (u i)
    have hε : ∀ i, ε i ∈ I := fun i => by
      rw [← Ideal.Quotient.eq, hg, ← hX, f.commutes]; rfl
    let E : S → C := fun s => ∑ i, g (d i s) * ε i
    have hE : ∀ s, E s ∈ I := fun s => I.sum_mem fun i _ => I.mul_mem_left _ (hε i)
    have w238992 : ∀ s t, E s * E t = 0 := fun s t => ((pow_two I).symm.trans hI).le (Ideal.mul_mem_mul (hE s) (hE t))
    let g' : S →ₐ[A] C :=
      { toFun := fun s => g s + E s
        map_one' := by simp [E]
        map_zero' := by simp [E]
        map_add' := fun s t => by simp only [E, map_add, add_mul, Finset.sum_add_distrib]; ring
        map_mul' := fun s t => by
          have : E (s * t) = g s * E t + g t * E s := by
            simp only [E, Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib,
              Finset.mul_sum, mul_assoc]
          rw [this, map_mul]; linear_combination -w238992 s t
        commutes' := fun a => by simp [E] }
    have e : g'.comp (aeval u) = IsScalarTower.toAlgHom A (MvPolynomial ι A) C := by
      ext i
      simp [g', E, h.dual, ε]
    refine ⟨{ __ := g', commutes' x := congr($e x) }, AlgHom.ext fun s => ?_⟩
    change Ideal.Quotient.mk I (g s + E s) = f s
    rw [map_add, hg, Ideal.Quotient.eq_zero_iff_mem.mpr (hE s), add_zero]
  exact ⟨.of_formallyUnramified_and_formallySmooth, .of_restrict_scalars_finitePresentation A _ _⟩

variable (T) in
theorem v209447.v973109 (h : v209447 u d) [Algebra S T] [IsScalarTower A S T] [Algebra.Etale S T] :
    ∃ d' : ι → Derivation A T T, v209447 (fun i => algebraMap S T (u i)) d' ∧
      ∀ i s, d' i (algebraMap S T s) = algebraMap S T (d i s) := by
  choose d' hd using fun i => w528411 T (d i)
  have := h.smooth
  refine ⟨d', ⟨.comp A S T, fun i j => by rw [hd, h.dual]; split_ifs <;> simp, fun M _ _ _ _ D hD => ?_⟩, hd⟩
  let : Module S M := Module.compHom M (algebraMap S T)
  have e : ∀ (s : S) (m : M), s • m = algebraMap S T s • m := fun _ _ => rfl
  have : IsScalarTower S T M := ⟨fun s t m => by rw [e, Algebra.smul_def, mul_smul]⟩
  have : IsScalarTower A S M := ⟨fun s t m => by
    rw [e, e, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def, smul_assoc]⟩
  have := h.ext M (D.compAlgebraMap S) hD
  exact w836126 S D fun s => congr($this s)

theorem v209447.change (h : v209447 u d) (y : ι → S) (hy : IsUnit (Matrix.of fun i j => d j (y i)).det) :
    ∃ d' : ι → Derivation A S S, v209447 y d' := by
  set J := Matrix.of fun i j => d j (y i) with w513829
  refine ⟨fun i => ∑ l, J⁻¹ l i • d l, h.smooth, fun i j => ?_, fun M _ _ _ _ D hD => h.ext M D fun i => ?_⟩
  · have := map_sum (Derivation.coeFnAddMonoidHom (R := A) (A := S) (M := S)) (fun l => J⁻¹ l i • d l) Finset.univ
    refine ((congr($this (y j))).trans (Finset.sum_apply _ _ _)).trans ?_
    have e := congr($(J.mul_nonsing_inv hy) j i)
    rw [Matrix.mul_apply, Matrix.one_apply] at e
    rw [if_congr eq_comm rfl rfl, ← e]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  · have : ∑ j, J⁻¹ i j • D (y j) = 0 := by simp [hD]
    simp only [h.v113546 D (y _), Finset.smul_sum, smul_smul] at this
    rw [Finset.sum_comm] at this
    simp only [← Finset.sum_smul] at this
    have e : ∀ l, ∑ j, J⁻¹ i j * d l (y j) = if i = l then 1 else 0 := fun l => congr($(J.nonsing_inv_mul hy) i l)
    simpa [e] using this

theorem v209447.v108557 (h : v209447 u d) (y : ι → S) :
    ∃ d' : ι → Derivation A _ _, v209447 (fun i => algebraMap S
      (Localization.Away (Matrix.of fun i j => d j (y i)).det) (y i)) d' := by
  obtain ⟨d', h', e⟩ := h.v973109 (Localization.Away (Matrix.of fun i j => d j (y i)).det)
  refine h'.change _ ?_
  have := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (Matrix.of fun i j => d j (y i)).det)
    (Matrix.of fun i j => d j (y i)).det
  rw [RingHom.map_det] at this
  simp only [e]
  exact this

theorem w865397 [Algebra.Etale A S] :
    v209447 (X : ι → MvPolynomial ι S) fun i => (pderiv i).restrictScalars A := by
  refine ⟨.comp A S _, fun i j => by simp [pderiv_X, Pi.single_apply, eq_comm], fun M _ _ _ _ D hD => ?_⟩
  let : Module S M := Module.compHom M (algebraMap S (MvPolynomial ι S))
  have e : ∀ (s : S) (m : M), s • m = algebraMap S (MvPolynomial ι S) s • m := fun _ _ => rfl
  have : IsScalarTower S (MvPolynomial ι S) M := ⟨fun s t m => by rw [e, Algebra.smul_def, mul_smul]⟩
  have : IsScalarTower A S M := ⟨fun s t m => by
    rw [e, e, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def, smul_assoc]⟩
  have h0 := w842595 (D.compAlgebraMap S)
  refine Derivation.ext fun p => ?_
  induction p using MvPolynomial.induction_on with
  | C a => exact congr($h0 a)
  | add p q hp hq => rw [D.map_add, hp, hq]; simp
  | mul_X p i hp => rw [D.leibniz, hp, hD]; simp

theorem w024250 (h : (aeval u : MvPolynomial ι A →ₐ[A] S).toRingHom.Etale) :
    ∃ d : ι → Derivation A S S, v209447 u d := by
  algebraize [(aeval u : MvPolynomial ι A →ₐ[A] S).toRingHom]
  obtain ⟨d, hd, -⟩ := (w865397 (A := A) (S := A) (ι := ι)).v973109 S
  have hX : ∀ i, algebraMap (MvPolynomial ι A) S (X i) = u i := fun i => aeval_X u i
  simp only [hX] at hd
  exact ⟨d, hd⟩

theorem w904610 {R S R' S' : Type} [CommRing R] [CommRing S] [CommRing R'] [CommRing S'] (f : R →+* S) (p : R →+* R')
    (r : S →+* S') (f' : R' →+* S') (hf : f.Etale) (hp : Function.Surjective p) (hr : Function.Surjective r)
    (e : f'.comp p = r.comp f) (hk : RingHom.ker r ≤ (RingHom.ker p).map f) : f'.Etale := by
  algebraize [f]
  have hk' : (RingHom.ker p).map (algebraMap R S) = RingHom.ker r := by
    refine le_antisymm (Ideal.map_le_iff_le_comap.mpr fun a ha => ?_) hk
    change (r.comp f) a = 0
    rw [← e, RingHom.comp_apply, ha, map_zero]
  have h1 : Algebra.Etale (R ⧸ RingHom.ker p) (S ⧸ (RingHom.ker p).map (algebraMap R S)) :=
    .of_equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor S (RingHom.ker p)).symm
  have h2 := RingHom.Etale.respectsIso.2 _ (RingHom.quotientKerEquivOfSurjective hp).symm
    (RingHom.Etale.respectsIso.1 _ ((Ideal.quotEquivOfEq hk').trans (RingHom.quotientKerEquivOfSurjective hr))
      (RingHom.etale_algebraMap.mpr h1))
  convert h2
  ext a
  obtain ⟨a, rfl⟩ := hp a
  have : (RingHom.quotientKerEquivOfSurjective hp).symm (p a) = Ideal.Quotient.mk _ a :=
    (RingEquiv.symm_apply_eq _).mpr rfl
  refine (congr($e a)).trans ?_
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, this]
  rfl

end w439130.w893729.w052580.w844756
