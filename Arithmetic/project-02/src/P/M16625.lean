import P.M83051

namespace w439130.w902588

open scoped Classical
open Polynomial
open scoped TensorProduct

namespace w364449

private theorem w909998 {K E M : Type} [Field K] [Field E] [Algebra K E]
    [CharZero K] [Algebra.IsAlgebraic K E] [AddCommGroup M] [Module E M]
    (d : Derivation ℤ E M) (h : ∀ c : K, d (algebraMap K E c) = 0) (f : E) : d f = 0 := by
  have hP : ∀ p : K[X], d (aeval f p) = aeval f (derivative p) • d f := by
    intro p
    induction p using Polynomial.induction_on with
    | C c => simp [h]
    | add p q hp hq => simp [hp, hq, add_smul]
    | monomial n c _ =>
      simp only [map_mul, map_pow, aeval_C, aeval_X, Derivation.leibniz, h, smul_zero, add_zero,
        Derivation.leibniz_pow, derivative_mul, derivative_C, zero_mul, derivative_X_pow,
        map_natCast, Nat.add_sub_cancel, zero_add]
      rw [← Nat.cast_smul_eq_nsmul E, smul_smul, smul_smul]
      congr 1
      push_cast
      ring
  have hint : IsIntegral K f := (Algebra.IsAlgebraic.isAlgebraic f).isIntegral
  have hsep : (minpoly K f).Separable :=
    PerfectField.separable_of_irreducible (minpoly.irreducible hint)
  have h0 := hP (minpoly K f)
  rw [minpoly.aeval, map_zero] at h0
  exact (smul_eq_zero.mp h0.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval K f))

private theorem w145607 {k F k' F' : Type} [Field k] [Field F] [Field k'] [Field F']
    [Algebra k F] [Algebra k k'] [Algebra k F'] [Algebra k' F'] [Algebra F F']
    [IsScalarTower k k' F'] [IsScalarTower k F F']
    (hinj : Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k k' F')
      (IsScalarTower.toAlgHom k F F'))) {x : F} (hx : Transcendental k x) :
    Transcendental k' (algebraMap F F' x) := by
  rw [transcendental_iff_injective] at hx ⊢
  let g : k[X] →ₗ[k] F := (aeval x).toLinearMap
  let Φ : k'[X] → F' := fun p => Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k k' F')
    (IsScalarTower.toAlgHom k F F') (LinearMap.lTensor k' g (polyEquivTensor k k' p))
  have hΦ : Function.Injective Φ :=
    hinj.comp ((Module.Flat.lTensor_preserves_injective_linearMap g hx).comp
      (polyEquivTensor k k').injective)
  have heq : ∀ p, Φ p = aeval (algebraMap F F' x) p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [Φ, map_add] at hp hq ⊢; rw [hp, hq]
    | monomial n c =>
      simp [Φ, g, aeval_monomial]
  intro p q hpq
  exact hΦ (by rw [heq, heq]; exact hpq)

private theorem w458437 (hAlg : w028019) (w851231 : w796879)
    {k F k' F' : Type} [Field k] [Field F] [Field k'] [Field F'] [Algebra k F] [Algebra k k']
    [Algebra k F'] [Algebra k' F'] [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F']
    (hF : w030724 k F) (hF' : w030724 k' F') (w855606 : w643451 k F k' F')
    (a : Derivation ℤ F F) (a' : Derivation ℤ k' k') (b : Derivation ℤ k k)
    (hab : ∀ c : k, a (algebraMap k F c) = algebraMap k F (b c))
    (w339526 : ∀ c : k, a' (algebraMap k k' c) = algebraMap k k' (b c)) :
    ∃ A : Derivation ℤ F' F', (∀ f, A (algebraMap F F' f) = algebraMap F F' (a f)) ∧
      ∀ c, A (algebraMap k' F' c) = algebraMap k' F' (a' c) := by
  obtain ⟨x, hx, hfin⟩ := hF.w059386
  have : CharZero k := hF.w734117
  have : CharZero k' := hF'.w734117
  set K0 := IntermediateField.adjoin k {x} with hK0
  have : Algebra.IsAlgebraic K0 F := Algebra.IsAlgebraic.of_finite K0 F
  set x' := algebraMap F F' x with hx'
  have w669801 : Transcendental k' x' := w145607 w855606.2 hx
  set w763331 := IntermediateField.adjoin k' {x'} with w262360
  have hmem : x' ∈ w763331 := IntermediateField.mem_adjoin_simple_self k' x'
  set w214124 : w763331 := ⟨x', hmem⟩ with w996584
  have w966046 : Transcendental k' w214124 := fun h => w669801 (h.algHom w763331.val)
  have htop : IntermediateField.adjoin k' {w214124} = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy : (y : F') ∈ (IntermediateField.adjoin k' {w214124}).map w763331.val := by
      rw [IntermediateField.adjoin_map, Set.image_singleton]
      exact y.2
    obtain ⟨z, hz, hzy⟩ := hy
    have : z = y := Subtype.ext hzy
    exact this ▸ hz
  have : CharZero w763331 := charZero_of_injective_algebraMap (algebraMap k' w763331).injective
  have w218116 : ∀ c ∈ K0, algebraMap F F' c ∈ w763331 := by
    intro c hc
    induction hc using IntermediateField.adjoin_induction with
    | mem c hc =>
      rw [Set.mem_singleton_iff.mp hc]
      exact hmem
    | algebraMap r =>
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply k k' F']
      exact w763331.algebraMap_mem _
    | add c e _ _ hc he => rw [map_add]; exact add_mem hc he
    | inv c _ hc => rw [map_inv₀]; exact inv_mem hc
    | mul c e _ _ hc he => rw [map_mul]; exact mul_mem hc he
  have halg : ∀ f : F, IsAlgebraic w763331 (algebraMap F F' f) := by
    intro f
    obtain ⟨p, hp0, hpf⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K0) f
    let φ : K0 →+* w763331 := ((algebraMap F F').comp (algebraMap K0 F)).codRestrict w763331
      (fun c => w218116 c c.2)
    refine ⟨p.map φ, (Polynomial.map_ne_zero_iff φ.injective).mpr hp0, ?_⟩
    have hcomp : (algebraMap w763331 F').comp φ = (algebraMap F F').comp (algebraMap K0 F) :=
      RingHom.ext fun _ => rfl
    rw [aeval_def, eval₂_map, hcomp, ← hom_eval₂, ← aeval_def, hpf, map_zero]
  have : Algebra.IsAlgebraic w763331 F' := by
    have hle : IntermediateField.adjoin k' (Set.range (algebraMap F F')) ≤
        (algebraicClosure w763331 F').restrictScalars k' := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨f, rfl⟩
      exact mem_algebraicClosure_iff.mpr (halg f)
    refine ⟨fun z => ?_⟩
    have hz : z ∈ (algebraicClosure w763331 F').restrictScalars k' := hle (w855606.1 ▸ trivial)
    exact mem_algebraicClosure_iff.mp hz
  obtain ⟨A1, w739095, w803889⟩ := w851231 k' w763331 w214124 w966046 htop a' 0
  obtain ⟨w528165, w752251, w548881⟩ := w851231 k' w763331 w214124 w966046 htop 0 1
  obtain ⟨A2, hA2, -⟩ := hAlg w763331 F' A1
  obtain ⟨w637033, w427730, -⟩ := hAlg w763331 F' w528165
  set A := A2 + algebraMap F F' (a x) • w637033 with hA
  have w222246 : ∀ c, A (algebraMap k' F' c) = algebraMap k' F' (a' c) := by
    intro c
    rw [IsScalarTower.algebraMap_apply k' w763331 F', hA, Derivation.add_apply, Derivation.smul_apply,
      hA2, w427730, w739095, w752251, Derivation.zero_apply, map_zero, map_zero, smul_zero, add_zero,
      ← IsScalarTower.algebraMap_apply]
  refine ⟨A, ?_, w222246⟩
  set d : Derivation ℤ F F' := A.compAlgebraMap F - (Algebra.linearMap F F').compDer a with hd
  have w112528 : ∀ c : K0, d (algebraMap K0 F c) = 0 := by
    rintro ⟨c, hc⟩
    show d c = 0
    induction hc using IntermediateField.adjoin_induction with
    | mem c hc =>
      rw [Set.mem_singleton_iff.mp hc]
      have h1 : A x' = algebraMap F F' (a x) := by
        have hx0 : x' = algebraMap w763331 F' w214124 := rfl
        rw [hx0, hA, Derivation.add_apply, Derivation.smul_apply, hA2, w427730, w803889, w548881, map_zero,
          map_one, zero_add, smul_eq_mul, mul_one]
      have h2 : A (algebraMap F F' x) = algebraMap F F' (a x) := h1
      simp [hd, Derivation.compAlgebraMap, h2]
    | algebraMap r =>
      have h1 : A (algebraMap F F' (algebraMap k F r)) = algebraMap F F' (a (algebraMap k F r)) := by
        rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply k k' F', w222246, w339526,
          hab, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
      simp [hd, Derivation.compAlgebraMap, h1]
    | add c e _ _ hc he => rw [map_add, hc, he, add_zero]
    | inv c _ hc => rw [Derivation.leibniz_inv, hc, smul_zero]
    | mul c e _ _ hc he => rw [Derivation.leibniz, hc, he, smul_zero, smul_zero, add_zero]
  intro f
  have := w909998 d w112528 f
  simpa [hd, Derivation.compAlgebraMap, sub_eq_zero] using this

end w364449

theorem w797137 : w213676 := by
  intro hAlg w851231 k F k' F' _ _ _ _ _ _ _ _ _ _ _ hF hF' w855606
  have h2 := fun a a' b hab w339526 =>
    w364449.w458437 hAlg w851231 hF hF' w855606 a a' b hab w339526
  refine ⟨fun D => ?_, h2⟩
  obtain ⟨A, hAF, w093010⟩ := h2 (D.restrictScalars ℤ) 0 0 (by simp) (by simp)
  have w671926 : ∀ c : k', A (algebraMap k' F' c) = 0 := fun c => by simp [w093010 c]
  refine ⟨Derivation.mk' ⟨⟨A, A.map_add⟩, fun c z => ?_⟩ (fun u v => A.leibniz u v), ?_⟩
  · simp [Algebra.smul_def, Derivation.leibniz, w671926]
  · intro f
    exact hAF f

end w439130.w902588
