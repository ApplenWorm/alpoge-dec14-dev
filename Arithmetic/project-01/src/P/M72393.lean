module
public import P.M81803
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Localization.Integral

noncomputable section

namespace w439130.w611278

open MvPolynomial

section Primitive

variable {R A : Type*} [CommRing R] [IsDomain R] [CommRing A] [IsDomain A] [Algebra R A]
  [FaithfulSMul R A]

omit [IsDomain R] [IsDomain A] in
private theorem w851275 : FaithfulSMul R (FractionRing A) :=
  (faithfulSMul_iff_algebraMap_injective R (FractionRing A)).mpr <| by
    rw [IsScalarTower.algebraMap_eq R A (FractionRing A)]
    exact (IsFractionRing.injective A (FractionRing A)).comp
      (FaithfulSMul.algebraMap_injective R A)

omit [IsDomain A] [FaithfulSMul R A] in
private theorem w497297 {K L : Type*} [Field K] [Field L]
    [Algebra R K] [IsFractionRing R K] [Algebra K L] [Algebra R L] [Algebra A L]
    [IsScalarTower R K L] [IsScalarTower R A L] (S : Subalgebra R A) (T : Set L)
    (hT : ∀ z ∈ T, ∃ b : R, b ≠ 0 ∧ ∃ a ∈ S, algebraMap R L b * z = algebraMap A L a)
    {z : L} (hz : z ∈ Algebra.adjoin K T) :
    ∃ b : R, b ≠ 0 ∧ ∃ a ∈ S, algebraMap R L b * z = algebraMap A L a := by
  have t : ∀ r : R, algebraMap A L (algebraMap R A r) = algebraMap R L r := fun r =>
    (IsScalarTower.algebraMap_apply R A L r).symm
  induction hz using Algebra.adjoin_induction with
  | mem z hz => exact hT z hz
  | algebraMap k =>
    obtain ⟨⟨r, c⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) k
    refine ⟨c, nonZeroDivisors.ne_zero c.2, algebraMap R A r, S.algebraMap_mem r, ?_⟩
    rw [IsScalarTower.algebraMap_apply R K L, ← map_mul, mul_comm, IsLocalization.mk'_spec, t,
      ← IsScalarTower.algebraMap_apply]
  | add z w _ _ hz hw =>
    obtain ⟨b, hb, a, ha, e⟩ := hz
    obtain ⟨b', hb', a', ha', e'⟩ := hw
    refine ⟨b * b', mul_ne_zero hb hb', algebraMap R A b' * a + algebraMap R A b * a',
      S.add_mem (S.mul_mem (S.algebraMap_mem _) ha) (S.mul_mem (S.algebraMap_mem _) ha'), ?_⟩
    simp only [map_add, map_mul, t]
    linear_combination algebraMap R L b' * e + algebraMap R L b * e'
  | mul z w _ _ hz hw =>
    obtain ⟨b, hb, a, ha, e⟩ := hz
    obtain ⟨b', hb', a', ha', e'⟩ := hw
    refine ⟨b * b', mul_ne_zero hb hb', a * a', S.mul_mem ha ha', ?_⟩
    rw [map_mul, map_mul]
    linear_combination (algebraMap R L b' * w) * e + algebraMap A L a * e'

private theorem w212412 {ι : Type*} [Finite ι] [Algebra.IsIntegral R A]
    [CharZero (FractionRing R)] (x : ι → A) :
    ∃ θ : A, ∀ i, ∃ b : R, b ≠ 0 ∧ ∃ Q : Polynomial R,
      algebraMap R A b * x i = Polynomial.aeval θ Q := by
  classical
  have := w851275 (R := R) (A := A)
  let : Algebra (FractionRing R) (FractionRing A) := FractionRing.liftAlgebra R _
  have hint : ∀ i, IsIntegral (FractionRing R) (algebraMap A (FractionRing A) (x i)) := fun i =>
    ((Algebra.IsIntegral.isIntegral (R := R) (x i)).algebraMap).tower_top
  set T : Set (FractionRing A) := Set.range fun i => algebraMap A (FractionRing A) (x i)
  have : FiniteDimensional (FractionRing R) (IntermediateField.adjoin (FractionRing R) T) :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨i, rfl⟩; exact hint i)
  obtain ⟨α, hα⟩ := Field.exists_primitive_element (FractionRing R)
    (IntermediateField.adjoin (FractionRing R) T)
  have w972246 : (α : FractionRing A) ∈ Algebra.adjoin (FractionRing R) T := by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic]
    · exact α.2
    · rintro _ ⟨i, rfl⟩
      exact (hint i).isAlgebraic
  obtain ⟨c, hc, θ, -, hθ⟩ := w497297 (⊤ : Subalgebra R A) T
    (by rintro _ ⟨i, rfl⟩; exact ⟨1, one_ne_zero, x i, trivial, by simp⟩) w972246
  refine ⟨θ, fun i => ?_⟩
  have hx : algebraMap A (FractionRing A) (x i) ∈
      Algebra.adjoin (FractionRing R) {(α : FractionRing A)} := by
    have h1 : (⟨algebraMap A (FractionRing A) (x i),
        IntermediateField.subset_adjoin _ T ⟨i, rfl⟩⟩ :
          IntermediateField.adjoin (FractionRing R) T) ∈ Algebra.adjoin (FractionRing R) {α} := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic α), hα]
      trivial
    have h2 := (Subalgebra.mem_map (f := (IntermediateField.adjoin _ T).val)).mpr ⟨_, h1, rfl⟩
    rwa [AlgHom.map_adjoin, Set.image_singleton] at h2
  obtain ⟨b, hb, a, ha, e⟩ := w497297 (Algebra.adjoin R {θ})
    {(α : FractionRing A)} (by
      rintro _ rfl
      exact ⟨c, hc, θ, Algebra.subset_adjoin rfl, hθ⟩) hx
  rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
  obtain ⟨Q, rfl⟩ := ha
  refine ⟨b, hb, Q, IsFractionRing.injective A (FractionRing A) ?_⟩
  rw [map_mul, ← IsScalarTower.algebraMap_apply]
  exact e

end Primitive

section Separable

variable {R : Type*} [CommRing R] [IsDomain R]

private theorem w632665 [IsIntegrallyClosed R] [CharZero (FractionRing R)]
    {F : Polynomial R} (w295639 : F.Monic) (hirr : Irreducible F) :
    ∃ D : R, D ≠ 0 ∧ ∃ U V : Polynomial R,
      U * F + V * Polynomial.derivative F = Polynomial.C D := by
  have hsep : (F.map (algebraMap R (FractionRing R))).Separable :=
    ((w295639.irreducible_iff_irreducible_map_fraction_map).1 hirr).separable
  obtain ⟨u, v, huv⟩ := hsep
  obtain ⟨b, hb, hbu⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) u
  obtain ⟨b', hb', hbv⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) v
  refine ⟨b * b', mul_ne_zero (nonZeroDivisors.ne_zero hb) (nonZeroDivisors.ne_zero hb'),
    Polynomial.C b' * IsLocalization.integerNormalization (nonZeroDivisors R) u,
    Polynomial.C b * IsLocalization.integerNormalization (nonZeroDivisors R) v, ?_⟩
  apply Polynomial.map_injective (algebraMap R (FractionRing R))
    (IsFractionRing.injective R (FractionRing R))
  rw [← algebraMap_smul (FractionRing R) b u, Polynomial.smul_eq_C_mul] at hbu
  rw [← algebraMap_smul (FractionRing R) b' v, Polynomial.smul_eq_C_mul] at hbv
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hbu, hbv, map_mul]
  rw [Polynomial.derivative_map] at huv
  linear_combination (Polynomial.C (algebraMap R (FractionRing R) b) *
    Polynomial.C (algebraMap R (FractionRing R) b')) * huv

private theorem w361349 {d : ℕ} {F U V : Polynomial (MvPolynomial (Fin d) ℂ)}
    {D : MvPolynomial (Fin d) ℂ} (h : U * F + V * Polynomial.derivative F = Polynomial.C D)
    {s : Fin d → ℂ} (hs : eval s D ≠ 0) : (F.map (MvPolynomial.eval s)).Separable := by
  have e := congrArg (Polynomial.map (MvPolynomial.eval s)) h
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    ← Polynomial.derivative_map] at e
  refine ⟨Polynomial.C (eval s D)⁻¹ * U.map (MvPolynomial.eval s),
    Polynomial.C (eval s D)⁻¹ * V.map (MvPolynomial.eval s), ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, e, ← Polynomial.C_mul, inv_mul_cancel₀ hs,
    Polynomial.C_1]

private theorem w060350 {A : Type*} [CommRing A] [IsDomain A] [Algebra R A]
    [Algebra.IsIntegral R A] {a : A} (ha : a ≠ 0) :
    ∃ c : R, c ≠ 0 ∧ ∃ b : A, algebraMap R A c = a * b := by
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Ideal.under_ne_bot_of_integral_mem ha (Ideal.mem_span_singleton_self a)
      (Algebra.IsIntegral.isIntegral (R := R) a))
  have hc' : algebraMap R A c ∈ Ideal.span {a} := hc
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hc'
  exact ⟨c, hc0, b, by rw [← hb, mul_comm]⟩

end Separable

section Points

variable {ι : Type} {P : Ideal (MvPolynomial ι ℂ)} {d : ℕ}

private def w105487 {x : ι → ℂ} (hx : x ∈ zeroLocus ℂ P) : MvPolynomial ι ℂ ⧸ P →+* ℂ :=
  Ideal.Quotient.lift P (eval x) fun p hp => by
    exact hx p hp

private theorem w836490 {x : ι → ℂ} (hx : x ∈ zeroLocus ℂ P) (p : MvPolynomial ι ℂ) :
    w105487 hx (Ideal.Quotient.mk P p) = eval x p :=
  Ideal.Quotient.lift_mk _ _ _

variable [Algebra (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P)]
  {coord : Fin d → MvPolynomial ι ℂ}

private theorem w838745
    (hC : ∀ a : ℂ, algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) (C a) =
      Ideal.Quotient.mk P (C a))
    (hX : ∀ j, algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) (X j) =
      Ideal.Quotient.mk P (coord j))
    {x : ι → ℂ} (hx : x ∈ zeroLocus ℂ P) :
    (w105487 hx).comp (algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P)) =
      eval fun j => eval x (coord j) :=
  MvPolynomial.ringHom_ext (fun a => by simp [hC, w836490])
    (fun j => by simp [hX, w836490])

private theorem w409734
    (hC : ∀ a : ℂ, algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) (C a) =
      Ideal.Quotient.mk P (C a))
    (hX : ∀ j, algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) (X j) =
      Ideal.Quotient.mk P (coord j))
    {x : ι → ℂ} (hx : x ∈ zeroLocus ℂ P) (E : Polynomial (MvPolynomial (Fin d) ℂ))
    (a : MvPolynomial ι ℂ ⧸ P) :
    w105487 hx (Polynomial.aeval a E) =
      w588340 E (fun j => eval x (coord j)) (w105487 hx a) := by
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂, w838745 hC hX hx, w588340,
    Polynomial.eval_map]

private theorem w253398
    (hC : ∀ a : ℂ, algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) (C a) =
      Ideal.Quotient.mk P (C a))
    (θ : MvPolynomial ι ℂ ⧸ P) (D : MvPolynomial (Fin d) ℂ)
    (w136368 : ι → Polynomial (MvPolynomial (Fin d) ℂ))
    (hnum : ∀ i, algebraMap _ (MvPolynomial ι ℂ ⧸ P) D * Ideal.Quotient.mk P (X i) =
      Polynomial.aeval θ (w136368 i))
    (s : Fin d → ℂ) (y : ℂ) (x : ι → ℂ) (hx : ∀ i, w588340 (w136368 i) s y = eval s D * x i)
    (q : MvPolynomial ι ℂ) :
    ∃ (m : ℕ) (Q : Polynomial (MvPolynomial (Fin d) ℂ)),
      Polynomial.aeval θ Q = algebraMap _ _ D ^ m * Ideal.Quotient.mk P q ∧
      w588340 Q s y = eval s D ^ m * eval x q := by
  induction q using MvPolynomial.induction_on with
  | C a => exact ⟨0, Polynomial.C (C a), by simp [hC], by simp [w588340]⟩
  | add p q hp hq =>
    obtain ⟨m, Q, h1, h2⟩ := hp
    obtain ⟨m', Q', w860464, h2'⟩ := hq
    refine ⟨m + m', Polynomial.C (D ^ m') * Q + Polynomial.C (D ^ m) * Q', ?_, ?_⟩
    · rw [Polynomial.aeval_def, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul,
        Polynomial.eval₂_C, Polynomial.eval₂_C, ← Polynomial.aeval_def, ← Polynomial.aeval_def, h1,
        w860464, map_pow, map_pow, map_add]
      ring
    · simp only [w588340, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, map_pow, map_add] at h2 h2' ⊢
      rw [h2, h2']
      ring
  | mul_X p i hp =>
    obtain ⟨m, Q, h1, h2⟩ := hp
    refine ⟨m + 1, Q * w136368 i, ?_, ?_⟩
    · rw [map_mul, h1, ← hnum i, map_mul]
      ring
    · simp only [w588340, Polynomial.map_mul, Polynomial.eval_mul] at h2 ⊢
      rw [h2, map_mul, eval_X, show Polynomial.eval y (Polynomial.map (eval s) (w136368 i)) =
        eval s D * x i from hx i]
      ring

end Points

private theorem w848459 {d : ℕ} {F Q : Polynomial (MvPolynomial (Fin d) ℂ)}
    (h : F ∣ Q) {s : Fin d → ℂ} {y : ℂ} (hF : w588340 F s y = 0) : w588340 Q s y = 0 := by
  obtain ⟨G, rfl⟩ := h
  simp only [w588340, Polynomial.map_mul, Polynomial.eval_mul] at hF ⊢
  rw [hF, zero_mul]

section w806660

variable {d : ℕ} {s : Fin d → ℂ} {y : ℂ}

private theorem w495840 (E G : Polynomial (MvPolynomial (Fin d) ℂ)) :
    w588340 (E - G) s y = w588340 E s y - w588340 G s y := by
  simp [w588340]

private theorem w981963 (E G : Polynomial (MvPolynomial (Fin d) ℂ)) :
    w588340 (E * G) s y = w588340 E s y * w588340 G s y := by
  simp [w588340]

private theorem w498576 (r : MvPolynomial (Fin d) ℂ) :
    w588340 (Polynomial.C r) s y = eval s r := by
  simp [w588340]

private theorem w235334 :
    w588340 (Polynomial.X : Polynomial (MvPolynomial (Fin d) ℂ)) s y = y := by
  simp [w588340]

end w806660

public theorem w300926 : w221952 := by
  intro ι _ P hP h hh
  classical
  have : P.IsPrime := hP
  obtain ⟨d, g, ginj, w439874⟩ := exists_integral_inj_algHom_of_fg ℂ (MvPolynomial ι ℂ ⧸ P)
  let : Algebra (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) := g.toRingHom.toAlgebra
  let : SMul (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) := Algebra.toSMul
  let : Module (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) := Algebra.toModule
  have : FaithfulSMul (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr ginj
  have : Algebra.IsIntegral (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) := ⟨w439874⟩
  have : CharZero (FractionRing (MvPolynomial (Fin d) ℂ)) :=
    charZero_of_injective_algebraMap (algebraMap ℂ _).injective
  have hC : ∀ a : ℂ, algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) (C a) =
      Ideal.Quotient.mk P (C a) := fun a => g.commutes a
  choose coord w721131 using fun j : Fin d => Ideal.Quotient.mk_surjective (I := P) (g (X j))
  have hX : ∀ j, algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) (X j) =
      Ideal.Quotient.mk P (coord j) := fun j => (w721131 j).symm
  have w000881 : ∀ {x : ι → ℂ} (hx : x ∈ zeroLocus ℂ P) (r : MvPolynomial (Fin d) ℂ),
      w105487 hx (algebraMap _ _ r) = eval (fun j => eval x (coord j)) r := fun hx r =>
    RingHom.congr_fun (w838745 hC hX hx) r
  have hg : ∀ r, Ideal.Quotient.mk P (aeval coord r) = g r := fun r =>
    AlgHom.congr_fun (MvPolynomial.algHom_ext (f := (Ideal.Quotient.mkₐ ℂ P).comp (aeval coord))
      (g := g) fun j => by simp [w721131]) r
  obtain ⟨θ, hθ⟩ := w212412 (R := MvPolynomial (Fin d) ℂ)
    fun i : ι => Ideal.Quotient.mk P (X i)
  obtain ⟨sep, rfl⟩ := Ideal.Quotient.mk_surjective θ
  have hint := Algebra.IsIntegral.isIntegral (R := MvPolynomial (Fin d) ℂ)
    (Ideal.Quotient.mk P sep)
  obtain ⟨w109557, hD0, U, V, hUV⟩ := w632665 (minpoly.monic hint) (minpoly.irreducible hint)
  obtain ⟨ch, hch, w956954, w514821⟩ := w060350 (R := MvPolynomial (Fin d) ℂ)
    (a := Ideal.Quotient.mk P h) (by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem])
  choose b hb Q hQ using hθ
  choose k hk using fun i => Finset.dvd_prod_of_mem b (Finset.mem_univ i)
  have hnum : ∀ i, algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P)
      (w109557 * ch * ∏ j, b j) * Ideal.Quotient.mk P (X i) =
        Polynomial.aeval (Ideal.Quotient.mk P sep) (Polynomial.C (w109557 * ch * k i) * Q i) := by
    intro i
    rw [hk i, Polynomial.aeval_def, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      ← Polynomial.aeval_def, ← hQ i]
    simp only [map_mul]
    ring
  have hdisc : w109557 * ch * ∏ j, b j ≠ 0 :=
    mul_ne_zero (mul_ne_zero hD0 hch) (Finset.prod_ne_zero_iff.mpr fun i _ => hb i)
  have root : ∀ E : Polynomial (MvPolynomial (Fin d) ℂ),
      Polynomial.aeval (Ideal.Quotient.mk P sep) E = 0 → ∀ s y,
        w588340 (minpoly (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P sep)) s y = 0 →
          w588340 E s y = 0 := fun E hE _ _ hy =>
    w848459 (minpoly.isIntegrallyClosed_dvd hint hE) hy
  refine ⟨d, ⟨coord, sep, minpoly _ (Ideal.Quotient.mk P sep), w109557 * ch * ∏ j, b j,
    fun i => Polynomial.C (w109557 * ch * k i) * Q i⟩, minpoly.monic hint, minpoly.irreducible hint,
    hdisc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr hmem
    exact hr (ginj (by rw [← hg, Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]))
  · intro i
    refine ⟨minpoly _ (Ideal.Quotient.mk P (X i)),
      minpoly.monic (Algebra.IsIntegral.isIntegral _), fun x hx => ?_⟩
    have e := w409734 hC hX hx
      (minpoly (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P (X i))) (Ideal.Quotient.mk P (X i))
    rw [minpoly.aeval, map_zero, w836490, eval_X] at e
    exact e.symm
  · intro x hx
    have e := w409734 hC hX hx
      (minpoly (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P sep)) (Ideal.Quotient.mk P sep)
    rw [minpoly.aeval, map_zero, w836490] at e
    exact e.symm
  · intro x hx hs
    refine ⟨fun h0 => hs ?_, fun i => ?_⟩
    · have e := congrArg (w105487 hx) w514821
      rw [w000881 hx, map_mul, w836490, h0, zero_mul] at e
      change eval (fun j => eval x (coord j)) (w109557 * ch * ∏ j, b j) = 0
      rw [map_mul, map_mul, e, mul_zero, zero_mul]
    · have e := congrArg (w105487 hx) (hnum i)
      rw [map_mul, w000881 hx, w836490, eval_X, w409734 hC hX hx, w836490] at e
      exact e
  · intro s y hs hy
    have hxi : ∀ i, w588340 (Polynomial.C (w109557 * ch * k i) * Q i) s y =
        eval s (w109557 * ch * ∏ j, b j) *
          (w588340 (Polynomial.C (w109557 * ch * k i) * Q i) s y / eval s (w109557 * ch * ∏ j, b j)) :=
      fun i => (mul_div_cancel₀ _ hs).symm
    have sub := w253398 hC (Ideal.Quotient.mk P sep) _ _ hnum s y _ hxi
    refine ⟨fun i => w588340 (Polynomial.C (w109557 * ch * k i) * Q i) s y /
      eval s (w109557 * ch * ∏ j, b j), fun p hp => ?_, funext fun j => ?_, ?_⟩
    · obtain ⟨m, E, h1, h2⟩ := sub p
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp, mul_zero] at h1
      rw [root E h1 s y hy] at h2
      exact (mul_eq_zero.mp h2.symm).resolve_left (pow_ne_zero _ hs)
    · obtain ⟨m, E, h1, h2⟩ := sub (coord j)
      have e := root (E - Polynomial.C ((w109557 * ch * ∏ j, b j) ^ m * X j)) (by
        rw [Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_C, ← Polynomial.aeval_def,
          h1, map_mul _ ((w109557 * ch * ∏ j, b j) ^ m) (X j), map_pow, hX, sub_self]) s y hy
      rw [w495840, w498576, sub_eq_zero, map_mul (eval s) ((w109557 * ch * ∏ j, b j) ^ m) (X j),
        map_pow, eval_X] at e
      rw [e] at h2
      exact (mul_left_cancel₀ (pow_ne_zero m hs) h2).symm
    · obtain ⟨m, E, h1, h2⟩ := sub sep
      have e := root (E - Polynomial.C ((w109557 * ch * ∏ j, b j) ^ m) * Polynomial.X) (by
        rw [Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C,
          Polynomial.eval₂_X, ← Polynomial.aeval_def, h1, map_pow, sub_self]) s y hy
      rw [w495840, w981963, w498576, w235334, sub_eq_zero, map_pow] at e
      rw [e] at h2
      exact (mul_left_cancel₀ (pow_ne_zero m hs) h2).symm
  · intro s hs
    simp only [map_mul] at hs
    exact w361349 hUV (left_ne_zero_of_mul (left_ne_zero_of_mul hs))

end w439130.w611278
