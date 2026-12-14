module
public import P.M82343

@[expose] public section

noncomputable section
namespace w439130.w056610.w010690
open w351061 w439130.V w439130.V.w618655 MvPolynomial

variable {K : Type} [Field K] [CharZero K]

def w890036 (L : IntermediateField ℚ K) (D : Derivation ℚ K K) (hD : ∀ l : L, D l = 0) :
    Derivation L K K where
  toFun := D
  map_add' := D.map_add
  map_smul' l a := by
    simp only [Algebra.smul_def, RingHom.id_apply, IntermediateField.algebraMap_apply,
      D.leibniz, hD l, Algebra.algebraMap_self, mul_zero, add_zero]
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' := D.leibniz

theorem w909998 (L : IntermediateField ℚ K) (D : Derivation ℚ K K)
    (hD : ∀ l : L, D l = 0) {a : K} (ha : IsAlgebraic L a) : D a = 0 := by
  set D' := w890036 L D hD
  have h0 : Polynomial.aeval a (minpoly L a) = 0 := minpoly.aeval L a
  have hD' := D'.map_aeval (minpoly L a) a
  rw [h0, map_zero, smul_eq_mul] at hD'
  have w713276 := (minpoly.irreducible ha.isIntegral).separable.aeval_derivative_ne_zero h0
  exact (mul_eq_zero.mp hD'.symm).resolve_left w713276

theorem w610310 {ι : Type} (x : ι → K) (D : Derivation ℚ K K)
    (hD : ∀ i, D (x i) = 0) :
    ∀ l : IntermediateField.adjoin ℚ (Set.range x), D l = 0 := by
  let ker : IntermediateField ℚ K :=
    { carrier := {a | D a = 0}
      mul_mem' := fun {a b} (ha : D a = 0) (hb : D b = 0) => by
        change D (a * b) = 0
        rw [D.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
      one_mem' := D.map_one_eq_zero
      add_mem' := fun {a b} (ha : D a = 0) (hb : D b = 0) => by
        change D (a + b) = 0
        rw [map_add, ha, hb, add_zero]
      zero_mem' := map_zero D
      algebraMap_mem' := fun r => D.map_algebraMap r
      inv_mem' := fun a (ha : D a = 0) => by
        change D a⁻¹ = 0
        rw [Derivation.leibniz_inv, ha, smul_zero] }
  have hle : IntermediateField.adjoin ℚ (Set.range x) ≤ ker :=
    IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact hD i)
  exact fun l => hle l.2

theorem w155139 {ι : Type} {x : ι → K} (hx : AlgebraicIndependent ℚ x) {a : K}
    {e : ℕ} (ha : w536890 e fun o : Option ι => o.elim a x) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range x)) a := by
  obtain ⟨H, w152520, -, hH⟩ := ha
  have w578199 : ¬ AlgebraicIndependent ℚ fun o : Option ι => o.elim a x := by
    intro hind
    have w428092 : map (Int.castRingHom ℚ) H ≠ 0 := by
      intro h
      exact w152520 (map_injective _ (Int.castRingHom ℚ).injective_int (h.trans (map_zero _).symm))
    refine w428092 (hind.eq_zero_of_aeval_eq_zero _ ?_)
    change aeval _ (map (algebraMap ℤ ℚ) H) = 0
    rw [aeval_map_algebraMap]
    exact hH
  rw [hx.option_iff_transcendental, Transcendental, not_not] at w578199
  exact w578199.tower_top_of_subalgebra_le (IntermediateField.algebra_adjoin_le_adjoin ℚ _)

theorem w181630 {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hP : w260337 g P T)
    (D : Derivation ℚ P.K P.K) (hD : ∀ i, D (P.x (T i)) = 0) : D = 0 := by
  have hL := w610310 (P.x ∘ T) D hD
  have hx : ∀ b, D (P.x b) = 0 := fun b =>
    w909998 _ D hL (w155139 hP.2.1 (hP.2.2.1 b))
  have hK := w610310 P.x D hx
  ext a
  have ha : a ∈ IntermediateField.adjoin ℚ (Set.range P.x) := by rw [P.w501751]; trivial
  exact hK ⟨a, ha⟩

theorem w238471 {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (hP : w260337 g P T) :
    P.w965591 (P.x ∘ T) ≠ 0 := by
  classical
  intro h0
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  set D : Derivation ℚ P.K P.K := ∑ j, c j • P.w107538 j
  have w576652 : ∀ a, D a = ∑ j, c j * P.w107538 j a := by
    intro a
    let ev : Derivation ℚ P.K P.K →+ P.K :=
      { toFun := fun d => d a, map_zero' := rfl, map_add' := fun _ _ => rfl }
    change ev D = _
    simp only [D, map_sum]
    rfl
  have hD : D = 0 := by
    refine w181630 hP D fun i => ?_
    have hi := congrFun hc i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Function.comp_apply, Pi.zero_apply] at hi
    have hx := P.x_ne (T i)
    rw [w576652]
    have : ∑ j, c j * P.w107538 j (P.x (T i)) =
        P.x (T i) * ∑ j, P.w107538 j (P.x (T i)) / P.x (T i) * c j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp
    rw [this, hi, mul_zero]
  exact hc0 (funext (Fintype.linearIndependent_iff.mp P.w107538.linearIndependent c hD))

end w439130.w056610.w010690
