module
public import P.M48503
public import P.M60378
public import P.M56140
public import Mathlib.Combinatorics.Nullstellensatz
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

@[expose] public section

noncomputable section
namespace w387988.w430892.w651656
open MvPolynomial w439130.V.w618655

theorem w468602 {σ K : Type} [CommRing K] (y : σ → K) (x : K) (H : MvPolynomial (Option σ) ℤ) :
    (optionEquivLeft ℤ σ H).eval₂ (aeval y).toRingHom x = aeval (fun o : Option σ => o.elim x y) H := by
  have h : (Polynomial.eval₂RingHom (aeval y).toRingHom x).comp (optionEquivLeft ℤ σ).toRingHom =
      (aeval (fun o : Option σ => o.elim x y)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun o => ?_)
    · simp [optionEquivLeft_C]
    · cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact RingHom.congr_fun h H

theorem w688759 {E K : Type} [Field E] [Field K] [Algebra E K] (F : IntermediateField E K)
    {σ : Type} (y : σ → K) (hy : ∀ s, y s ∈ F) (x : K) (H : MvPolynomial (Option σ) ℤ)
    (hH : aeval (fun o : Option σ => o.elim x y) H = 0)
    (hl : aeval y (optionEquivLeft ℤ σ H).leadingCoeff ≠ 0) : IsAlgebraic F x := by
  let f : MvPolynomial σ ℤ →+* F := (aeval fun s => (⟨y s, hy s⟩ : F)).toRingHom
  have hcomp : (algebraMap F K).comp f = (aeval y).toRingHom :=
    MvPolynomial.ringHom_ext (fun r => by simp [f]) (fun s => by simp [f])
  have hlc : f (optionEquivLeft ℤ σ H).leadingCoeff ≠ 0 := by
    intro h0
    apply hl
    have hfK : ∀ q, algebraMap F K (f q) = aeval y q := fun q => RingHom.congr_fun hcomp q
    rw [← hfK, h0, map_zero]
  refine ⟨(optionEquivLeft ℤ σ H).map f, fun h0 => hlc ?_, ?_⟩
  · rw [← Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero f hlc, h0, Polynomial.leadingCoeff_zero]
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, w468602, hH]

theorem w402041 {E K : Type} [Field E] [CharZero E] [Field K] [Algebra E K]
    {σ : Type} {y : σ → K} (hy : AlgebraicIndependent E y) {p : MvPolynomial σ ℤ} (hp : p ≠ 0) :
    aeval y p ≠ 0 := by
  have hz : AlgebraicIndependent ℤ y := hy.restrictScalars (algebraMap ℤ E).injective_int
  intro h0
  exact hp (algebraicIndependent_iff_injective_aeval.mp hz (h0.trans (map_zero _).symm))

theorem w592472 {E K : Type} [Field E] [CharZero E] [Field K] [Algebra E K] {σ : Type}
    {y : σ → K} (hy : AlgebraicIndependent E y) {g : ℕ} {x : K} (hx : w854558 g y x) :
    IsAlgebraic (IntermediateField.adjoin E (Set.range y)) x := by
  obtain ⟨H, w152520, -, hH⟩ := hx
  refine w688759 _ y (fun s => IntermediateField.subset_adjoin _ _ (Set.mem_range_self s)) x H hH ?_
  refine w402041 hy ?_
  rw [Ne, Polynomial.leadingCoeff_eq_zero]
  exact fun h => w152520 ((optionEquivLeft ℤ σ).injective (h.trans (map_zero _).symm))

theorem w271834 {G : ℕ → ℕ} (hD : v074912.v834387 G) {F : Type} [Field F] [CharZero F] {σ τ : Type}
    [Fintype σ] [Fintype τ] {y : σ → F} (hy : AlgebraicIndependent ℚ y) {v : τ → F}
    {g : ℕ} (hσ : Fintype.card σ ≤ g) (hτ : Fintype.card τ + 1 ≤ g)
    (hvs : ∀ i, w854558 g y (v i)) {x : F} (hx : w854558 g y x)
    (hxa : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range v)) x) : w854558 (G g) v x := by
  let B : w198150 := { K := F, τ := σ, y := y, indep := hy }
  have w887369 : B.w889322 g (fun o : Option τ => o.elim x v) := by
    refine ⟨hσ, by simpa [Fintype.card_option] using hτ, ?_⟩
    rintro (_ | i)
    · exact hx
    · exact hvs i
  have w578199 : ¬ AlgebraicIndependent ℚ (fun o : Option τ => o.elim x v) := fun h =>
    (AlgebraicIndependent.option_iff.mp h).2 (IntermediateField.isAlgebraic_adjoin_iff.mp hxa)
  exact hD B g (Option τ) _ w887369 w578199

theorem w060488 {τ : Type} [Fintype τ] {a : MvPolynomial τ ℤ} (ha : a ≠ 0) :
    ∃ c : τ → ℕ, (∀ i, c i ≤ a.totalDegree) ∧ eval (fun i => (c i : ℤ)) a ≠ 0 := by
  classical
  by_contra h
  push_neg at h
  apply ha
  refine MvPolynomial.eq_zero_of_eval_zero_at_prod_finset a
    (fun _ => (Finset.range (a.totalDegree + 1)).image (fun n : ℕ => (n : ℤ))) (fun i => ?_) (fun x hx => ?_)
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le (degreeOf_le_totalDegree a i)
  · choose c hc using fun i => Finset.mem_image.mp (hx i)
    have hxc : x = fun i => (c i : ℤ) := funext fun i => (hc i).2.symm
    rw [hxc]
    exact h c fun i => Nat.lt_succ_iff.mp (Finset.mem_range.mp (hc i).1)

theorem w351753 {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : w473788 ρ} {K L A : Type} [Field K] [Field L] [Algebra k K] [Algebra k L] [CommRing A] [Algebra k A]
    (i : A →ₐ[k] K) (hi : Function.Injective i) (φ : A →ₐ[k] L) {P : ω.v294081 K} {p p' : ω.v294081 L}
    (z z' : Fin (r + 1) → A) (hz : P.v753664 fun l => i (z l)) (hz' : P.v753664 fun l => i (z' l))
    (hp : p.v753664 fun l => φ (z l)) (hp' : p'.v753664 fun l => φ (z' l)) : p = p' := by
  obtain ⟨u, -, hzu⟩ := hz.w317189 hz'
  have hrel : ∀ a b, z' a * z b = z' b * z a := by
    intro a b
    apply hi
    have ha := congrFun hzu a
    have hb := congrFun hzu b
    simp only [Pi.smul_apply, smul_eq_mul] at ha hb
    rw [map_mul, map_mul, ha, hb]
    ring
  obtain ⟨b, hb⟩ : ∃ b, φ (z b) ≠ 0 := by
    by_contra h
    push_neg at h
    exact hp.v915263 (funext h)
  have w239453 : (fun l => φ (z' l)) = (φ (z' b) / φ (z b)) • fun l => φ (z l) := by
    funext a
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff hb, ← map_mul, ← map_mul, hrel a b]
  have w713276 : φ (z' b) / φ (z b) ≠ 0 := by
    intro h0
    apply hp'.v915263
    rw [w239453, h0, zero_smul]
  have hp'' := hp.smul w713276
  rw [← w239453] at hp''
  exact hp''.ext hp'

end w387988.w430892.w651656
