module
public import P.M48503
public import P.M50778
public import P.M44924

@[expose] public section

noncomputable section
namespace w387988.w430892.w842550
open MvPolynomial w439130.V.w618655

namespace w504349

theorem w765690 {σ C : Type} [Field C] [CharZero C] {x : σ → C} (hx : AlgebraicIndependent ℚ x)
    {P : MvPolynomial σ ℤ} (hP : P ≠ 0) : aeval x P ≠ 0 := by
  rw [← MvPolynomial.aeval_map_algebraMap ℚ]
  intro h
  refine hP (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int ?_)
  rw [map_zero]
  exact hx (h.trans (map_zero _).symm)

theorem w757132 {E C : Type} [Field E] [CharZero E] [Field C] [CharZero C] [Algebra E C]
    [Algebra.IsAlgebraic ℚ E] {κ : Type} (y : κ → C) (hD : ∀ D : Derivation E C C, (∀ l, D (y l) = 0) → D = 0)
    (c : C) : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range y)) c := by
  set F := IntermediateField.adjoin ℚ (Set.range y)
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ F).injective
  by_contra hc
  have hi : AlgebraicIndependent F (fun _ : Unit => c) := algebraicIndependent_unique_type_iff.mpr hc
  obtain ⟨D, hD1⟩ := w671996.v682046 (E := F) (C := C) (K := C) hi fun _ => (1 : C)
  let D' : Derivation ℚ C C := D.restrictScalars ℚ
  have hE : ∀ e : E, D' (algebraMap E C e) = 0 := fun e =>
    w671996.w787316 (E := ℚ) (K := C) D'
      ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) e).algHom (algebraMap E C).toRatAlgHom)
  obtain ⟨v, w573381⟩ := w671996.w141057 (E := ℚ) (C := E) (K := C) D' hE
  have w961853 : v = 0 := hD v fun l => by
    rw [w573381]
    exact D.map_algebraMap (⟨y l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩ : F)
  have h1 : v c = 1 := (w573381 c).trans (hD1 ())
  rw [w961853, Derivation.zero_apply] at h1
  exact zero_ne_one h1

theorem w385598 {τ C : Type} [CommRing C] (u : τ → C) (i : τ) {g : ℕ} (hg : 2 ≤ g) :
    w854558 g u (u i) := by
  refine ⟨X none - X (some i), sub_ne_zero.2 fun h => Option.some_ne_none i (X_injective h).symm, ?_, by simp⟩
  have hX : ∀ j : Option τ, v992012 1 (X j : MvPolynomial (Option τ) ℤ) := fun j =>
    (w951798 (Option τ) (Option τ) 0 0 0 0).2.2.1 j
  have hn : v992012 1 (-X (some i) : MvPolynomial (Option τ) ℤ) :=
    (w951798 (Option τ) (Option τ) 1 1 (X (some i)) 0).2.2.2.2.1 (hX _)
  have h2 : v992012 (1 + 1) (X none + -X (some i) : MvPolynomial (Option τ) ℤ) :=
    (w951798 (Option τ) (Option τ) 1 1 (X none) (-X (some i))).2.2.2.2.2.1 (hX _) hn
  rw [sub_eq_add_neg]
  exact w461152.w586498 (by omega) h2

end w504349

open w504349

theorem w714737 {G : ℕ → ℕ} (hG : v074912.v602443 G) (w864562 : w767388 G) {E C : Type} [Field E]
    [CharZero E] [Field C] [CharZero C]
    [Algebra E C] [Algebra.IsAlgebraic ℚ E] {a : ℕ} (u : Fin a → C) (hu : AlgebraicIndependent ℚ u)
    {κ : Type} [Fintype κ] (y : κ → C) {g : ℕ}
    (hcard : a + Fintype.card κ + 1 ≤ g) (hy : ∀ l, w854558 g u (y l))
    (hD : ∀ D : Derivation E C C, (∀ l, D (y l) = 0) → D = 0) (i : Fin a) :
    ∃ R : Polynomial (MvPolynomial κ ℤ), w596923 (G (G g)) R ∧ (∃ k, aeval y (R.coeff k) ≠ 0) ∧
      R.eval₂ (aeval y).toRingHom (u i) = 0 := by
  classical
  have ha : 1 ≤ a := Nat.one_le_iff_ne_zero.2 fun h => (h ▸ i).elim0
  have halg : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) C := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    exact ⟨w757132 y hD⟩
  obtain ⟨t, w722735, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (Set.range y)
  have : Fintype t := ((Set.finite_range y).subset w722735).fintype
  choose e he using fun s : t => w722735 s.2
  have w442668 : Function.Injective e := fun s s' h => Subtype.ext (by rw [← he s, ← he s', h])
  let z : Option t → C := fun o => o.elim (u i) Subtype.val
  let EB : w198150 := ⟨C, Fin a, u, hu⟩
  have w887369 : EB.w889322 g z := by
    refine ⟨by simp only [EB, Fintype.card_fin]; omega, ?_, ?_⟩
    · rw [Fintype.card_option]
      have := Fintype.card_le_of_injective e w442668
      omega
    · rintro (_ | s)
      · exact w385598 u i (by omega)
      · change w854558 g u (s : C)
        rw [← he s]
        exact hy _
  have w578199 : ¬ AlgebraicIndependent ℚ z := by
    rw [ht.1.option_iff_transcendental]
    intro w592256
    refine w592256 ?_
    have := ht.isAlgebraic
    rw [Subtype.range_coe] at this ⊢
    exact Algebra.IsAlgebraic.isAlgebraic (u i)
  obtain ⟨H, w152520, w954584, w387121⟩ := hG.2.2.1 EB g (Option t) z w887369 w578199
  have w839725 : G g ≤ G (G g) := by
    refine w864562.1 ?_
    have h1 := w864562.2 g
    have h2 : g + 2 ≤ (g + 2) ^ (g + 2) := Nat.le_self_pow (by omega) _
    omega
  have hP0 : optionEquivLeft ℤ t H ≠ 0 := fun h => w152520 ((optionEquivLeft ℤ t).injective (h.trans (map_zero _).symm))
  have hPb := w461152.w670129 w954584
  have w446436 : (y ∘ e) = Subtype.val := funext he
  refine ⟨(optionEquivLeft ℤ t H).map (rename e).toRingHom, ⟨(Polynomial.natDegree_map_le).trans
    (hPb.1.trans w839725), fun k => ?_⟩, ?_, ?_⟩
  · rw [Polynomial.coeff_map]
    obtain ⟨-, -, -, -, -, -, -, -, -, w994600, -⟩ := w951798 t κ (G (G g)) 0 ((optionEquivLeft ℤ t H).coeff k) 0
    exact w994600 (w461152.w586498 w839725 (hPb.2 k)) e
  · obtain ⟨k, hk⟩ : ∃ k, (optionEquivLeft ℤ t H).coeff k ≠ 0 := by
      by_contra w264725
      push_neg at w264725
      exact hP0 (Polynomial.ext fun k => by rw [w264725 k, Polynomial.coeff_zero])
    refine ⟨k, ?_⟩
    rw [Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename, w446436]
    exact w765690 ht.1 hk
  · rw [Polynomial.eval₂_map]
    have hcomp : (aeval y).toRingHom.comp (rename e).toRingHom =
        ((aeval (Subtype.val : t → C) : MvPolynomial t ℤ →ₐ[ℤ] C) : MvPolynomial t ℤ →+* C) := by
      ext p
      · simp
      · simp [w446436.symm]
    rw [hcomp, w461152.w468602]
    exact w387121

theorem w856490 {C : Type} [Field C] [CharZero C] {τ : Type} {u : τ → C}
    (hu : AlgebraicIndependent ℚ u) {g : ℕ} {c : C} (hc : w854558 g u c) :
    ∃ R : Polynomial (MvPolynomial τ ℤ), w596923 g R ∧ aeval u R.leadingCoeff ≠ 0 ∧
      R.eval₂ (aeval u).toRingHom c = 0 := by
  obtain ⟨H, w152520, w954584, w387121⟩ := hc
  refine ⟨optionEquivLeft ℤ τ H, w461152.w670129 w954584, ?_, ?_⟩
  · refine w765690 hu (Polynomial.leadingCoeff_ne_zero.2 fun h => w152520 ?_)
    exact (optionEquivLeft ℤ τ).injective (h.trans (map_zero _).symm)
  · rw [AlgHom.toRingHom_eq_coe, w461152.w468602]
    exact w387121

end w387988.w430892.w842550
