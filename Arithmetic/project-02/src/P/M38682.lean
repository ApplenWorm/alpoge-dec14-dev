module
public import P.M19450

@[expose] public section

noncomputable section
namespace w387988.w430892.w736963
open MvPolynomial w439130.V.w618655

namespace v425403

theorem w703060 {E C : Type} [Field E] [CharZero E] [Field C] [CharZero C] [Algebra E C]
    [Algebra.IsAlgebraic ℚ E] {κ : Type} (y : κ → C) (c : C)
    (hD : ∀ D : Derivation E C C, (∀ l, D (y l) = 0) → D c = 0) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range y)) c := by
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
  have h0 : v c = 0 := hD v fun l => by
    rw [w573381]
    exact D.map_algebraMap (⟨y l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩ : F)
  have h1 : v c = 1 := (w573381 c).trans (hD1 ())
  rw [h0] at h1
  exact zero_ne_one h1

theorem w246032 {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] {n p p' : ℕ} (lam : Fin p → Fin n → E)
    (w952561 : Fin p' → Fin n → E)
    (h : ∀ v : Fin n → E, (∀ i, ∑ a, lam i a * v a = 0) → ∀ i, ∑ a, w952561 i a * v a = 0) (w : Fin n → Ω)
    (hw : ∀ i, ∑ a, lam i a • w a = 0) (j : Fin p') : ∑ a, w952561 j a • w a = 0 := by
  classical
  let L : Fin p → (Fin n → E) →ₗ[E] E := fun i => ∑ a, lam i a • LinearMap.proj a
  let L' : (Fin n → E) →ₗ[E] E := ∑ a, w952561 j a • LinearMap.proj a
  have hL : ∀ i v, L i v = ∑ a, lam i a * v a := fun i v => by simp [L]
  have hL' : ∀ v, L' v = ∑ a, w952561 j a * v a := fun v => by simp [L']
  have hmem : L' ∈ Submodule.span E (Set.range L) := mem_span_of_iInf_ker_le_ker fun v w573381 => by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at w573381
    rw [LinearMap.mem_ker, hL']
    exact h v (fun i => (hL i v) ▸ w573381 i) j
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 hmem
  have w639332 : ∀ a, w952561 j a = ∑ i, c i * lam i a := fun a => by
    have := congrArg (fun f : (Fin n → E) →ₗ[E] E => f (Pi.single a 1)) hc
    simp [hL, hL', Pi.single_apply] at this
    exact this.symm
  calc ∑ a, w952561 j a • w a = ∑ a, ∑ i, (c i * lam i a) • w a := by simp_rw [w639332, Finset.sum_smul]
    _ = ∑ i, c i • ∑ a, lam i a • w a := by
      rw [Finset.sum_comm]
      simp_rw [Finset.smul_sum, mul_smul]
    _ = 0 := by simp [hw]

end v425403

open w842550.w504349

theorem w479419 {G : ℕ → ℕ} (hG : v074912.v602443 G) (w864562 : w767388 G) {E C : Type} [Field E] [CharZero E]
    [Field C] [CharZero C] [Algebra E C] [Algebra.IsAlgebraic ℚ E] {a : ℕ} (u : Fin a → C)
    (hu : AlgebraicIndependent ℚ u) {κ : Type} [Fintype κ] (y : κ → C) {g : ℕ}
    (hcard : a + Fintype.card κ + 1 ≤ g) (hy : ∀ l, w854558 g u (y l)) (c : C) (hc : w854558 g u c)
    (hD : ∀ D : Derivation E C C, (∀ l, D (y l) = 0) → D c = 0) :
    ∃ R : Polynomial (MvPolynomial κ ℤ), w596923 (G (G g)) R ∧ (∃ k, aeval y (R.coeff k) ≠ 0) ∧
      R.eval₂ (aeval y).toRingHom c = 0 := by
  classical
  have w803395 : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) c :=
    IntermediateField.isAlgebraic_adjoin_iff.1 (v425403.w703060 y c hD)
  obtain ⟨t, w802162⟩ := (AlgebraicIndependent.matroid ℚ C).exists_isBasis (Set.range y)
  obtain ⟨hind, w722735, -⟩ := AlgebraicIndependent.matroid_isBasis_iff.1 w802162
  have hct : IsAlgebraic (Algebra.adjoin ℚ t) c :=
    (AlgebraicIndependent.isAlgebraic_adjoin_iff_of_matroid_isBasis w802162).2 w803395
  have hti : AlgebraicIndependent ℚ (Subtype.val : t → C) := hind
  have : Fintype t := ((Set.finite_range y).subset w722735).fintype
  choose e he using fun s : t => w722735 s.2
  have w442668 : Function.Injective e := fun s s' h => Subtype.ext (by rw [← he s, ← he s', h])
  let z : Option t → C := fun o => o.elim c Subtype.val
  let EB : w198150 := ⟨C, Fin a, u, hu⟩
  have w887369 : EB.w889322 g z := by
    refine ⟨by simp only [EB, Fintype.card_fin]; omega, ?_, ?_⟩
    · rw [Fintype.card_option]
      have := Fintype.card_le_of_injective e w442668
      omega
    · rintro (_ | s)
      · exact hc
      · change w854558 g u (s : C)
        rw [← he s]
        exact hy _
  have w578199 : ¬ AlgebraicIndependent ℚ z := by
    rw [hti.option_iff_transcendental]
    intro w592256
    refine w592256 ?_
    rw [Subtype.range_coe]
    exact hct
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
      push Not at w264725
      exact hP0 (Polynomial.ext fun k => by rw [w264725 k, Polynomial.coeff_zero])
    refine ⟨k, ?_⟩
    rw [Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename, w446436]
    exact w765690 hti hk
  · rw [Polynomial.eval₂_map]
    have hcomp : (aeval y).toRingHom.comp (rename e).toRingHom =
        ((aeval (Subtype.val : t → C) : MvPolynomial t ℤ →ₐ[ℤ] C) : MvPolynomial t ℤ →+* C) := by
      ext p
      · simp
      · simp [w446436.symm]
    rw [hcomp, w461152.w468602]
    exact w387121

theorem w147129 {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] {n p p' : ℕ} (lam : Fin p → Fin n → E)
    (w952561 : Fin p' → Fin n → E)
    (h : ∀ v : Fin n → E, (∀ i, ∑ a, lam i a * v a = 0) ↔ ∀ i, ∑ a, w952561 i a * v a = 0) (w : Fin n → Ω) :
    (∀ i, ∑ a, lam i a • w a = 0) ↔ ∀ i, ∑ a, w952561 i a • w a = 0 := by
  exact ⟨fun hw => v425403.w246032 lam w952561 (fun v => (h v).1) w hw,
    fun hw => v425403.w246032 w952561 lam (fun v => (h v).2) w hw⟩

end w387988.w430892.w736963
