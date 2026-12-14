import Mathlib

set_option autoImplicit false

noncomputable section

open MvPolynomial TrivSqZeroExt

namespace w675311.w561525

theorem v044035 {ι k E : Type} [Fintype ι] [Field k] [Field E] [Algebra k E] (x w : ι → E)
    (top : IntermediateField.adjoin k (Set.range x) = ⊤)
    (h : ∀ f : MvPolynomial ι k, aeval x f = 0 → ∑ i, aeval x (pderiv i f) * w i = 0) :
    ∃ D : Derivation k E E, ∀ i, D (x i) = w i := by
  classical
  obtain ⟨Φ, p1, p2⟩ : ∃ Φ : MvPolynomial ι k →ₐ[k] DualNumber E, (∀ i, (Φ (X i)).fst = x i) ∧ ∀ i, (Φ (X i)).snd = w i :=
    ⟨aeval fun i => inl (x i) + inr (w i), fun i => by simp, fun i => by simp⟩
  have f1 : ∀ f, (Φ f).fst = aeval x f := DFunLike.congr_fun
    (algHom_ext (f := (fstHom k E E).comp Φ) (g := aeval x) fun i => (p1 i).trans (aeval_X x i).symm)
  have f2 : ∀ f, (Φ f).snd = ∑ i, aeval x (pderiv i f) * w i := fun f => by
    induction f using MvPolynomial.induction_on with
    | C c =>
      rw [algHom_C, algebraMap_eq_inl']
      simp
    | add p q a b => simp only [map_add, snd_add, a, b, add_mul, Finset.sum_add_distrib]
    | mul_X p i a =>
      rw [map_mul, DualNumber.snd_mul, f1, p1, p2, a, add_comm, Finset.sum_mul]
      simp only [pderiv_mul, map_add, map_mul, aeval_X, add_mul, Finset.sum_add_distrib, pderiv_X, Pi.single_apply,
        apply_ite (aeval x), map_one, map_zero, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true, mul_right_comm]
  let a : MvPolynomial ι k →ₐ[k] E := aeval x
  obtain ⟨g, hg⟩ : ∃ g : a.range →ₐ[k] DualNumber E, ∀ P, g (a.rangeRestrict P) = Φ P :=
    ⟨AlgHom.liftOfSurjective a.rangeRestrict a.rangeRestrict_surjective Φ fun P hP =>
      TrivSqZeroExt.ext ((f1 P).trans (congrArg Subtype.val hP)) ((f2 P).trans (h P (congrArg Subtype.val hP))),
      fun _ => AlgHom.liftOfSurjective_apply _ _ _ _ _⟩
  have g1 : ∀ z, (g z).fst = z := fun z => by
    obtain ⟨P, rfl⟩ := a.rangeRestrict_surjective z
    exact (congrArg fst (hg P)).trans (f1 P)
  have : IsFractionRing a.range E := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨r, s, e⟩ := (IntermediateField.mem_adjoin_range_iff k x z).1 (top.ge IntermediateField.mem_top)
    exact ⟨a.rangeRestrict r, a.rangeRestrict s, e⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : E →ₐ[k] DualNumber E, ∀ z : a.range, σ z = g z :=
    ⟨IsLocalization.liftAlgHom (M := nonZeroDivisors a.range) (f := g) fun y => isUnit_iff_isUnit_fst.2 (by
      rw [g1]
      exact (Subtype.val_injective.ne (nonZeroDivisors.coe_ne_zero y)).isUnit), fun z => IsLocalization.lift_eq _ z⟩
  have s1 : ∀ y, (σ y).fst = y := DFunLike.congr_fun (IsLocalization.ringHom_ext (nonZeroDivisors a.range)
    (j := ((fstHom k E E).comp σ).toRingHom) (k := RingHom.id E) (RingHom.ext fun z => (congrArg fst (hσ z)).trans (g1 z)))
  refine ⟨Derivation.mk' ((sndHom E E).restrictScalars k ∘ₗ σ.toLinearMap) fun u v => ?_, fun i => ?_⟩
  · change (σ (u * v)).snd = u * (σ v).snd + v * (σ u).snd
    rw [map_mul, DualNumber.snd_mul, s1, s1, mul_comm v]
  · change (σ (x i)).snd = w i
    rw [← p2, ← hg, ← hσ]
    exact congrArg (fun y => (σ y).snd) (aeval_X x i).symm

end w675311.w561525
