import Mathlib

set_option autoImplicit false
noncomputable section
namespace w258468.w382974
open MvPolynomial IntermediateField Set
open scoped IntermediateField.algebraAdjoinAdjoin
theorem hom {F L σ : Type} [Field F] [Field L] [Algebra F L] {x x' : σ → L} (h : ∀ P : MvPolynomial σ F, aeval x P = 0 ↔ aeval x' P = 0) :
    ∃ g : adjoin F (range x) →ₐ[F] L, ∀ o, g ⟨x o, subset_adjoin _ _ ⟨o, rfl⟩⟩ = x' o := by
  let q : MvPolynomial σ F →ₐ[F] Algebra.adjoin F (range x) := (aeval x).codRestrict _ fun P => by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨P, rfl⟩
  have s : Function.Surjective q := fun a => ((Algebra.adjoin_range_eq_range_aeval F x).le a.2).imp fun _ e => Subtype.ext e
  obtain ⟨g, e⟩ : ∃ g : Algebra.adjoin F (range x) →ₐ[F] L, ∀ P, g (q P) = aeval x' P :=
    ⟨AlgHom.liftOfSurjective q s (aeval x') fun P m => (h P).1 (congrArg Subtype.val (show q P = 0 from m)), fun P => AlgHom.liftOfSurjective_apply _ _ _ _ P⟩
  have i : Function.Injective g := (injective_iff_map_eq_zero g).2 fun a z => by
    obtain ⟨P, rfl⟩ := s a
    exact Subtype.ext ((h P).2 ((e P).symm.trans z))
  refine ⟨IsFractionRing.liftAlgHom i, fun o => ?_⟩
  rw [show (⟨x o, subset_adjoin _ _ ⟨o, rfl⟩⟩ : adjoin F (range x)) = algebraMap _ _ (q (X o)) from Subtype.ext (aeval_X x o).symm]
  rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  exact (e _).trans (aeval_X _ o)
theorem fin {F L σ : Type} [Field F] [Field L] [Algebra F L] (x : ℕ → σ → L) {S : Set (IntermediateField F L)} (f : S.Finite) (m : ∀ i, adjoin F (range (x i)) ∈ S)
    (f' : ∀ W ∈ S, Finite (W →ₐ[F] L)) : ∃ i j, j ≠ i ∧ adjoin F (range (x i)) = adjoin F (range (x j)) ∧ (x i = x j ∨ ∃ P : MvPolynomial σ F, aeval (x i) P = 0 ∧ aeval (x j) P ≠ 0) := by
  by_contra n
  have := f.to_subtype
  obtain ⟨W, hW⟩ := Finite.exists_infinite_fiber fun i => (⟨_, m i⟩ : S)
  have e : ∀ i j : (fun i => (⟨_, m i⟩ : S)) ⁻¹' {W}, adjoin F (range (x i)) = adjoin F (range (x j)) := fun i j => congrArg Subtype.val (Eq.trans i.2 j.2.symm)
  have c : ∀ (i j : (fun i => (⟨_, m i⟩ : S)) ⁻¹' {W}) (P : MvPolynomial σ F), aeval (x i) P = 0 → aeval (x j) P = 0 := fun i j P z => by_contra fun u =>
    n ⟨i, j, fun q => u (by rw [q]; exact z), e i j, .inr ⟨P, z, u⟩⟩
  obtain ⟨i⟩ := hW.nonempty
  choose g hg using fun j => hom fun P => ⟨c i j P, c j i P⟩
  have := f' _ (m i)
  obtain ⟨a, b, p, q⟩ := Finite.exists_ne_map_eq_of_infinite g
  exact n ⟨b, a, fun u => p (Subtype.ext u), e b a, .inl (_root_.funext fun o => by rw [← hg a, ← hg b, q])⟩
end w258468.w382974
