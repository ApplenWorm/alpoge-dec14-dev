import P.M09355
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w901613.w546555
open MvPolynomial IntermediateField E291425
open w955610 (v343061)
variable {κ : Type} [Field κ]

theorem w034817 (Ω : Type) [Field Ω] [Algebra κ Ω] [IsAlgClosed Ω] [Algebra (w196953 κ) Ω] [IsScalarTower κ (w196953 κ) Ω]
    [Algebra.IsAlgebraic (w196953 κ) Ω] [IsAlgClosed κ] [CharZero κ] (w073250 : w811773) (w236196 : w838171) {f : v838904 κ 2} (d2 : 2 ≤ f.d)
    {A B : w704041 κ 2} {m : ℕ} (hA : A.IsHomogeneous m) (hB : B.IsHomogeneous m) (w753228 : Transcendental κ (v099498 A B))
    (al : IsAlgebraic κ⟮algebraMap (w196953 κ) Ω (v099498 A B)⟯ (algebraMap (w196953 κ) Ω (v099498 (f.pull A) (f.pull B)))) : w050903 f := by
  obtain ⟨x, hx⟩ : ∃ x : Fin (2 + 1) → Ω, ∀ P : w704041 κ 2, aeval x P = algebraMap (w196953 κ) Ω (algebraMap (w704041 κ 2) (w196953 κ) P) :=
    ⟨_, fun P => (AlgHom.congr_fun (aeval_unique ((IsScalarTower.toAlgHom κ (w196953 κ) Ω).comp
      (IsScalarTower.toAlgHom κ (w704041 κ 2) (w196953 κ)))) P).symm⟩
  have ind : AlgebraicIndependent κ x := algebraicIndependent_iff_injective_aeval.2 fun a b h =>
    IsFractionRing.injective (w704041 κ 2) (w196953 κ) ((algebraMap (w196953 κ) Ω).injective ((hx a).symm.trans (h.trans (hx b))))
  have w382937 : ∀ P : w704041 κ 2, aeval x P ∈ adjoin κ (Set.range x) := fun P => algebra_adjoin_le_adjoin κ _ (by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩)
  have w841755 : ∀ b : w196953 κ, algebraMap (w196953 κ) Ω b ∈ adjoin κ (Set.range x) := fun b => by
    obtain ⟨P, Q, -, rfl⟩ := IsFractionRing.div_surjective (A := w704041 κ 2) b
    rw [map_div₀, ← hx, ← hx]; exact div_mem (w382937 P) (w382937 Q)
  have alg : ∀ a : Ω, IsAlgebraic (adjoin κ (Set.range x)) a := fun a =>
    (Algebra.IsAlgebraic.isAlgebraic (R := w196953 κ) a).ringHom_of_comp_eq
      ((algebraMap (w196953 κ) Ω).codRestrict (adjoin κ (Set.range x)) w841755) (RingHom.id Ω) (RingHom.injective _) (RingHom.ext fun _ => rfl)
  obtain ⟨φ, -, hφ⟩ := w073250.2 κ Ω f d2 x ind alg
  have eg : ∀ A B : w704041 κ 2, algebraMap (w196953 κ) Ω (v099498 A B) = aeval x A / aeval x B := fun A B => by
    rw [hx, hx]; exact map_div₀ _ _ _
  have mu : algebraMap (w196953 κ) Ω (v099498 A B) ∈ adjoin κ (v343061 x) := by rw [eg]; exact w308296 hA hB (ind.ne_zero 0)
  have h1 := (hφ 1).app
  rw [f.v400021] at h1
  have hp : ∀ A : w704041 κ 2, (φ ^ 1) (aeval x A) = aeval x (f.pull A) := fun A => by
    rw [comp_aeval_apply, v838904.w506261]; exact congrArg (aeval · A) (funext h1)
  refine w236196 κ Ω f d2 1 x (φ ^ 1) (algebraMap (w196953 κ) Ω (v099498 A B)) one_pos ⟨hφ 1, isAlgebraic_algebraMap (⟨_, mu⟩ : adjoin κ (v343061 x)),
    (transcendental_algebraMap_iff (algebraMap (w196953 κ) Ω).injective).2 w753228, ?_⟩ mu
  have e : (φ ^ 1) (algebraMap (w196953 κ) Ω (v099498 A B)) = algebraMap (w196953 κ) Ω (v099498 (f.pull A) (f.pull B)) := by
    rw [eg, eg, map_div₀, hp, hp]
  rw [e]; exact al

end w901613.w546555
