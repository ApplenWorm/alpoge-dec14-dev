module
public import P.M69832
public import P.M54617

@[expose] public section

noncomputable section

namespace w439130.w611278.w808686

open MvPolynomial w439130.V.w618655 w439130.w364882 w439130.v587466 w439130.w056416 w439130.w611278 Fintype
open scoped Nat

variable {g M : ℕ}

private lemma w402555 {B K ι : Type} [CommRing B] [Field K] [Algebra B K]
    (y : ι → K) (n : ℕ) :
    w189907 B y n = Submodule.span B (Set.range (w383236 y : (Fin n → ι) → K)) := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · induction n with
    | zero =>
      rw [w189907, pow_zero, Submodule.one_eq_span]
      refine Submodule.span_mono ?_
      rintro _ rfl
      exact ⟨Fin.elim0, by simp [w383236]⟩
    | succ n ih =>
      rw [w189907, pow_succ]
      refine Submodule.mul_le.2 fun a ha b hb => ?_
      have ha' : a ∈ Submodule.span B (Set.range (w383236 y : (Fin n → ι) → K)) := ih ha
      have hmul : Submodule.span B (Set.range (w383236 y : (Fin n → ι) → K)) *
          Submodule.span B (Set.range y) ≤
          Submodule.span B (Set.range (w383236 y : (Fin (n + 1) → ι) → K)) := by
        rw [Submodule.span_mul_span]
        refine Submodule.span_le.2 ?_
        rintro _ ⟨_, ⟨β, rfl⟩, _, ⟨i, rfl⟩, rfl⟩
        refine Submodule.subset_span ⟨Fin.snoc β i, ?_⟩
        simp [w383236, Fin.prod_univ_castSucc]
      exact hmul (Submodule.mul_mem_mul ha' hb)
  · rintro _ ⟨β, rfl⟩
    exact w378628 B y β

theorem w923860 {B K ι : Type} [CommRing B] [Nontrivial B] [Field K] [Algebra B K] [Fintype ι]
    (y : ι → K) (n : ℕ) : Module.finrank B (w189907 B y n) ≤ Fintype.card ι ^ n := by
  rw [w402555]
  have h := finrank_range_le_card (R := B) (w383236 y : (Fin n → ι) → K)
  rw [Fintype.card_fun, Fintype.card_fin] at h
  exact h

end w439130.w611278.w808686
