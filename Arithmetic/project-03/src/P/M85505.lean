module
public import P.M90199

@[expose] public section

noncomputable section
namespace w439130.w364882
open MvPolynomial

namespace w006047

variable {τ L : Type} [Fintype τ] [Field L] [Algebra (MvPolynomial τ ℚ) L]
  [Algebra (FractionRing (MvPolynomial τ ℚ)) L]
  [IsScalarTower (MvPolynomial τ ℚ) (FractionRing (MvPolynomial τ ℚ)) L]
  [FiniteDimensional (FractionRing (MvPolynomial τ ℚ)) L]

theorem w010266 (w209814 : w582619) (hCS : w465284) (G : ℕ → ℕ)
    (P : ℕ → Subalgebra (MvPolynomial τ ℚ) L → Prop) (m₀ δ : ℕ) (e : Fin δ → L) (D : MvPolynomial τ ℚ)
    (w848696 : Subalgebra (MvPolynomial τ ℚ) L) (hinj : Function.Injective (algebraMap (MvPolynomial τ ℚ) L))
    (he : LinearIndependent (MvPolynomial τ ℚ) e)
    (w474133 : Subalgebra.toSubmodule w848696 = Submodule.span (MvPolynomial τ ℚ) (Set.range e)) (hD : D ≠ 0)
    (w818067 : ∀ x : L, IsIntegral (MvPolynomial τ ℚ) x → D • x ∈ w848696) (w157548 : w534333 (Subalgebra.toSubmodule w848696))
    (hP₀ : P m₀ w848696)
    (w424931 : ∀ k (O O' : Subalgebra (MvPolynomial τ ℚ) L), P (G^[k] m₀) O → w848696 ≤ O →
      (O' : Set L) = w036980 (w008211 O D) → P (G^[k + 1] m₀) O') :
    ∃ j ≤ δ * D.totalDegree, ∃ O : Subalgebra (MvPolynomial τ ℚ) L, P (G^[j] m₀) O ∧ w848696 ≤ O ∧
      (Subalgebra.toSubmodule O).FG ∧ ∀ x : L, IsIntegral (MvPolynomial τ ℚ) x → x ∈ O := by
  classical
  let Ok : Subalgebra (MvPolynomial τ ℚ) L → Prop := fun O =>
    (Subalgebra.toSubmodule O).FG ∧ w848696 ≤ O ∧ w534333 (Subalgebra.toSubmodule O)
  have hnext : ∀ O, Ok O → ∃ O' : Subalgebra (MvPolynomial τ ℚ) L, (O' : Set L) = w036980 (w008211 O D) ∧
      O ≤ O' ∧ (Subalgebra.toSubmodule O').FG ∧
      (w534333 (Subalgebra.toSubmodule O) → w534333 (Subalgebra.toSubmodule O')) ∧
      (O' ≤ O → ∀ x : L, IsIntegral (MvPolynomial τ ℚ) x → x ∈ O) :=
    fun O hO => w209814 τ L O D hO.1 hD fun x hx => hO.2.1 (w818067 x hx)
  let w319538 : {O // Ok O} → {O // Ok O} := fun O =>
    ⟨Classical.choose (hnext O.1 O.2), (Classical.choose_spec (hnext O.1 O.2)).2.2.1,
      O.2.2.1.trans (Classical.choose_spec (hnext O.1 O.2)).2.1,
      (Classical.choose_spec (hnext O.1 O.2)).2.2.2.1 O.2.2.2⟩
  have w467254 : (Subalgebra.toSubmodule w848696).FG := by
    rw [w474133]; exact Submodule.fg_span (Set.finite_range e)
  let seq : ℕ → {O // Ok O} := fun k => w319538^[k] ⟨w848696, w467254, le_rfl, w157548⟩
  have hseq : ∀ k, seq (k + 1) = w319538 (seq k) := fun k => Function.iterate_succ_apply' _ _ _
  have hmono : Monotone fun k => Subalgebra.toSubmodule (seq k).1 := by
    refine monotone_nat_of_le_succ fun k => ?_
    rw [hseq k]
    exact (Classical.choose_spec (hnext (seq k).1 (seq k).2)).2.1
  have hP : ∀ k, P (G^[k] m₀) (seq k).1 := by
    intro k
    induction k with
    | zero => exact hP₀
    | succ k ih =>
      rw [hseq k]
      exact w424931 k _ _ ih (seq k).2.2.1 (Classical.choose_spec (hnext (seq k).1 (seq k).2)).1
  obtain ⟨j, hj, hle⟩ := hCS τ L δ e D (fun k => Subalgebra.toSubmodule (seq k).1) hinj he hD hmono
    (fun i => by
      show e i ∈ Subalgebra.toSubmodule (seq 0).1
      exact w474133 ▸ Submodule.subset_span (Set.mem_range_self i))
    (fun k => (seq k).2.2.2)
    (fun k x hx => by
      have hint : IsIntegral (MvPolynomial τ ℚ) x := IsIntegral.of_mem_of_fg _ (seq k).2.1 x hx
      rw [← w474133]; exact w818067 x hint)
  refine ⟨j, hj, (seq j).1, hP j, (seq j).2.2.1, (seq j).2.1, ?_⟩
  have h := (Classical.choose_spec (hnext (seq j).1 (seq j).2)).2.2.2.2
  rw [hseq j] at hle
  exact h hle

end w006047
end w439130.w364882
