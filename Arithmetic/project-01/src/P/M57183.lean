import P.M93984
import P.M21623
set_option autoImplicit false

open Polynomial

namespace w675311.B
open w526792

theorem w231490 : w639336 → w174305 → v160468 := fun _ ad K Ω _ _ _ _ _ _ p τ E f w465623 hE σ _ _ O u i B ι _ s fg w269440 hs => by
  have := IsAlgClosure.isAlgClosed K (K := Ω)
  have : IsAlgClosed E := by
    rw [show E = (algebraicClosure (IntermediateField.adjoin ℚ (Set.range (algebraMap K Ω ∘ τ))) Ω).restrictScalars ℚ from
      IntermediateField.ext fun z => (hE z).trans mem_algebraicClosure_iff.symm]
    exact (algebraicClosure.isAlgClosure _ Ω).isAlgClosed
  rcases ad K Ω p τ E f w465623 hE σ O u i w269440 with h | ⟨q, w, θ, V, χ, ev, a1, a2, a3, w560602, w531508, w142267, a7, w955566, w595379, w747348, w583709⟩
  · obtain ⟨φ⟩ := w646030 (B.fg_iff_finiteType.1 fg)
    refine ⟨φ, fun a => ?_⟩
    generalize φ (s a) = e
    have i := ((hE e).1 e.2).isIntegral
    have l : ∀ y : IntermediateField.adjoin ℚ (Set.range (algebraMap K Ω ∘ τ)), algebraMap _ Ω y ∈ E := fun y =>
      (hE _).2 (isAlgebraic_algebraMap y)
    exact ⟨h e.2, fun D k => w107538 D (fun y => k _ (IntermediateField.adjoin_le_iff (T := (algebraMap K Ω).toRatAlgHom.fieldRange).2
      (Set.range_comp_subset_range τ _) y.2) (h (l y))) (h e.2) (minpoly.aeval _ _)
      ((minpoly.irreducible i).separable.aeval_derivative_ne_zero (minpoly.aeval _ _)) (h (inv_mem (pm l e.2 _)))⟩
  have := Fintype.ofFinite ι
  choose k hk using fun a => (hs a).2
  choose a b c1 c2 using fun j => w747348 (k j) (hk j ▸ (hs j).1)
  obtain ⟨φ, ρ, x, d1, d2, ⟨d3, w485701⟩, w531433⟩ := v224196 (g := χ.derivative * ∏ j, b j) (fun n => by
    by_cases z : n = 0
    · simp [z]
    simpa using (ValuationSubring.valuation_le_one_iff _ _).1 (w269440.2.2 (MvPolynomial.C (n : ℚ)⁻¹) (by simpa using z) (by simp)).le)
    a1 a2 a3 (fun P => (w560602 P).2) w531508 w142267 a7 w955566 (by simp only [eval₂_mul, eval₂_finsetProd, map_mul, map_prod, w595379, c1]; simp) fg
  have w169804 : ∀ P, ρ P ∈ O := d1 O.toSubring a3
  have w726451 := w683302 w169804 w142267 d2
  have w396367 : ∀ y, y ∣ χ.derivative * ∏ j, b j → y.eval₂ ρ x ≠ 0 ∧ (y.eval₂ ρ x)⁻¹ ∈ O := fun y ⟨y', e⟩ => by
    rw [e, eval₂_mul] at d3 w485701
    have := mul_mem w485701 (pm w169804 w726451 y')
    rw [mul_inv, inv_mul_cancel_right₀ (right_ne_zero_of_mul d3)] at this
    exact ⟨left_ne_zero_of_mul d3, this⟩
  refine ⟨φ, fun j => ?_⟩
  obtain ⟨n, m⟩ := w396367 (b j) ((Finset.dvd_prod_of_mem b (Finset.mem_univ j)).mul_left _)
  rw [show (φ (s j) : Ω) = _ from (eq_mul_inv_iff_mul_eq₀ n).2 (w531433 (s j) (a j) (b j) (hk j ▸ c2 j))]
  refine ⟨mul_mem (pm w169804 w726451 _) m, fun D w374330 => ?_⟩
  let S : Subring Ω :=
    { carrier := {y | y ∈ O ∧ D y ∈ O}
      mul_mem' := fun {y z} p q => ⟨mul_mem p.1 q.1, D.leibniz y z ▸ add_mem (mul_mem p.1 q.2) (mul_mem q.1 p.2)⟩
      one_mem' := ⟨one_mem _, by simp⟩
      add_mem' := fun {y z} p q => ⟨add_mem p.1 q.1, map_add D y z ▸ add_mem p.2 q.2⟩
      zero_mem' := ⟨zero_mem _, by simp⟩
      neg_mem' := fun {y} p => ⟨neg_mem p.1, map_neg D y ▸ neg_mem p.2⟩ }
  have w644929 := d1 S fun v => ⟨a3 v, w583709 D w374330 v⟩
  have w394176 : x ∈ S := ⟨w726451, w107538 D (fun P => (w644929 P).2) w726451 d2 (w396367 _ (dvd_mul_right _ _)).1 (w396367 _ (dvd_mul_right _ _)).2⟩
  refine (S.mul_mem (pm w644929 w394176 _) ⟨m, ?_⟩).2
  rw [Derivation.leibniz_inv]
  exact mul_mem (neg_mem (pow_mem m 2)) (pm w644929 w394176 _).2

end w675311.B
