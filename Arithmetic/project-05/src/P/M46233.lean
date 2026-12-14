module
public import P.M89084

@[expose] public section

noncomputable section
namespace w439130.v648205.w308999
open Polynomial
namespace w590787

namespace w709135

theorem w245586 {A B : Type*} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
    (φ : A →ₐ[ℚ] B) (x y : A) (R : w260135) : φ (aevalAeval x y R) = aevalAeval (φ x) (φ y) R := by
  have h : φ.comp (aevalAeval x y) = aevalAeval (φ x) (φ y) :=
    (aevalAevalEquiv ℚ B).symm.injective (by simp)
  exact congrArg (fun f : w260135 →ₐ[ℚ] B => f R) h

theorem w074637 (R : w260135) (q : ℚ[X]) : R.eval q = aevalAeval X q R := by
  have h : ((aeval q : w260135 →ₐ[ℚ[X]] ℚ[X]).restrictScalars ℚ) = aevalAeval X q :=
    (aevalAevalEquiv ℚ ℚ[X]).symm.injective (by simp)
  simpa [aeval_def] using congrArg (fun f : w260135 →ₐ[ℚ] ℚ[X] => f R) h

theorem w014149 (K : Type*) [Field K] [CharZero K] :
    Function.Injective fun n : ℕ => 1 / (n : K) := by
  intro m n h
  simpa using h

end w709135

open w709135 in
theorem w488439 (R : w260135) (η : PowerSeries ℂ) (h : aevalAeval PowerSeries.X η R = 0) (p : ℂ[X])
    (hp : (p : PowerSeries ℂ) = η) (s : ℂ) : aevalAeval s (p.eval s) R = 0 := by
  let c : ℂ[X] →ₐ[ℚ] PowerSeries ℂ := (coeToPowerSeries.algHom ℂ).restrictScalars ℚ
  have hc : ∀ f : ℂ[X], c f = (f : PowerSeries ℂ) := fun f => by simp [c]
  have hF : aevalAeval (X : ℂ[X]) p R = 0 := by
    apply coe_injective ℂ
    rw [← hc, w245586, hc, hc, coe_X, hp, h]
    simp
  have := w245586 ((aeval s : ℂ[X] →ₐ[ℂ] ℂ).restrictScalars ℚ) X p R
  rw [hF] at this
  simpa [aeval_def] using this.symm

open w709135 in
theorem w467033 (R : w260135) (hq : ∀ q : ℚ[X], R.eval q ≠ 0) (p : ℂ[X])
    (w432456 : ∀ s : ℂ, aevalAeval s (p.eval s) R = 0) :
    {n : ℕ | ∃ r : ℚ, p.eval (1 / (n : ℂ)) = r}.Finite := by
  by_contra hinf
  obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (p.natDegree + 1)
  choose! r hr using fun n (hn : n ∈ t) => ht hn
  let v : ℕ → ℚ := fun n => 1 / (n : ℚ)
  have w573381 : Set.InjOn v t := (w014149 ℚ).injOn
  set q : ℚ[X] := Lagrange.interpolate t v r
  have hqp : q.map (algebraMap ℚ ℂ) = p := by
    refine Polynomial.eq_of_degrees_lt_of_eval_index_eq t
      (v := fun n : ℕ => 1 / (n : ℂ)) (w014149 ℂ).injOn ?_ ?_ ?_
    · exact degree_map_le.trans_lt (Lagrange.degree_interpolate_lt r w573381)
    · rw [hcard]
      exact (degree_le_natDegree).trans_lt (by exact_mod_cast Nat.lt_succ_self _)
    · intro n hn
      have h1 : (1 / (n : ℂ)) = algebraMap ℚ ℂ (v n) := by simp [v]
      rw [h1, eval_map, eval₂_at_apply, Lagrange.eval_interpolate_at_node r w573381 hn, ← h1, hr n hn]
      simp
  apply hq q
  apply map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
  rw [Polynomial.map_zero]
  refine Polynomial.funext fun s => ?_
  rw [eval_zero, eval_map_algebraMap, w074637]
  have := w245586 ((aeval s : ℚ[X] →ₐ[ℚ] ℂ)) X q R
  simp only [aeval_X] at this
  rw [this, ← eval_map_algebraMap, hqp, w432456]

end w590787
end w439130.v648205.w308999
