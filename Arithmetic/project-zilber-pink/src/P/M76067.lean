import P.M11375

set_option autoImplicit false
namespace w399838.X
open Matrix Finset

theorem w481399 {n b : ℕ} (c : Fin n → Matrix (Fin n) (Fin n) ℤ) (h : ∀ i j k, |c i j k| ≤ b) : ∃ y : Fin n × Fin n → Matrix (Fin n) (Fin n) ℤ,
    (∀ j p q, |y j p q| ≤ ((n * n).factorial * (n * (n * n) * ((b + b) * (b + b)) + 1) ^ (n * n) : ℕ)) ∧ ∀ ω : Matrix (Fin n) (Fin n) ℚ,
      ω ∈ Submodule.span ℚ (Set.range fun j => (y j).map ((↑) : ℤ → ℚ)) ↔ ∀ i, ω * (c i).map (↑) = (c i).map (↑) * ω := by
  obtain ⟨y, e, f⟩ := v569334 (ι := Fin n × Fin n × Fin n) (κ := Fin n × Fin n) (of fun p q =>
    (if p.2.1 = q.1 then c p.1 q.2 p.2.2 else 0) - if p.2.2 = q.2 then c p.1 p.2.1 q.1 else 0) (b := b + b) fun p q => by
      refine (abs_sub _ _).trans ((add_le_add ?_ ?_).trans_eq (Nat.cast_add _ _).symm) <;> split_ifs
      exacts [h .., by simp, h .., by simp]
  let φ := (LinearEquiv.curry ℚ ℚ (Fin n) (Fin n)).trans (ofLinearEquiv ℚ)
  refine ⟨fun j => of fun a b => y j (a, b), fun j p q => by simpa using e j (p, q), fun ω => ?_⟩
  rw [show Submodule.span ℚ _ = (Submodule.span ℚ (Set.range fun j i => (y j i : ℚ))).map φ.toLinearMap by
    rw [Submodule.map_span, ← Set.range_comp]; rfl, f, Submodule.mem_map_equiv, LinearMap.mem_ker, funext_iff, Prod.forall]
  refine forall_congr' fun i => ?_
  rw [← sub_eq_zero (a := ω * _), ← Matrix.ext_iff, Prod.forall]
  refine forall₂_congr fun p q => iff_of_eq (congrArg (· = 0) ?_)
  simp [φ, mulVec, dotProduct, Fintype.sum_prod_type, sub_mul, mul_apply, apply_ite (Int.cast : ℤ → ℚ), Function.uncurry]
  exact sum_congr rfl fun _ _ => mul_comm _ _
end w399838.X
