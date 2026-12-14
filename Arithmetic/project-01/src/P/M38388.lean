import Mathlib
set_option autoImplicit false

noncomputable section
open Matrix Submodule Set

namespace w675311.w424436
variable {m N : ℕ}

theorem w074208 {R : Type} [CommRing R] {w : Fin m → Fin N → R} {S : Fin m → Fin N} (h : (Matrix.of fun i j => w i (S j)) = 1) (c : Fin m → R) (j : Fin m) :
    (∑ i, c i • w i) (S j) = c j := by
  have := congrFun (vecMul_one c) j
  rw [← h] at this
  rw [Finset.sum_apply]
  exact this

theorem w281208 {R k : Type} [CommRing R] [Field k] (φ : R →+* k) {w : Fin m → Fin N → R} {S : Fin m → Fin N} (h : (Matrix.of fun i j => w i (S j)) = 1) :
    (Matrix.of fun i j => φ (w i (S j))) = 1 ∧ LinearIndependent k fun i j => φ (w i j) := by
  have e : (Matrix.of fun i j => φ (w i (S j))) = 1 := (congrArg φ.mapMatrix h).trans (map_one _)
  exact ⟨e, Fintype.linearIndependent_iff.2 fun c z j => (w074208 (w := fun i j => φ (w i j)) e c j).symm.trans (congrFun z _)⟩

theorem w395834 {k : Type} [Field k] {w u : Fin m → Fin N → k} (l : LinearIndependent k w) (h : ∀ i, w i ∈ span k (range u)) :
    span k (range w) = span k (range u) :=
  eq_of_le_of_finrank_le (span_le.2 (range_subset_iff.2 h)) ((finrank_range_le_card u).trans_eq (finrank_span_eq_card l).symm)

theorem w399324 {k : Type} [Field k] {u : Fin m → Fin N → k} (l : LinearIndependent k u) : ∃ S : Fin m → Fin N, (Matrix.of fun i j => u i (S j)).det ≠ 0 := by
  have t : span k (range (Matrix.of u).col) = ⊤ := eq_top_of_finrank_eq (by
    rw [← rank_eq_finrank_span_cols, LinearIndependent.rank_matrix (M := Matrix.of u) l, Module.finrank_fintype_fun_eq_card])
  by_contra! z
  have : (detRowAlternating (n := Fin m) (R := k)).toMultilinearMap = 0 :=
    MultilinearMap.ext_of_span_eq_top (fun _ => t) fun S => (det_transpose _).symm.trans (z S)
  exact one_ne_zero ((det_one (n := Fin m) (R := k)).symm.trans (DFunLike.congr_fun this (1 : Matrix (Fin m) (Fin m) k)))

theorem w897455 {F : Type} [Field F] (O : ValuationSubring F) {u : Fin m → Fin N → F} (l : LinearIndependent F u) :
    ∃ (w : Fin m → Fin N → O) (S : Fin m → Fin N), (Matrix.of fun i j => w i (S j)) = 1 ∧ ∀ i, (fun j => (w i j : F)) ∈ span F (range u) := by
  obtain ⟨S₀, n⟩ := w399324 l
  have : Nonempty (Fin m → Fin N) := ⟨S₀⟩
  obtain ⟨S, h⟩ := Finite.exists_max fun S : Fin m → Fin N => O.valuation (Matrix.of fun i j => u i (S j)).det
  obtain ⟨A, hA⟩ : ∃ A, A = Matrix.of fun i j => u i (S j) := ⟨_, rfl⟩
  rw [← hA] at h
  have p : 0 < O.valuation A.det := ((Valuation.pos_iff _).2 n).trans_le (h S₀)
  have d : IsUnit A.det := Ne.isUnit ((Valuation.pos_iff _).1 p)
  have q : ∀ i j, (A⁻¹ * Matrix.of u) i j ∈ O := fun i j => by
    have e : A.det * (A⁻¹ * Matrix.of u) i j = (Matrix.of fun a b => u a (Function.update S i j b)).det := by
      refine (congrFun (det_smul_inv_mulVec_eq_cramer A (fun a => u a j) d) i).trans ((cramer_apply _ _ _).trans (congrArg det (Matrix.ext fun a b => ?_)))
      rw [updateCol_apply, hA, of_apply, of_apply, Function.update_apply]
      split_ifs <;> rfl
    have := h (Function.update S i j)
    rw [← e, map_mul] at this
    exact (O.valuation_le_one_iff _).1 ((mul_le_iff_le_one_right p).1 this)
  refine ⟨fun i j => ⟨_, q i j⟩, S, Matrix.ext fun i j => Subtype.ext ?_, fun i => (mem_span_range_iff_exists_fun F).2 ⟨A⁻¹ i, funext fun j => ?_⟩⟩
  · refine Eq.trans (b := (A⁻¹ * A) i j) (congrArg (fun B : Matrix (Fin m) (Fin m) F => (A⁻¹ * B) i j) hA).symm ?_
    rw [nonsing_inv_mul A d, one_apply, one_apply]
    split_ifs <;> rfl
  · rw [Finset.sum_apply]
    rfl

end w675311.w424436
