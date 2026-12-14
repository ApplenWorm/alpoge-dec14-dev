module
public import P.M48323

@[expose] public section

noncomputable section

namespace w439130.w408040.w064542

open Function Matrix

namespace w199437

variable {F : Type} [Field F] {κ : Type} {n : ℕ}

def w117298 (z : κ → F) (y : Fin n → κ → F) (I : Fin (n + 1) → κ) : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  Matrix.of fun j i => (Fin.cons z y : Fin (n + 1) → κ → F) j (I i)

theorem w574411 (z : κ → F) (y : Fin n → κ → F) (I : Fin (n + 1) → κ) :
    (w117298 z y I).det = w078202 z y I :=
  rfl

omit [Field F] in
theorem w106356 [CommRing F] [DecidableEq κ] (z : κ → F) (y : Fin n → κ → F) (I : Fin (n + 1) → κ) (i : Fin (n + 1)) (l : κ) :
    (w117298 z y I).updateCol i (fun k => (Fin.cons z y : Fin (n + 1) → κ → F) k l) =
      w117298 z y (update I i l) := by
  ext j i'
  rw [Matrix.updateCol_apply]
  by_cases h : i' = i
  · subst h
    simp [w117298]
  · simp [w117298, h]

theorem w542008 [DecidableEq κ] (z : κ → F) (y : Fin n → κ → F) (I : Fin (n + 1) → κ)
    (l : κ) (i : Fin (n + 1)) :
    ((w117298 z y I)⁻¹ *ᵥ fun k => (Fin.cons z y : Fin (n + 1) → κ → F) k l) i =
      w078202 z y (update I i l) / w078202 z y I := by
  rw [Matrix.inv_def, Matrix.smul_mulVec, ← Matrix.cramer_eq_adjugate_mulVec, Pi.smul_apply,
    Matrix.cramer_apply, w106356, w574411, w574411, Ring.inverse_eq_inv',
    smul_eq_mul, div_eq_inv_mul]

theorem w121297 (z : κ → F) (y : Fin n → κ → F) (I : Fin (n + 1) → κ) (σ : Equiv.Perm (Fin (n + 1))) :
    w078202 z y (I ∘ σ) = Equiv.Perm.sign σ * w078202 z y I :=
  Matrix.det_permute' σ (w117298 z y I)

theorem w399624 [DecidableEq κ] (z : κ → F) (y : Fin n → κ → F) (b : κ) (hp : w078202 z y ≠ 0)
    (hb : z b ≠ 0) : ∃ I : Fin (n + 1) → κ, I 0 = b ∧ w078202 z y I ≠ 0 := by
  obtain ⟨I, hI⟩ := Function.ne_iff.mp hp
  replace hI : w078202 z y I ≠ 0 := hI
  set M := w117298 z y I
  set u := M⁻¹ *ᵥ fun k => (Fin.cons z y : Fin (n + 1) → κ → F) k b
  have w557112 : IsUnit M.det := (isUnit_iff_ne_zero).mpr hI
  have hu : u ≠ 0 := by
    intro h0
    have w344452 : M *ᵥ u = fun k => (Fin.cons z y : Fin (n + 1) → κ → F) k b := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M w557112, Matrix.one_mulVec]
    rw [h0, Matrix.mulVec_zero] at w344452
    exact hb (by simpa using (congrFun w344452 0).symm)
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hu
  have hj' : w078202 z y (update I j b) ≠ 0 := by
    intro h0
    apply hj
    simp only [u, M, w542008 z y I, h0, zero_div, Pi.zero_apply]
  refine ⟨update I j b ∘ Equiv.swap 0 j, by simp, ?_⟩
  rw [w121297]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap 0 j)) with h | h <;> simp [h, hj']

theorem w798656 (M : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (hM : M.det ≠ 0) :
    (Matrix.of fun j k : Fin n => M⁻¹ j.succ k.succ).det * M.det = M 0 0 := by
  set A := M⁻¹.updateRow 0 (Pi.single 0 1)
  have w571516 : A * M = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F).updateRow 0 (M 0) := by
    ext j i
    cases j using Fin.cases with
    | zero => simp [A, Matrix.mul_apply, Pi.single_apply]
    | succ j =>
      rw [Matrix.updateRow_ne (Fin.succ_ne_zero j), Matrix.mul_apply]
      simp only [A, Matrix.updateRow_ne (Fin.succ_ne_zero j)]
      rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul M ((isUnit_iff_ne_zero).mpr hM)]
  have hA : A.det = (Matrix.of fun j k : Fin n => M⁻¹ j.succ k.succ).det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    simp [A, Fin.succ_ne_zero, Matrix.submatrix]
  have hB : ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F).updateRow 0 (M 0)).det = M 0 0 := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have h1 : (Matrix.of fun i j : Fin n => if i = j then (1 : F) else 0) = 1 := by
      ext i j
      simp [Matrix.one_apply]
    simp [Matrix.one_apply, Fin.succ_ne_zero, Matrix.submatrix, h1]
  rw [← hA, ← Matrix.det_mul, w571516, hB]

end w199437

open w199437

theorem v479796 : w199437 := by
  intro F _ v r n z y b hp hb
  obtain ⟨I₁, w439283, hI₁⟩ := w399624 z y b hp hb
  have : Nonempty {J : Fin (n + 1) → Fin (r + 1) // J 0 = b} := ⟨⟨I₁, w439283⟩⟩
  obtain ⟨⟨I, w142204⟩, hmax⟩ :=
    Finite.exists_max fun J : {J : Fin (n + 1) → Fin (r + 1) // J 0 = b} => v (w078202 z y J)
  have hpos : 0 < v (w078202 z y I) :=
    (v.pos hI₁).trans_le (hmax ⟨I₁, w439283⟩)
  have hI : w078202 z y I ≠ 0 := v.pos_iff.mp hpos
  refine ⟨Matrix.of fun j k => (w117298 z y I)⁻¹ j.succ k.succ, fun j => (w117298 z y I)⁻¹ j.succ 0, fun j l => ?_, ?_⟩
  · have w908846 : ∑ k, (Matrix.of fun j k : Fin n => (w117298 z y I)⁻¹ j.succ k.succ) j k * y k l +
        (w117298 z y I)⁻¹ j.succ 0 * z l =
        ((w117298 z y I)⁻¹ *ᵥ fun k => (Fin.cons z y : Fin (n + 1) → Fin (r + 1) → F) k l) j.succ := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, add_comm]
      simp
    rw [w908846, w542008 z y I, map_div₀, div_le_one hpos]
    exact hmax ⟨update I j.succ l, by rw [update_of_ne (Fin.succ_ne_zero j).symm, w142204]⟩
  · have w557112 := w798656 (w117298 z y I) (by rwa [w574411])
    have w085086 : w117298 z y I 0 0 = z b := by simp [w117298, w142204]
    rw [w574411, w085086] at w557112
    rw [← w557112, map_mul]
    exact mul_le_mul_of_nonneg_left 
      (le_ciSup (Set.finite_range fun J => v (w078202 z y J)).bddAbove I) (v.nonneg _)

end w439130.w408040.w064542
