import P.M21994
import P.M65233

namespace w595962

open Matrix w588922

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E : Matrix κ κ ℤ} {N : ℕ}

section
variable {ι S : Type} [Fintype ι] [DecidableEq ι] [CommRing S]

private def v431274 (M : Matrix ι ι (Matrix κ κ S)) : Matrix (κ × ι) (κ × ι) S := of fun p q => M p.2 q.2 p.1 q.1

omit [DecidableEq κ] [DecidableEq ι] in
private theorem w438712 (M M' : Matrix ι ι (Matrix κ κ S)) : v431274 (M * M') = v431274 M * v431274 M' := by
  ext p q
  simp [v431274, mul_apply, Fintype.sum_prod_type_right, Matrix.sum_apply]

omit [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] [CommRing S] in
private theorem w293286 : Function.Bijective (v431274 : Matrix ι ι (Matrix κ κ S) → _) :=
  ⟨fun _ _ e => by ext i k a b; exact congrFun₂ e (a, i) (b, k),
    fun T => ⟨of fun i k => of fun a b => T (a, i) (b, k), rfl⟩⟩

omit [Fintype κ] [DecidableEq κ] [Fintype ι] in
private theorem w758324 (A : Matrix κ κ S) :
    v431274 (diagonal fun _ : ι => A) = blockDiagonal fun _ => A := by
  ext p q
  simp only [v431274, of_apply, diagonal_apply, blockDiagonal_apply]
  split_ifs <;> rfl

private theorem w450085 {T : Matrix κ κ ℤ} :
    T ∈ w731685 j ↔ j * T.map ((↑) : ℤ → ℝ) = T.map ((↑) : ℤ → ℝ) * j := by
  simp only [w731685, Subring.mem_comap, Subring.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
  rfl

private theorem w449715 {M : Matrix ι ι (Matrix κ κ ℤ)} :
    v431274 M ∈ w731685 (blockDiagonal fun _ : ι => j) ↔ ∀ i k, M i k ∈ w731685 j := by
  have e : (v431274 M).map ((↑) : ℤ → ℝ) = v431274 (M.map fun A => A.map (↑)) := rfl
  rw [w450085, e, ← w758324, ← w438712, ← w438712, w293286.1.eq_iff, ← ext_iff]
  simp only [diagonal_mul, mul_diagonal, map_apply, w450085]

omit [DecidableEq κ] in
private theorem w245983 {P : Matrix κ κ ℝ} (h : P.PosDef) : (blockDiagonal fun _ : ι => P).PosDef := by
  refine .of_dotProduct_mulVec_pos (isHermitian_blockDiagonal_iff.2 fun _ => h.1) fun x hx => ?_
  have e : star x ⬝ᵥ (blockDiagonal fun _ : ι => P) *ᵥ x =
      ∑ i, star (fun a => x (a, i)) ⬝ᵥ P *ᵥ fun a => x (a, i) := by
    simp [dotProduct, mulVec, Fintype.sum_prod_type_right, blockDiagonal_apply]
  obtain ⟨p, hp⟩ := Function.ne_iff.1 hx
  rw [e]
  exact Finset.sum_pos' (fun _ _ => h.posSemidef.dotProduct_mulVec_nonneg _)
    ⟨p.2, Finset.mem_univ _, h.dotProduct_mulVec_pos (Function.ne_iff.2 ⟨p.1, hp⟩)⟩

private theorem v431334.v440608 (h : v431334 j E) :
    v431334 (blockDiagonal fun _ : ι => j) (blockDiagonal fun _ : ι => E) where
  square := by
    rw [← blockDiagonal_mul, ← blockDiagonal_one, ← blockDiagonal_neg]
    simp only [h.square]
    rfl
  alternating := by
    rw [blockDiagonal_transpose, ← blockDiagonal_neg]
    simp only [h.alternating]
    rfl
  positive := by
    rw [blockDiagonal_transpose, blockDiagonal_map _ _ Int.cast_zero, ← blockDiagonal_mul]
    exact w245983 h.positive
  w650114 := by
    rw [det_blockDiagonal]
    exact IsUnit.prod_univ_iff.2 fun _ => h.w650114

end

private theorem v431334.v464556 (h : v431334 j E) {F Γ : Matrix κ κ ℤ} {d : ℕ} (hd : d ≠ 0)
    (hΓ : Γ ∈ w731685 j) (hF : IsUnit F.det) (alt : Fᵀ = -F) (e : d • F = Γᵀ * E * Γ) : v431334 j F := by
  refine ⟨h.square, alt, ?_, hF⟩
  have w557112 : Γ.det ≠ 0 := fun h0 => by
    have := congrArg det e
    rw [det_mul, h0, mul_zero, ← Nat.cast_smul_eq_nsmul ℤ, det_smul] at this
    exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hd)) hF.ne_zero this
  have hinj : Function.Injective (Γ.map ((↑) : ℤ → ℝ)).mulVec := by
    refine mulVec_injective_of_det_ne_zero ?_
    rw [← Int.cast_det]
    exact Int.cast_ne_zero.2 w557112
  have e' : (d : ℝ) • F.map ((↑) : ℤ → ℝ) = (Γ.map (↑))ᵀ * E.map (↑) * Γ.map (↑) := by
    ext a b
    have := congrArg (Int.cast : ℤ → ℝ) (congrFun₂ e a b)
    simpa [mul_apply] using this
  have hpos := (h.positive.conjTranspose_mul_mul_same hinj).smul (inv_pos.2 (Nat.cast_pos.2 hd.bot_lt : (0 : ℝ) < d))
  rwa [conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← transpose_mul, w450085.1 hΓ, transpose_mul,
    mul_assoc jᵀ, mul_assoc jᵀ, ← e', Matrix.mul_smul, inv_smul_smul₀ (Nat.cast_ne_zero.2 hd)] at hpos

theorem w715752.w862350 {ι : Type} [Fintype ι] [DecidableEq ι] (h : v431334 j E) [StarRing (w731685 j)]
    (hs : ∀ x : w731685 j, E * (star x).1 = x.1ᵀ * E) (hN : w715752 (blockDiagonal fun _ : ι => j) N) :
    w574526 (w731685 j) ι N := by
  intro q hq
  let Ψ : Matrix ι ι (w731685 j) → Matrix (κ × ι) (κ × ι) ℤ := fun x => v431274 (x.map (w731685 j).subtype)
  have hP : v431334 (blockDiagonal fun _ : ι => j) (blockDiagonal fun _ : ι => E) := h.v440608
  set D : Matrix (κ × ι) (κ × ι) ℤ := blockDiagonal fun _ : ι => E with hD
  have hmul : ∀ x y, Ψ (x * y) = Ψ x * Ψ y := fun x y => by simp only [Ψ, Matrix.map_mul, w438712]
  have w313712 : Ψ 1 = 1 := by
    simp only [Ψ, Matrix.map_one _ (map_zero _) (map_one _)]
    exact (w758324 1).trans blockDiagonal_one
  have hmem : ∀ x, Ψ x ∈ w731685 (blockDiagonal fun _ : ι => j) := fun x => w449715.2 fun i k => (x i k).2
  have w254445 : ∀ x, D * Ψ xᴴ = (Ψ x)ᵀ * D := fun x => by
    have e : (Ψ x)ᵀ = v431274 (of fun i k => (x k i).1ᵀ) := rfl
    rw [e, hD, ← w758324, ← w438712, ← w438712]
    congr 1
    ext1 i k
    rw [diagonal_mul, mul_diagonal]
    exact hs (x k i)
  obtain ⟨a, b, hab, U, hU, e⟩ := hN (fun k => D * Ψ (q k)) fun k => by
    obtain ⟨hu, hh, d, γ, hd, e⟩ := hq k
    obtain ⟨y, hy⟩ := hu.exists_right_inv
    refine hP.v464556 hd (hmem γ) ?_ ?_ ?_
    · rw [det_mul]
      refine hP.w650114.mul (IsUnit.of_mul_eq_one (Ψ y).det ?_)
      rw [← det_mul, ← hmul, hy, w313712, det_one]
    · rw [transpose_mul, hP.alternating, Matrix.mul_neg, ← w254445, hh]
    · rw [← w254445, mul_assoc, ← hmul, ← e, ← mul_smul_comm]
      rfl
  obtain ⟨M, rfl⟩ := w293286.2 U
  let u : Matrix ι ι (w731685 j) := of fun i k => ⟨M i k, w449715.1 hU i k⟩
  refine ⟨a, b, hab, u, ?_⟩
  rw [show v431274 M = Ψ u from rfl, ← mul_assoc, ← w254445, mul_assoc, mul_assoc, ← hmul, ← hmul,
    ((isUnit_iff_isUnit_det D).2 hP.w650114).mul_right_inj, ← mul_assoc] at e
  exact map_injective Subtype.val_injective (w293286.1 e)

end w595962
