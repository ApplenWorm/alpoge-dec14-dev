import P.M10432
import P.M99357
import P.M62028
set_option autoImplicit false

noncomputable section
namespace w581521.R
open Matrix w581521.L
open w810138 (w163463 w654877)
open scoped Kronecker
variable {n : ℕ} {L : w148367 n} {y z : w295602 n ℝ}

def w800042 : Prop := ∀ n (L : w148367 n), ∀ y ∈ w715738 L, ∀ y' ∈ w715738 L,
  ∃ Y, ∃ z ∈ w715738 L, w178655 L z = w178655 L y ∧ y' = NormedSpace.exp (ad L ℝ Y) *ᵥ z
theorem w039743 (h : y ∈ w715738 L) : {z ∈ w715738 L | w178655 L z = w178655 L y}.Finite := by
  have sq : ∀ z, w178655 L z = w178655 L y → ad L ℝ z * ad L ℝ z = ad L ℝ y * ad L ℝ y := fun z e => by
    rw [← pow_two, ← pow_two]; exact smul_right_injective _ (two_ne_zero' ℝ) (add_left_cancel e)
  have q : ∀ v, w178655 L y *ᵥ v = v → v ⬝ᵥ (-(w825663 L ℝ * w178655 L y)) *ᵥ v = -(ad L ℝ v * ad L ℝ v).trace := fun v e => by
    rw [neg_mulVec, ← mulVec_mulVec, e, dotProduct_neg, w891079]
  refine w179884 (Q := -(w825663 L ℝ * w178655 L y)) h.2 (fun z p => (q z (p.2 ▸ w805931)).trans (by rw [sq z p.2]))
    fun z p w r d => by_contra fun ne => ?_
  have w603763 := h.2.dotProduct_mulVec_pos (sub_ne_zero.2 ne)
  have e := q (z - w) (by rw [mulVec_sub, show w178655 L y *ᵥ z = z from p.2 ▸ w805931, ← r.2, w805931])
  have c0 : ad L ℝ z *ᵥ w = 0 := by
    have : ad L ℝ z ^ 3 *ᵥ w = 0 := by
      rw [pow_succ', pow_two, sq z p.2, ← sq w r.2, ← mulVec_mulVec, ← mulVec_mulVec, w567354, mulVec_zero, mulVec_zero]
    rwa [p.1.1, neg_mulVec, neg_eq_zero] at this
  have c1 := w343292 (L := L) z w
  rw [c0, w611040, eq_comm, sub_eq_zero] at c1
  have c2 := (sq w r.2).trans (sq z p.2).symm
  have w915672 := p.1.1
  have w550517 := r.1.1
  rw [w550753] at e
  generalize ad L ℝ z = A, ad L ℝ w = B at *
  have w905775 : A * (A * B) = -B := by rw [← mul_assoc, ← c2, ← w550517, pow_three']
  obtain ⟨k, -, hk⟩ := w075301 (e := (2 : ℝ)⁻¹ • (A * B - A * A)) (by
    have w383179 : ∀ X, B * (A * X) = A * (B * X) := fun X => by rw [← mul_assoc, ← c1, mul_assoc]
    rw [pow_three] at w915672
    simp only [smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, mul_assoc, w383179, c2, ← c1, w915672, w905775, mul_neg]
    module)
  rw [mul_sub, sub_mul, sub_mul, c2, ← c1] at e
  simp only [trace_sub, trace_smul, smul_eq_mul] at e hk
  have w450000 : (0 : ℝ) < k := by have := w603763.trans_eq e; linarith
  have w456038 : (1 : ℝ) ≤ k := by exact_mod_cast w450000
  linarith
theorem w407083 {g g' : w427199 n ℝ} (a : w954675 L g) (e : g * g' = 1) (h : y ∈ w715738 L) (p : g *ᵥ y ∈ v202846 L z) {x} (hx : x ∈ v202846 L y) :
    g *ᵥ x ∈ v202846 L z := by
  rw [v202846, connectedComponentIn_eq p]
  have s : g.mulVec '' w715738 L ⊆ w715738 L := by rintro _ ⟨v, m, rfl⟩; exact a.w715738 e m
  exact connectedComponentIn_mono _ s
    (ContinuousOn.image_connectedComponentIn_subset (f := g.mulVec)
      g.mulVecLin.continuous_of_finiteDimensional.continuousOn h ⟨x, hx, rfl⟩)
theorem w554838 {g g' : w427199 n ℝ} (a : w954675 L g) (e : g * g' = 1) (h : y ∈ w715738 L) (p : g *ᵥ y ∈ v202846 L z) {x}
    (hx : x ∈ v202846 L z) : g' *ᵥ x ∈ v202846 L y :=
  w407083 (a.v308409 e) (mul_eq_one_comm.1 e) (a.w715738 e h)
    (by rw [mulVec_mulVec, mul_eq_one_comm.1 e, one_mulVec]; exact mem_connectedComponentIn h)
    (by rwa [v202846, ← connectedComponentIn_eq p])
variable (L) in
def w139207 (R : Type) [CommRing R] : Matrix (Fin n) (Fin n × Fin n) R := of fun k p => (L.c p.1 k p.2 : R)
theorem w174673 {R : Type} [CommRing R] {g : w427199 n R} : w954675 L g ↔ g * w139207 L R = w139207 L R * (g ⊗ₖ g) := by
  have e1 : ∀ i k j, (g * ad L R (Pi.single i 1)) k j = (g * w139207 L R) k (i, j) := fun i k j => by
    simp [ad, w139207, mul_apply, Pi.single_apply]
  have e2 : ∀ i k j, (ad L R (g *ᵥ Pi.single i 1) * g) k j = (w139207 L R * (g ⊗ₖ g)) k (i, j) := fun i k j => by
    simp [ad, w139207, mul_apply, Matrix.sum_apply, Fintype.sum_prod_type_right, Finset.sum_mul, mul_assoc, mul_left_comm]
  refine ⟨fun h => by ext k ⟨i, j⟩; rw [← e1, h, e2], fun h x => ?_⟩
  rw [pi_eq_sum_univ' x]
  simp only [mulVec_sum, mulVec_smul, w963047, w758509, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (by ext k j; rw [e1, h, e2])
theorem w883293 {g : w427199 n ℤ} (h : w954675 L g) : w954675 L (w163463 g) := w174673.2 (by
  ext k p; simpa [mul_apply, w139207, w163463] using congrArg (Int.cast : ℤ → ℝ) (congrFun (congrFun (w174673.1 h) k) p))
theorem w420966 (h : y ∈ w715738 L) : (w178655 L y)ᵀ * w825663 L ℝ = w825663 L ℝ * w178655 L y := by
  rw [← mul_one (_ * w825663 L ℝ), ← w310680 h.1, ← mul_assoc, (w582246 h.1).w825663 (w310680 h.1)]
theorem w919301 (w624511 : w810138.w831177) (w407511 : w810138.w672972) (D : w063846) {c : ℝ} (hc : 0 < c) :
    {β | ∃ P y, D.v035323 P c y ∧ β = P⁻¹.1 * w139207 D.L ℤ * (P.1 ⊗ₖ P.1)}.Finite := by
  have m0 : 0 < min c (c ^ 2) := by positivity
  have w595371 : w163463 (w825663 D.L ℤ) = w825663 D.L ℝ := by ext; simp [w163463, w825663]
  have w219224 : ∀ A : w427199 D.n ℤ, w163463 (A ⊗ₖ A) = w163463 A ⊗ₖ w163463 A := fun A => by ext; simp [w163463]
  obtain ⟨d, K', d0, hK⟩ : ∃ (d : ℤ) (K' : Matrix _ _ ℤ), d ≠ 0 ∧ (w825663 D.L ℝ ⊗ₖ w825663 D.L ℝ) * w163463 K' = (d : ℝ) • 1 :=
    ⟨(w825663 D.L ℤ ⊗ₖ w825663 D.L ℤ).det, adjugate (w825663 D.L ℤ ⊗ₖ w825663 D.L ℤ), by
      have : (w825663 D.L ℤ).det ≠ 0 := fun e => w084195 (R := ℝ) D.mem (by rw [← w595371, w163463, ← Int.cast_det, e, Int.cast_zero])
      rw [det_kronecker]; positivity, by
      rw [← w595371, ← w219224, ← w064204, mul_adjugate]
      generalize (w825663 D.L ℤ ⊗ₖ w825663 D.L ℤ).det = e
      ext a b; simp only [w163463, map_apply, Matrix.smul_apply, one_apply, smul_eq_mul]; split_ifs <;> simp⟩
  obtain ⟨A, hA⟩ : ∃ A, A = fromBlocks 0 (-(K' * (w139207 D.L ℤ)ᵀ * w825663 D.L ℤ)) (d • w139207 D.L ℤ) 0 := ⟨_, rfl⟩
  obtain ⟨C, H⟩ := w537118 w407511 ((Fin D.n × Fin D.n) ⊕ Fin D.n) m0
  obtain ⟨N, hN⟩ := exists_nat_ge (C * (|(w163463 A * w163463 A).trace| + 1))
  refine (Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc (-N : ℤ) N).subset ?_
  rintro _ ⟨P, y, ⟨hy, χ, w⟩, rfl⟩ i j
  have p := v286093.w409743 hy
  have w187560 := ((w624511 _ _ c _ χ hc w).2 _ χ w).1
  have w850106 := ((w624511 _ _ _ _ _ m0 ((w624511 _ Unit _ _ _ (pow_pos hc 2) w187560).1 _ m0 (min_le_right _ _))).2 _ χ
    ((w624511 _ Unit _ _ _ hc w).1 _ m0 (min_le_left _ _))).2
  have q : D.w569409 y = -((w178655 D.L y)ᵀ * w825663 D.L ℝ) := by rw [w420966 p]; rfl
  have w419095 : (D.w569409 y)ᵀ = D.w569409 y := (v286093.w716345 hy).1
  have a1 : ((d : ℝ) • w139207 D.L ℝ)ᵀ * D.w569409 y = (D.w569409 y ⊗ₖ D.w569409 y) * -(w163463 K' * (w139207 D.L ℝ)ᵀ * w825663 D.L ℝ) := by
    rw [q, show ∀ X : w427199 D.n ℝ, (-X) ⊗ₖ (-X) = X ⊗ₖ X from fun X => by ext; simp, mul_kronecker_mul, kroneckerMap_transpose,
      Matrix.mul_neg, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (w163463 K'),
      hK, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← transpose_mul (w139207 D.L ℝ), ← w174673.1 (w582246 p.1),
      transpose_mul, transpose_smul, Matrix.smul_mul]
  have := (H (fromBlocks (D.w569409 y ⊗ₖ D.w569409 y) 0 0 (D.w569409 y)) A (fromBlocks (P.1 ⊗ₖ P.1) 0 0 P.1)
    (fromBlocks (P⁻¹.1 ⊗ₖ P⁻¹.1) 0 0 P⁻¹.1) _ _ (by
      simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← mul_kronecker_mul, Units.mul_inv,
        one_kronecker_one, fromBlocks_one]) (by
      rw [show w163463 (fromBlocks (P.1 ⊗ₖ P.1) 0 0 P.1) = fromBlocks (w163463 P.1 ⊗ₖ w163463 P.1) 0 0 (w163463 P.1) by
        ext (a | a) (b | b) <;> simp [w163463]]
      simpa only [fromBlocks_transpose, fromBlocks_multiply, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add, mul_kronecker_mul, kroneckerMap_transpose, w163463] using w850106) (by
      have := (v286093.w716345 hy).det_pos
      rw [det_fromBlocks_zero₂₁, det_kronecker]; positivity) (by
      have a2 := congrArg transpose a1
      rw [transpose_mul, transpose_mul, ← kroneckerMap_transpose, w419095, transpose_transpose] at a2
      rw [show w163463 A = fromBlocks 0 (-(w163463 K' * (w139207 D.L ℝ)ᵀ * w825663 D.L ℝ)) ((d : ℝ) • w139207 D.L ℝ) 0 by
        rw [hA, ← w595371]; ext (a | a) (b | b) <;> simp [w163463, w139207, mul_apply, -zsmul_eq_mul]]
      simp only [fromBlocks_transpose, fromBlocks_multiply, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add, a1, a2]) (by positivity) ((le_abs_self _).trans (lt_add_one _).le) (.inr i) (.inl j)).trans hN
  simp only [hA, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, fromBlocks_apply₂₁,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] at this
  rw [← Int.cast_abs, ← Int.cast_natCast, Int.cast_le, abs_mul] at this
  exact abs_le.1 ((le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs d0)).trans this)

end w581521.R
