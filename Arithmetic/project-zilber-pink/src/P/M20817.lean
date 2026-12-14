module

public import P.M97218
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Topology.Order.Compact
public import Mathlib.Algebra.Order.Round
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.Pi

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace w606751.w153885

open Matrix

def v888293 {R : Type*} {g : ℕ} (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) :
    Matrix (Fin (g + 1)) (Fin (g + 1)) R :=
  Matrix.of fun i j =>
    Fin.cases (motive := fun _ => R) (Fin.cases (motive := fun _ => R) a u j)
      (fun i' => Fin.cases (motive := fun _ => R) (v i') (B i') j) i

section Block

variable {R : Type*} {g : ℕ}

@[simp] theorem w971401 (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) :
    v888293 a u v B 0 0 = a := by simp [v888293]

@[simp] theorem w136134 (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) (j : Fin g) :
    v888293 a u v B 0 j.succ = u j := by simp [v888293]

@[simp] theorem w999308 (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) (i : Fin g) :
    v888293 a u v B i.succ 0 = v i := by simp [v888293]

@[simp] theorem w313906 (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) (i j : Fin g) :
    v888293 a u v B i.succ j.succ = B i j := by simp [v888293]

theorem w951698 {A B : Matrix (Fin (g + 1)) (Fin (g + 1)) R} (w783849 : A 0 0 = B 0 0)
    (h0s : ∀ j : Fin g, A 0 j.succ = B 0 j.succ) (hs0 : ∀ i : Fin g, A i.succ 0 = B i.succ 0)
    (hss : ∀ i j : Fin g, A i.succ j.succ = B i.succ j.succ) : A = B := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · exact w783849
  · exact h0s j
  · exact hs0 i
  · exact hss i j

@[simp] theorem w274823 (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) :
    (v888293 a u v B).submatrix Fin.succ Fin.succ = B := by
  ext i j; simp

theorem w171910 (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) :
    (v888293 a u v B)ᵀ = v888293 a v u Bᵀ := by
  apply w951698 <;> intros <;> simp

theorem w830404 {S : Type*} (f : R → S) (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) :
    (v888293 a u v B).map f = v888293 (f a) (fun j => f (u j)) (fun i => f (v i)) (B.map f) := by
  apply w951698 <;> intros <;> simp

theorem w454079 [CommRing R] (a a' : R) (u v u' v' : Fin g → R) (B B' : Matrix (Fin g) (Fin g) R) :
    v888293 a u v B * v888293 a' u' v' B' =
      v888293 (a * a' + u ⬝ᵥ v') (a • u' + u ᵥ* B') (a' • v + B *ᵥ v') (vecMulVec v u' + B * B') := by
  apply w951698 <;> intros <;>
    (simp [Matrix.mul_apply, Fin.sum_univ_succ, dotProduct, vecMul, mulVec, vecMulVec_apply]; try ring)

theorem w192400 [CommRing R] (a : R) (u : Fin g → R) (B : Matrix (Fin g) (Fin g) R) :
    (v888293 a u 0 B).det = a * B.det := by
  rw [det_succ_column_zero, Fin.sum_univ_succ]
  simp [Fin.succAbove_zero]

theorem w044340 [CommRing R] : (1 : Matrix (Fin (g + 1)) (Fin (g + 1)) R) = v888293 1 0 0 1 := by
  apply w951698
  · simp
  · intro j; simp [one_apply, (Fin.succ_ne_zero j).symm]
  · intro i; simp [one_apply, Fin.succ_ne_zero i]
  · intro i j; simp [one_apply]

theorem w969306 [CommRing R] (y : R) (d : Fin g → R) :
    diagonal (Fin.cons y d : Fin (g + 1) → R) = v888293 y 0 0 (diagonal d) := by
  apply w951698
  · simp
  · intro j; simp [(Fin.succ_ne_zero j).symm]
  · intro i; simp [Fin.succ_ne_zero i]
  · intro i j; simp [diagonal_apply]

end Block

theorem w134265 {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) :
    (U.map ((↑) : ℤ → ℝ)).det = (U.det : ℝ) := by
  have h := RingHom.map_det (Int.castRingHom ℝ) U
  simpa [RingHom.mapMatrix_apply] using h.symm

theorem w413683 {n : ℕ} (U W : Matrix (Fin n) (Fin n) ℤ) :
    (U * W).map ((↑) : ℤ → ℝ) = U.map ((↑) : ℤ → ℝ) * W.map ((↑) : ℤ → ℝ) := by
  ext i j; simp [Matrix.mul_apply]

theorem w859231 {n : ℕ} (U W : Matrix (Fin n) (Fin n) ℤ) (Y : Matrix (Fin n) (Fin n) ℝ) :
    congr (U * W) Y = congr W (congr U Y) := by
  simp only [congr, w413683, transpose_mul, Matrix.mul_assoc]

theorem w080071 {n : ℕ} {P Y : Matrix (Fin n) (Fin n) ℝ} (hP : IsUnit P.det) (hY : Y.PosDef) :
    (Pᵀ * Y * P).PosDef := by
  have hinj : Function.Injective P.mulVec :=
    mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr hP)
  simpa [conjTranspose_eq_transpose_of_trivial] using hY.conjTranspose_mul_mul_same hinj

theorem w115147 {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) (hU : IsUnit U.det)
    {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.PosDef) : (congr U Y).PosDef := by
  have w557112 : IsUnit (U.map ((↑) : ℤ → ℝ)).det := by
    rw [w134265]; simpa using hU.map (Int.castRingHom ℝ)
  exact w080071 w557112 hY

def w814766 {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℤ) : ℝ :=
  (fun i => (x i : ℝ)) ⬝ᵥ Y *ᵥ (fun i => (x i : ℝ))

theorem w402776 {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) (Y : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    congr U Y i i = w814766 Y (fun k => U k i) := by
  simp only [congr, w814766, Matrix.mul_apply, transpose_apply, map_apply, dotProduct, mulVec,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem w582589 {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) (hY : Y.PosDef) :
    ∃ m : ℝ, 0 < m ∧ ∀ x : Fin n → ℝ, m * ‖x‖ ^ 2 ≤ x ⬝ᵥ Y *ᵥ x := by
  have hc : Continuous fun x : Fin n → ℝ => x ⬝ᵥ Y *ᵥ x :=
    continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · exact ⟨1, one_pos, fun x => by simp [Subsingleton.elim x 0]⟩
  · obtain ⟨x0, hx0, w159613⟩ := (isCompact_sphere (0 : Fin n → ℝ) 1).exists_isMinOn
      (NormedSpace.sphere_nonempty.mpr zero_le_one) hc.continuousOn
    have w840715 : ‖x0‖ = 1 := by simpa using hx0
    have w148686 : x0 ≠ 0 := fun h => by simp [h] at w840715
    have hpos : 0 < x0 ⬝ᵥ Y *ᵥ x0 := by simpa using hY.dotProduct_mulVec_pos w148686
    refine ⟨_, hpos, fun x => ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hu : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnx.ne']
    have h1 := isMinOn_iff.mp w159613 _ hu
    have key : (‖x‖⁻¹ • x) ⬝ᵥ Y *ᵥ (‖x‖⁻¹ • x) = ‖x‖⁻¹ ^ 2 * (x ⬝ᵥ Y *ᵥ x) := by
      simp [Matrix.mulVec_smul, smul_eq_mul]; ring
    simp only [key] at h1
    calc (x0 ⬝ᵥ Y *ᵥ x0) * ‖x‖ ^ 2 ≤ ‖x‖⁻¹ ^ 2 * (x ⬝ᵥ Y *ᵥ x) * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = x ⬝ᵥ Y *ᵥ x := by field_simp

theorem w983774 {n : ℕ} (Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hY : Y.PosDef) :
    ∃ U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ, IsUnit U.det ∧
      ∀ U' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ, IsUnit U'.det → congr U Y 0 0 ≤ congr U' Y 0 0 := by
  obtain ⟨m, hm, w904298⟩ := w582589 Y hY
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = congr 1 Y 0 0 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℤ, K = ⌈1 + B / m⌉ := ⟨_, rfl⟩
  let s : Set (Fin (n + 1) → ℤ) :=
    {x | (∃ U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ, IsUnit U.det ∧ (fun k => U k 0) = x) ∧ w814766 Y x ≤ B}
  have hfin : s.Finite := by
    refine (Fintype.piFinset fun _ => Finset.Icc (-K) K).finite_toSet.subset ?_
    intro x hx
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have h1 : m * ‖(fun k => (x k : ℝ))‖ ^ 2 ≤ B := le_trans (w904298 _) hx.2
    have h2 : |(x i : ℝ)| ≤ ‖(fun k => (x k : ℝ))‖ := by
      have := norm_le_pi_norm (fun k => (x k : ℝ)) i
      simpa [Real.norm_eq_abs] using this
    have h3 : ‖(fun k => (x k : ℝ))‖ ^ 2 ≤ B / m := by
      rw [le_div_iff₀ hm]; linarith
    have h4 : |(x i : ℝ)| ≤ 1 + B / m := by
      nlinarith [abs_nonneg (x i : ℝ), norm_nonneg (fun k => (x k : ℝ))]
    have h5 : |(x i : ℝ)| ≤ (K : ℝ) := by rw [hK]; exact h4.trans (Int.le_ceil _)
    have w911673 : |x i| ≤ K := by exact_mod_cast h5
    exact abs_le.mp w911673
  have w713276 : s.Nonempty :=
    ⟨fun k => (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) k 0, ⟨1, by simp, rfl⟩,
      by rw [hB, w402776]⟩
  obtain ⟨a, ⟨⟨U, hU, rfl⟩, w239411⟩, w627331⟩ := Set.exists_min_image s (w814766 Y) hfin w713276
  refine ⟨U, hU, fun U' hU' => ?_⟩
  rw [w402776, w402776]
  by_cases h : w814766 Y (fun k => U' k 0) ≤ B
  · exact w627331 _ ⟨⟨U', hU', rfl⟩, h⟩
  · linarith [not_le.mp h]

def w822252 (g : ℕ) : Prop :=
  ∀ Y : Matrix (Fin g) (Fin g) ℝ, Y.PosDef →
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧
      ∃ (N : Matrix (Fin g) (Fin g) ℝ) (d : Fin g → ℝ), (∀ i, N i i = 1) ∧ (∀ i j, j < i → N i j = 0) ∧
        (∀ i j, i < j → |N i j| ≤ 1 / 2) ∧ (∀ i, 0 < d i) ∧
        (∀ i j : Fin g, (i : ℕ) + 1 = j → d i ≤ 2 * d j) ∧ congr U Y = Nᵀ * diagonal d * N

theorem w931229 : w822252 0 := by
  intro Y _
  refine ⟨1, by simp, 1, 0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, ?_⟩
  ext i; exact i.elim0

theorem w336658 {g : ℕ} (N : Matrix (Fin g) (Fin g) ℝ) (d : Fin g → ℝ) (hN1 : ∀ i, N i i = 1)
    (hN2 : ∀ i j, j < i → N i j = 0) (j : Fin g) (hj : (j : ℕ) = 0) :
    (Nᵀ * diagonal d * N) j j = d j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · simp [mul_diagonal, hN1]
  · intro k _ hk
    have hlt : j < k := by
      rw [Fin.lt_def, hj]
      exact Nat.pos_of_ne_zero fun h => hk (Fin.ext (h.trans hj.symm))
    simp [mul_diagonal, hN2 k j hlt]
  · simp

theorem w127082 (g : ℕ) (ih : w822252 g) : w822252 (g + 1) := by
  intro Y hY
  obtain ⟨w647341, w416294, w159613⟩ := w983774 Y hY
  obtain ⟨w590009, w331104⟩ : ∃ w590009, w590009 = congr w647341 Y := ⟨_, rfl⟩
  have w722820 : w590009.PosDef := by rw [w331104]; exact w115147 w647341 w416294 hY
  obtain ⟨y, w964859⟩ : ∃ y, y = w590009 0 0 := ⟨_, rfl⟩
  obtain ⟨r, w125413⟩ : ∃ r : Fin g → ℝ, r = fun j => w590009 0 j.succ := ⟨_, rfl⟩
  obtain ⟨T, w921673⟩ : ∃ T, T = w590009.submatrix Fin.succ Fin.succ := ⟨_, rfl⟩
  have hy : 0 < y := by rw [w964859]; exact w722820.diag_pos
  have hsym : ∀ i j, w590009 j i = w590009 i j := fun i j => by simpa using w722820.isHermitian.apply i j
  have w944515 : w590009 = v888293 y r r T := by
    apply w951698
    · simp [w964859]
    · intro j; simp [w125413]
    · intro i; simp [w125413, hsym 0 i.succ]
    · intro i j; simp [w921673]
  obtain ⟨S, w457018⟩ : ∃ S : Matrix (Fin g) (Fin g) ℝ, S = T - vecMulVec (y⁻¹ • r) r := ⟨_, rfl⟩
  have hcan : y • (y⁻¹ • r) = r := smul_inv_smul₀ hy.ne' r
  have w824851 : (v888293 1 (-(y⁻¹ • r)) 0 1)ᵀ * w590009 * v888293 1 (-(y⁻¹ • r)) 0 1 = v888293 y 0 0 S := by
    rw [w944515, w171910, w454079, w454079]
    have hz : y • -(y⁻¹ • r) + r = 0 := by rw [smul_neg, hcan, neg_add_cancel]
    congr 1
    · simp
    · simp [smul_neg, hcan]
    · simp [smul_neg, hcan]
    · rw [w457018]
      simp only [transpose_one, one_mulVec, smul_neg, hcan,
        neg_add_cancel, Matrix.mul_one, Matrix.one_mul]
      ext i j; simp [vecMulVec_apply]; ring
  have w137394 : (v888293 y 0 0 S).PosDef := by
    rw [← w824851]
    refine w080071 ?_ w722820
    rw [w192400, det_one, mul_one]; exact isUnit_one
  have hS : S.PosDef := by simpa using w137394.submatrix (Fin.succ_injective g)
  obtain ⟨V, hV, N', d', w445833, w769186, w151528, w142853, w912659, w939350⟩ := ih S hS
  obtain ⟨w772616, hVr⟩ : ∃ w772616, w772616 = V.map ((↑) : ℤ → ℝ) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = r ᵥ* w772616 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : Fin g → ℤ, t = fun j => round (-(y⁻¹ * w j)) := ⟨_, rfl⟩
  obtain ⟨tr, w592256⟩ : ∃ tr : Fin g → ℝ, tr = fun j => (t j : ℝ) := ⟨_, rfl⟩
  obtain ⟨n, w910356⟩ : ∃ n : Fin g → ℝ, n = tr + y⁻¹ • w := ⟨_, rfl⟩
  have hn : ∀ j, |n j| ≤ 1 / 2 := by
    intro j
    have h := abs_sub_round (-(y⁻¹ * w j))
    have he : n j = -(-(y⁻¹ * w j) - (round (-(y⁻¹ * w j)) : ℝ)) := by
      simp [w910356, w592256, ht]
    rw [he, abs_neg]; exact h
  obtain ⟨W, hW⟩ : ∃ W : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ, W = v888293 1 t 0 V := ⟨_, rfl⟩
  have w470025 : IsUnit W.det := by rw [hW, w192400, one_mul]; exact hV
  have w313056 : IsUnit (w647341 * W).det := by rw [det_mul]; exact w416294.mul w470025
  have hWr : W.map ((↑) : ℤ → ℝ) = v888293 1 tr 0 w772616 := by
    rw [hW, hVr, w592256]
    apply w951698 <;> intros <;> simp
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ, N = v888293 1 n 0 N' := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin (g + 1) → ℝ, d = Fin.cons y d' := ⟨_, rfl⟩
  have hQ : N'ᵀ * diagonal d' * N' = w772616ᵀ * T * w772616 - vecMulVec (y⁻¹ • w) w := by
    rw [← w939350, congr, ← hVr, w457018, Matrix.mul_sub, Matrix.sub_mul, mul_vecMulVec, vecMulVec_mul,
      mulVec_transpose, hw]
    congr 2
    ext j; simp [vecMul, dotProduct, Finset.mul_sum, mul_assoc]
  have w596486 : Nᵀ * diagonal d * N = v888293 y (y • n) (y • n) (vecMulVec (y • n) n + N'ᵀ * diagonal d' * N') := by
    rw [hN, hd, w969306, w171910, w454079, w454079]
    congr 1
    · simp
    · simp
    · simp
    · ext i j; simp [vecMulVec_apply]
  have w214820 : congr (w647341 * W) Y = Nᵀ * diagonal d * N := by
    rw [w859231, ← w331104, w596486]
    change (W.map ((↑) : ℤ → ℝ))ᵀ * w590009 * W.map ((↑) : ℤ → ℝ) = _
    rw [hWr, w944515, w171910, w454079, w454079, hQ]
    have w653346 : y • n = y • tr + w := by rw [w910356, smul_add, smul_inv_smul₀ hy.ne']
    congr 1
    · simp
    · rw [w653346, hw]; simp
    · rw [w653346, hw]; simp [mulVec_transpose]
    · rw [Matrix.add_mul, vecMulVec_mul, mulVec_transpose, ← hw]
      ext i j
      simp [vecMulVec_apply, w910356]
      field_simp
      ring
  refine ⟨w647341 * W, w313056, N, d, ?_, ?_, ?_, ?_, ?_, w214820⟩
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [hN]
    · simp [hN, w445833]
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> intro hij
    · exact absurd hij (lt_irrefl _)
    · exact absurd hij (Fin.not_lt_zero _)
    · simp [hN]
    · simp only [hN, w313906]; exact w769186 i j (Fin.succ_lt_succ_iff.mp hij)
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> intro hij
    · exact absurd hij (lt_irrefl _)
    · simp only [hN, w136134]; exact hn j
    · exact absurd hij (Fin.not_lt_zero _)
    · simp only [hN, w313906]; exact w151528 i j (Fin.succ_lt_succ_iff.mp hij)
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [hd] using hy
    · simpa [hd] using w142853 i
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> intro hij
    · simp at hij
    · have hj : (j : ℕ) = 0 := by simp [Fin.val_succ] at hij; omega
      have hle : congr w647341 Y 0 0 ≤ congr (w647341 * W) Y j.succ j.succ := by
        have h := w159613 ((w647341 * W).submatrix id (Equiv.swap 0 j.succ)) (by
          rw [det_permute']; exact IsUnit.mul (by simp) w313056)
        rw [w402776, w402776]      at h
        rw [w402776, w402776]
        simpa [Matrix.submatrix_apply, Equiv.swap_apply_left] using h
      rw [← w331104, ← w964859, w214820, w596486, w313906, Matrix.add_apply, vecMulVec_apply,
        w336658 N' d' w445833 w769186 j hj] at hle
      have hnj := hn j
      have hsq : n j * n j ≤ 1 / 4 := by
        have := abs_mul_abs_self (n j)
        nlinarith [abs_nonneg (n j)]
      have w677809 := w142853 j
      simp only [hd, Fin.cons_zero, Fin.cons_succ, Pi.smul_apply, smul_eq_mul] at hle ⊢
      nlinarith [mul_le_mul_of_nonneg_left hsq hy.le]
    · simp [Fin.val_succ] at hij
    · simp only [hd, Fin.cons_succ]
      exact w912659 i j (by simpa [Fin.val_succ] using hij)

theorem w143845 : w725713 := by
  intro g
  induction g with
  | zero => exact w931229
  | succ g ih => exact w127082 g ih

end w606751.w153885
