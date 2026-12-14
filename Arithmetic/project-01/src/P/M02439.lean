import P.M51818
set_option autoImplicit false

namespace w675311.K
open Matrix Finset
namespace w649985
variable {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] {m d : ℕ} {n : ι → ℕ} {g h : Matrix ι ι R} (x : (Fin m → ι) → R)
theorem mul : v089970 (g * h) x = v089970 g (v089970 h x) := funext fun I => by
  simp only [v089970, mul_apply, prod_univ_sum, Fintype.piFinset_univ, sum_mul, mul_sum, prod_mul_distrib, mul_assoc]
  exact sum_comm
theorem v930599 (c : ι → R) (I : Fin m → ι) : v089970 (diagonal c) x I = (∏ i, c i ^ wt I i) * x I := by
  rw [v089970, Fintype.sum_eq_single I fun J e => ?_]
  · simp only [diagonal_apply_eq, wt, ← prod_const]
    rw [prod_fiberwise' univ I c]
  · obtain ⟨s, k⟩ := Function.ne_iff.1 e
    rw [prod_eq_zero (mem_univ s) (diagonal_apply_ne c k.symm), zero_mul]
theorem w406562 (c : ι → R) : w344779 n (diagonal c) = ∏ i, c i ^ n i := by
  have : ∀ t, ((diagonal c).submatrix (Subtype.val : {i // t < n i} → ι) Subtype.val).det = ∏ i, if t < n i then c i else 1 := fun t => by
    rw [submatrix_diagonal c _ Subtype.val_injective, det_diagonal, ← prod_filter]
    exact (prod_subtype _ (by simp) c).symm
  simp only [w344779, this]
  rw [prod_comm]
  refine prod_congr rfl fun i _ => ?_
  have l : n i ≤ ∑ i, n i := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  rw [← prod_filter, prod_const, show filter (· < n i) (range (∑ i, n i)) = range (n i) from ext fun t => by simp only [mem_filter, mem_range]; omega, card_range]
theorem w040872 (g : Matrix ι ι R) (b : w036615 n h) : w344779 n (g * h) = w344779 n g * w344779 n h := by
  rw [w344779, w344779, w344779, ← prod_mul_distrib]
  refine prod_congr rfl fun t _ => (congrArg det (Matrix.ext fun i j => ?_)).trans (det_mul _ _)
  exact (Fintype.sum_of_injective Subtype.val Subtype.val_injective _ (fun k => g i k * h k j)
    (fun k e => by rw [b k j fun q => e ⟨⟨k, q ▸ j.2⟩, rfl⟩, mul_zero]) fun _ => rfl).symm
theorem w881442 (t : ∀ i j, n i < n j → g i j = 0) (e : ∀ i j, h i j = if n i = n j then g i j else 0) : g.det = h.det := by
  have a : BlockTriangular gᵀ n := fun i j k => t j i k
  have b : BlockTriangular hᵀ n := fun i j k => (e j i).trans (if_neg k.ne)
  rw [← det_transpose g, ← det_transpose h, a.det, b.det]
  exact prod_congr rfl fun c _ => congrArg det (Matrix.ext fun i j => ((e j i).trans (if_pos (j.2.trans i.2.symm))).symm)
omit [Fintype ι] [DecidableEq ι] in
theorem le (t : ∀ i j, n i < n j → g i j = 0) {I J : Fin m → ι} (k : (∏ s, g (I s) (J s)) * x J ≠ 0) (s : Fin m) : n (J s) ≤ n (I s) :=
  not_lt.1 fun q => left_ne_zero_of_mul k (prod_eq_zero (mem_univ s) (t _ _ q))
end w649985
open w649985 in
theorem w026759 : w970317 := by
  intro R ι _ _ _ m d n g h x
  refine ⟨mul x, funext fun I => ?_, fun c => ⟨w406562 c, v930599 x c⟩, fun b => ⟨w040872 g b, prod_congr rfl fun t _ => det_transpose (h.submatrix _ _), fun u => ?_⟩, fun R' _ φ => ⟨funext fun I => ?_, ?_⟩,
    fun t e => ⟨prod_congr rfl fun c _ => w881442 (n := fun i : {i // c < n i} => n i) (fun i j => t i j) fun i j => e i j, fun w d0 => ⟨funext fun I => ?_, fun I k => ?_⟩⟩⟩
  · simpa using v930599 x (fun _ => 1) I
  · have := w040872 h⁻¹ b
    rw [nonsing_inv_mul h u, ← diagonal_one, w406562] at this
    exact isUnit_of_mul_isUnit_right (x := w344779 n h⁻¹) (by simp [← this])
  · simp [v089970]
  · rw [w344779, w344779, map_prod]
    exact prod_congr rfl fun t _ => φ.map_det _
  · rw [lead, v089970, v089970, ite_sum_zero]
    refine sum_congr rfl fun J _ => ?_
    by_cases q : ∀ s, n (I s) = n (J s)
    · simp [lead, e, q]
    obtain ⟨s, q⟩ := not_forall.1 q
    rw [prod_eq_zero (f := fun s => h (I s) (J s)) (mem_univ s) ((e _ _).trans (if_neg q)), zero_mul, ite_eq_right_iff]
    refine fun z => of_not_not fun k => ?_
    exact ((w J (right_ne_zero_of_mul k)).trans_lt (Nat.mul_lt_mul_of_pos_left (sum_lt_sum (fun s _ => le x t k s) ⟨s, mem_univ s, (le x t k s).lt_of_ne' q⟩) d0)).ne' z
  · obtain ⟨J, -, k⟩ := exists_ne_zero_of_sum_ne_zero k
    exact (w J (right_ne_zero_of_mul k)).trans (Nat.mul_le_mul_left d (sum_le_sum fun s _ => le x t k s))
end w675311.K
