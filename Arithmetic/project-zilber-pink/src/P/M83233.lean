import P.M50531
import P.M73942

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.M
open Matrix Finset
variable {n : ℕ}

def v596482 (A : w427199 n ℝ) : ℝ := ∑ i, ∑ j, |A i j|
theorem w924301 (A B : w427199 n ℝ) : v596482 (A * B) ≤ v596482 A * v596482 B := by
  rw [v596482, v596482, sum_mul]
  refine sum_le_sum fun i _ => (sum_le_sum fun j _ => abs_sum_le_sum_abs (fun k => A i k * B k j) univ).trans ?_
  rw [sum_comm, sum_mul]
  refine sum_le_sum fun k _ => ?_
  simp only [abs_mul, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun k => ∑ j, |B k j|) (fun _ _ => by positivity) (mem_univ k)) (abs_nonneg _)
theorem v032406 (v : w295602 n ℝ) (i : Fin n) : v i ^ 2 ≤ v ⬝ᵥ v :=
  (sq (v i)).trans_le (single_le_sum (f := fun k => v k * v k) (fun _ _ => mul_self_nonneg _) (mem_univ i))
theorem w962393 (A : w427199 n ℝ) (v : w295602 n ℝ) : (A *ᵥ v) ⬝ᵥ (A *ᵥ v) ≤ v596482 A ^ 2 * (v ⬝ᵥ v) := by
  have p : 0 ≤ v ⬝ᵥ v := sum_nonneg fun _ _ => mul_self_nonneg _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sum_sq_le_sq_sum_of_nonneg fun _ _ => by positivity) p)
  rw [sum_mul]
  refine sum_le_sum fun i _ => (sq ((A *ᵥ v) i)).ge.trans ((sum_mul_sq_le_sq_mul_sq univ (A i) v).trans (mul_le_mul ?_ (by simp [sq, dotProduct]) (by positivity)
    (by positivity)))
  simpa only [sq_abs] using sum_sq_le_sq_sum_of_nonneg (s := univ) (f := fun j => |A i j|) fun _ _ => abs_nonneg _
theorem w463296 {A : w427199 n ℝ} {η : ℝ} (h : ∀ i j, |A i j| ≤ η) : v596482 A ≤ n ^ 2 * η :=
  (sum_le_sum fun i _ => sum_le_sum fun j _ => h i j).trans_eq (by simp; ring)
def v522024 (Q : w427199 n ℝ) (R : ℝ) (A : w427199 n ℝ) : Prop := ∀ v, (A *ᵥ v) ⬝ᵥ Q *ᵥ A *ᵥ v ≤ R ^ 2 * (v ⬝ᵥ Q *ᵥ v)
structure w536022 (Q : w427199 n ℝ) (N : w427199 n ℝ → ℝ) : Prop where
  w130284 : Continuous N
  z : N 0 = 0
  nn : ∀ A, 0 ≤ N A
  sub : ∀ A B, N (A - B) ≤ N A + N B
  mul : ∀ A B, N (A * B) ≤ N A * N B
  op : ∀ A, v522024 Q (N A) A
  cell : ∀ M R : ℕ, 0 < M → ∃ (s : Finset (Fin n → Fin n → ℤ)) (f : w427199 n ℝ → _), s.card = ((2 * (M * R) + 1) ^ n) ^ n ∧
    (∀ A, v522024 Q R A → f A ∈ s ∧ N A ≤ n ^ 2 * R) ∧ ∀ A B, f A = f B → N (A - B) ≤ n ^ 2 * (M : ℝ)⁻¹
theorem w460546 {Q : w427199 n ℝ} (h : Q.PosDef) : ∃ N, w536022 Q N := by
  obtain ⟨P, P', i, e⟩ : ∃ P P' : w427199 n ℝ, P' * P = 1 ∧ ∀ v, v ⬝ᵥ Q *ᵥ v = (P *ᵥ v) ⬝ᵥ (P *ᵥ v) := by
    obtain ⟨P, P', -, e, rfl, -⟩ := L.w450089 h (T := 1) (by simp)
    exact ⟨P', P, e, fun v => by rw [← mulVec_mulVec, dotProduct_mulVec v, vecMul_transpose]⟩
  refine ⟨fun A => v596482 (P * A * P'), by unfold v596482; fun_prop, by simp [v596482], fun A => by unfold v596482; positivity, fun A B => ?_, fun A B => ?_,
    fun A v => ?_, fun M R M0 => ⟨Fintype.piFinset fun _ => Fintype.piFinset fun _ => Icc (-(M * R : ℕ)) (M * R : ℕ),
      fun A i j => ⌊M * (P * A * P') i j⌋, ?_, fun A a => ?_, fun A B e => w463296 fun p q => ?_⟩⟩
  · simp only [v596482, mul_sub, sub_mul, Matrix.sub_apply, ← sum_add_distrib]
    exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => abs_sub _ _
  · exact (congrArg v596482 (by simp only [mul_assoc, ← mul_assoc P' P, i, one_mul])).trans_le (w924301 (P * A * P') (P * B * P'))
  · have := w962393 (P * A * P') (P *ᵥ v)
    rwa [mulVec_mulVec, mul_assoc, i, mul_one, ← mulVec_mulVec, ← e, ← e] at this
  · simp only [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Icc]
    congr 2; omega
  · have b : ∀ p q, |(P * A * P') p q| ≤ R := fun p q => abs_le_of_sq_le_sq (by
      have := a (P' *ᵥ Pi.single q 1)
      rw [e, e, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mul_eq_one_comm.1 i] at this
      have := (v032406 _ p).trans this
      rw [mulVec_single_one, one_mulVec, single_dotProduct, Pi.single_eq_same, mul_one, mul_one] at this
      exact this) (Nat.cast_nonneg R)
    refine ⟨Fintype.mem_piFinset.2 fun p => Fintype.mem_piFinset.2 fun q => ?_, w463296 b⟩
    have := abs_le.1 ((abs_mul _ _).trans_le (mul_le_mul (Nat.abs_cast M).le (b p q) (abs_nonneg _) (Nat.cast_nonneg M)))
    exact mem_Icc.2 ⟨Int.le_floor.2 (by exact_mod_cast this.1), Int.floor_le_iff.2 (by push_cast; linarith [this.2])⟩
  · have := (Int.abs_sub_lt_one_of_floor_eq_floor (congrFun₂ e p q)).le
    rw [← mul_sub, abs_mul, Nat.abs_cast, ← le_div_iff₀' (by positivity), one_div] at this
    simpa only [mul_sub, sub_mul, Matrix.sub_apply] using this
theorem w536022.w305471 {Q N} (h : w536022 (n := n) Q N) {w x : w427199 n ℝ} {δ : ℝ} (d : δ ≤ 1 / 2) (a : N (x - 1) < δ) (b : N (w * x - 1) < δ) :
    N (w - 1) ≤ 4 * δ := by
  have e := h.sub (w * x - 1 - (x - 1)) ((w - 1) * (x - 1))
  rw [show w * x - 1 - (x - 1) - (w - 1) * (x - 1) = w - 1 by noncomm_ring] at e
  nlinarith [h.sub (w * x - 1) (x - 1), h.mul (w - 1) (x - 1), h.nn (w - 1)]

end w581521.w926680.M
