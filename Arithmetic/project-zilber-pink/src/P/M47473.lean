import Mathlib

set_option autoImplicit false
noncomputable section
namespace w399838.W
open Matrix Submodule Module
variable {σ : Type} {n H : ℕ}
def w821038 (n H : ℕ) : ℕ := (n * n).factorial * (n * n * ((n * H + 1) ^ (n * n) * (n * H + 1) ^ (n * n)) + 1) ^ (n * n)
theorem w433810 {A : σ → Matrix (Fin n) (Fin n) ℤ} (h : ∀ a i j, |A a i j| ≤ H) (w : List σ) :
    ∀ i j, |(w.map A).prod i j| ≤ (n * H + 1) ^ w.length := by
  induction w with
  | nil => exact fun i j => by rw [List.map_nil, List.prod_nil, one_apply]; split_ifs <;> simp
  | cons a w u =>
    intro i j
    rw [List.map_cons, List.prod_cons, mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ =>
      (abs_mul _ _).trans_le (mul_le_mul (h a i k) (u k j) (abs_nonneg _) H.cast_nonneg)).trans ?_)
    rw [Finset.card_fin, nsmul_eq_mul, ← mul_assoc, List.length_cons, pow_succ']
    exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
theorem v576431 {K R : Type} [Field K] [Ring R] [Algebra K R] [Module.Finite K R] (A : σ → R) {x : R} (h : x ∈ Algebra.adjoin K (Set.range A)) :
    x ∈ span K (Set.range fun w : {w : List σ // w.length ≤ finrank K R} => (w.1.map A).prod) := by
  let V := fun k => span K (Set.range fun w : {w : List σ // w.length ≤ k} => (w.1.map A).prod)
  have o : ∀ k, 1 ∈ V k := fun k => subset_span ⟨⟨[], k.zero_le⟩, rfl⟩
  have m : ∀ k a, V k ≤ (V (k + 1)).comap (LinearMap.mulLeft K (A a)) := fun k a => span_le.2 (by
    rintro _ ⟨w, rfl⟩; exact subset_span ⟨⟨a :: w.1, Nat.succ_le_succ w.2⟩, rfl⟩)
  have lt : ∀ k, ¬ V (k + 1) ≤ V k → finrank K (V k) < finrank K (V (k + 1)) := fun k u => finrank_lt_finrank_of_lt
    ⟨span_mono (by rintro _ ⟨w, rfl⟩; exact ⟨⟨w.1, w.2.trans k.le_succ⟩, rfl⟩), u⟩
  have c : ∀ k, V (k + 1) ≤ V k ∨ k < finrank K (V (k + 1)) := fun k => by
    induction k with
    | zero => exact (em _).imp_right fun u => (Nat.zero_le _).trans_lt (lt 0 u)
    | succ k u => exact u.elim (fun u => .inl (span_le.2 (by
        rintro _ ⟨⟨_ | ⟨a, w⟩, l⟩, rfl⟩
        exacts [o _, m k a (u (subset_span ⟨⟨w, Nat.le_of_succ_le_succ l⟩, rfl⟩))]))) fun u =>
          (em _).imp_right fun v => (Nat.succ_le_of_lt u).trans_lt (lt _ v)
  have c := (c _).resolve_right (finrank_le _).not_gt
  suffices ∀ y ∈ V (finrank K R), x * y ∈ V (finrank K R) from mul_one x ▸ this 1 (o _)
  induction h using Algebra.adjoin_induction with
  | mem _ u => obtain ⟨a, rfl⟩ := u; exact fun y v => c (m _ a v)
  | algebraMap r => exact fun y v => Algebra.smul_def r y ▸ smul_mem _ r v
  | add a b _ _ p q => exact fun y v => (add_mul a b y).symm ▸ add_mem (p y v) (q y v)
  | mul a b _ _ p q => exact fun y v => (mul_assoc a b y).symm ▸ p _ (q y v)
theorem v333374 (K : Type) [Field K] [CharZero K] {A : σ → Matrix (Fin n) (Fin n) ℤ} (h : ∀ a i j, |A a i j| ≤ H)
    {B : σ → Matrix (Fin n) (Fin n) K} (e : ∀ a, B a = (A a).map (↑)) :
    ∃ (ρ : Type) (_ : Fintype ρ) (w : ρ → List σ) (q : ℤ) (C : Matrix ρ (Fin n × Fin n) ℤ), (∀ l, (w l).length ≤ n * n) ∧ q ≠ 0 ∧
      q.natAbs ≤ w821038 n H ∧ ∀ x ∈ Algebra.adjoin K (Set.range B), ∑ l, (∑ p, C l p * x p.1 p.2) • ((w l).map B).prod = (q : K) • x := by
  classical
  have d : finrank K (Matrix (Fin n) (Fin n) K) = n * n := by simp [finrank_matrix]
  obtain ⟨ρ, w, -, sp, li⟩ := exists_linearIndependent' K fun w : {w : List σ // w.length ≤ finrank K (Matrix (Fin n) (Fin n) K)} =>
    (w.1.map B).prod
  have := li.finite
  have := Fintype.ofFinite ρ
  have cd := li.fintype_card_le_finrank.trans_eq d
  let M : Matrix (Fin n × Fin n) ρ ℤ := .of fun p l => ((w l).1.map A).prod p.1 p.2
  have w717726 : ∀ l i j, ((w l).1.map B).prod i j = M (i, j) l := fun l i j => by
    have := map_list_prod (Int.castRingHom K).mapMatrix ((w l).1.map A)
    rw [List.map_map] at this
    rw [funext e]; exact (congrFun₂ this i j).symm
  refine ⟨ρ, inferInstance, fun l => w l, (Mᵀ * M).det, (Mᵀ * M).adjugate * Mᵀ, fun l => (w l).2.trans_eq d, fun z => ?_, ?_, fun x u => ?_⟩
  · obtain ⟨v, v0, z⟩ := exists_mulVec_eq_zero_iff.2 z
    have : M *ᵥ v = 0 := dotProduct_self_eq_zero.1 (by rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, z, zero_dotProduct])
    refine v0 (funext fun l => Int.cast_eq_zero.1 (Fintype.linearIndependent_iff.1 li (fun l => v l) (Matrix.ext fun i j => ?_) l))
    simpa [Matrix.sum_apply, w717726, mulVec, dotProduct, mul_comm] using congrArg (Int.cast (R := K)) (congrFun this (i, j))
  · have b : ∀ p l, |M p l| ≤ (n * H + 1) ^ (n * n) := fun p l =>
      (w433810 h _ _ _).trans (pow_le_pow_right₀ (le_add_of_nonneg_left (by positivity)) ((w l).2.trans_eq d))
    have := det_le (abv := .abs) (A := Mᵀ * M) fun k l => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun p _ =>
      (abs_mul _ _).trans_le (mul_le_mul (b p k) (b p l) (abs_nonneg _) (by positivity)))
    rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs, w821038]
    refine le_trans this ?_
    simp only [nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    push_cast
    exact mul_le_mul (Nat.cast_le.2 (Nat.factorial_le cd)) ((pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) _).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_left (by positivity)) cd)) (by positivity) (by positivity)
  · replace u := sp ▸ v576431 B u
    induction u using span_induction with
    | mem _ u =>
      obtain ⟨k, rfl⟩ := u
      have : ∀ l, ∑ p, (((Mᵀ * M).adjugate * Mᵀ) l p : K) * M p k = if l = k then ((Mᵀ * M).det : K) else 0 := fun l => by
        have := congrArg (Int.cast (R := K)) (congrFun₂ ((Matrix.mul_assoc _ _ _).trans (adjugate_mul (Mᵀ * M))) l k)
        rw [mul_apply, Int.cast_sum] at this
        simpa [one_apply] using this
      simp [w717726, this]
    | zero => simp
    | add a b _ _ p q => simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib, add_smul, p, q, smul_add]
    | smul a b _ p =>
      rw [smul_comm, ← p, Finset.smul_sum]
      simp only [Matrix.smul_apply, smul_eq_mul, mul_left_comm _ a, ← Finset.mul_sum, mul_smul]

end w399838.W
