module

public import P.M14884
public import P.M06834
public import P.M80787
public import P.M78263
public import P.M14729

@[expose] public section

noncomputable section

namespace w920300.w403676.w978382.w490973

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial w903466 w920300.w403676 w920300.w403676.w978382

variable {A : v746865} {k : ℕ}

private theorem w890234 (c : ℤ) (f : ℤ[X]) {N : ℕ} (hf : f.natDegree < N) (m : ℕ) :
    (Polynomial.taylor c f).coeff m =
      ∑ n : Fin N, c ^ ((n : ℕ) - m) * ((n : ℕ).choose m : ℤ) * f.coeff n := by
  conv_lhs => rw [f.as_sum_range' N hf]
  simp only [map_sum, Polynomial.taylor_monomial, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_add_C_pow]
  rw [← Fin.sum_univ_eq_sum_range (fun n => f.coeff n * (c ^ (n - m) * (n.choose m : ℤ))) N]
  exact Finset.sum_congr rfl fun n _ => by ring

private theorem w051843 (node : Fin k → ℤ) : (w607290 node).natDegree ≤ k := by
  unfold w607290
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  refine (Finset.sum_le_sum fun w _ => Polynomial.natDegree_X_sub_C_le (node w)).trans ?_
  simp

private theorem w030084 (node : Fin k → ℤ) {R : ℕ} (p : Fin (2 * R) × Fin k) :
    ((Polynomial.X : ℤ[X]) ^ (p.2 : ℕ) * w607290 node ^ (p.1 : ℕ)).natDegree < 2 * R * k := by
  have h1 := Polynomial.natDegree_mul_le (p := (Polynomial.X : ℤ[X]) ^ (p.2 : ℕ)) (q := w607290 node ^ (p.1 : ℕ))
  have h2 : ((Polynomial.X : ℤ[X]) ^ (p.2 : ℕ)).natDegree ≤ p.2 := Polynomial.natDegree_X_pow_le _
  have h3 : (w607290 node ^ (p.1 : ℕ)).natDegree ≤ (p.1 : ℕ) * k :=
    Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ (w051843 node))
  have h4 : (p.1 : ℕ) * k + k ≤ 2 * R * k := by
    have := Nat.mul_le_mul_right k (Nat.succ_le_of_lt p.1.2)
    rwa [Nat.succ_mul] at this
  have h5 := p.2.2
  omega

private theorem w951870 (node : Fin k → ℤ) {R : ℕ} (v : Fin k) (m : Fin (2 * R * k)) (m' : Fin (2 * R))
    (hm : (m : ℕ) = m') (p : Fin (2 * R) × Fin k) :
    ∑ n, w786356 (node v) (2 * R * k) m n * w279570 node R n p = w229600 node R (m', v) p := by
  simp only [w786356, w279570, w229600, Matrix.of_apply]
  rw [w890234 (node v) _ (w030084 node p), hm]

private theorem w097486 {ι κ μ : Type} [Fintype κ] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (i : μ) (j : ι) :
    (w837720 ℚ s * w837720 ℚ t) i j = ((∑ n, s i n * t n j : ℤ) : ℚ) := by
  simp [w837720, Matrix.mul_apply]

theorem w361881 (E : w494126 A k) (node : Fin k → ℤ) (hg : ∀ v, E.w858857 v = w320320 (node v)) {R : ℕ}
    (hR : ∀ v, E.R v = R) :
    pull node R (w239560 E.z R) = (E.w915440 (2 * R * k)).v663963 (w837720 ℚ (w279570 node R)) := by
  ext x
  rw [pull, v747052.Sub.v205885, v747052.Sub.v205885, w176946 E node hg hR]
  simp only [w239560, v747052.Sub.v089462, w904492.w380618, w240270]
  have key : ∀ (v : Fin k) (m : Fin (2 * R * k)) (m' : Fin (2 * R)), (m : ℕ) = m' →
      v089970 A.M.W (w837720 ℚ (w786356 (node v) (2 * R * k)) * w837720 ℚ (w279570 node R)) x m =
        v089970 A.M.W (w837720 ℚ (w229600 node R)) x (m', v) := by
    intro v m m' hm
    rw [w830422, w830422]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [w097486, w951870 node v m m' hm p]
    simp [w837720]
  constructor
  · intro h v m
    by_cases hm : (m : ℕ) < 2 * R
    · rw [key v m ⟨m, hm⟩ rfl]
      exact h v ⟨m, hm⟩
    · have hle : ((R : ℝ) - ((m : ℕ) : ℝ)) ≤ -(E.R v : ℝ) := by
        rw [hR v]
        have : ((2 * R : ℕ) : ℝ) ≤ ((m : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_not_lt hm
        push_cast at this
        linarith
      rw [w080701.w097391.w431374 (E.int v) hle]
      trivial
  · intro h v m'
    have hk : 0 < k := Fin.pos v
    have hm : (m' : ℕ) < 2 * R * k := by
      have := m'.2
      have : 2 * R ≤ 2 * R * k := Nat.le_mul_of_pos_right _ hk
      omega
    have := h v ⟨m', hm⟩
    rwa [key v ⟨m', hm⟩ m' rfl] at this


end w920300.w403676.w978382.w490973
