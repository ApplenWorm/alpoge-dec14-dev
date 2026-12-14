module
public import P.M37875
public import P.M80787
public import P.M44585
public import P.M19127
public import P.M17947

@[expose] public section

noncomputable section

namespace w920300.w403676.v774328.w175802.w164368

open w357961 w357961.w904492 Matrix Polynomial

variable {K : Type} [Field K] {M : w322504.{0} K}

theorem w926835 {e : ℕ} (A : M.Sub (Fin e)) (k q : ℕ) :
    A.map (w165934 ((X : K[X]) ^ k) e q) ≤ (w459726 (0 : M.F) q).step (k : ℝ) := by
  rw [v747052.Sub.v186788]
  intro y hy
  obtain ⟨x, -, rfl⟩ := v747052.Sub.v501117.mp hy
  rw [w894653, w380618]
  intro j
  rw [w560912.w767154]
  split_ifs with hj
  · exact Submodule.mem_top
  · have hjk : (j : ℕ) < k := by
      push_neg at hj
      exact_mod_cast (by linarith : (((j : ℕ) : ℝ)) < k)
    have h0 : v089970 M.W (w165934 ((X : K[X]) ^ k) e q) x j = 0 := by
      rw [w830422]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp only [w165934, ← pow_add, Polynomial.coeff_X_pow]
      rw [if_neg (by omega), zero_smul]
    exact (Submodule.mem_bot K).mpr (funext fun _ => h0)

end w920300.w403676.v774328.w175802.w164368
