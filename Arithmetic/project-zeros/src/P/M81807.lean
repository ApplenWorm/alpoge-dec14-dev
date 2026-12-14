module
public import P.M37875
public import P.M49694
public import P.M17947
public import P.M44585

@[expose] public section

noncomputable section

namespace w920300.w403676.v774328.w175802.w194744

open w357961 w357961.w904492 Matrix Polynomial

variable {K : Type} [Field K] {M : w322504.{0} K}

theorem w206274 (n q : ℕ) :
    (⊥ : M.Sub (Fin n)).v663963 (trunc K n q) ≤ (w459726 (0 : M.F) q).step (n : ℝ) := by
  rw [v747052.Sub.v186788]
  intro x hx
  rw [v747052.Sub.v205885, v747052.Sub.v254729, Submodule.mem_bot] at hx
  rw [w894653, w380618]
  intro j
  rw [w560912.w767154]
  by_cases hj : (n : ℝ) - ((j : ℕ) : ℝ) ≤ 0
  · rw [if_pos hj, v747052.Sub.v909321]
    exact Submodule.mem_top
  · rw [if_neg hj, v747052.Sub.v254729, Submodule.mem_bot]
    have hjn : (j : ℕ) < n := by
      push_neg at hj
      exact_mod_cast (by linarith : ((j : ℕ) : ℝ) < n)
    have h := congrFun hx ⟨j, hjn⟩
    rw [w830422] at h
    simp only [trunc, Fin.val_mk, Fin.val_inj, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, Pi.zero_apply] at h
    funext u
    simp [h]

theorem w516251 (𝔟 : w657597 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {i n q : ℕ}
    (w660186 : i ≤ n) (hnq : n ≤ q) :
    (𝔟.w324956 g i).map (w165934 ((X : K[X]) ^ (n - i)) i q) ≤ 𝔟.w324956 g q ⊔ (w459726 (0 : M.F) q).step (n : ℝ) := by
  rw [w042289.w197430 𝔟 hg, w042289.w197430 𝔟 hg]
  have h1 : (w042289.w311487 (w042289.w667821 𝔟 hg) i).map (w165934 ((X : K[X]) ^ (n - i)) i n) ≤
      w042289.w311487 (w042289.w667821 𝔟 hg) n := by
    have h := w042289.w165131 (w042289.w667821 𝔟 hg) (1 : K[X]) (i := n - i) (q := i) (n := n)
      (by omega)
    rwa [one_mul] at h
  have h2 : trunc K n q * w165934 ((X : K[X]) ^ (n - i)) i q = w165934 ((X : K[X]) ^ (n - i)) i n :=
    w042289.w188303 (by rw [natDegree_X_pow]; omega) n
  have h3 : ((w042289.w311487 (w042289.w667821 𝔟 hg) i).map (w165934 ((X : K[X]) ^ (n - i)) i q)).map
      (trunc K n q) ≤ (w042289.w311487 (w042289.w667821 𝔟 hg) q).map (trunc K n q) := by
    rw [v747052.Sub.v708928, h2, w042289.w962949 _ hnq]
    exact h1
  rw [v747052.Sub.w122697, v747052.Sub.v466605] at h3
  exact h3.trans (sup_le_sup_left (w206274 n q) _)

end w920300.w403676.v774328.w175802.w194744
