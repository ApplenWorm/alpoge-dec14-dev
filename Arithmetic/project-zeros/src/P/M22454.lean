module
public import P.M29584

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace w357961
namespace w904492
namespace w042289
open v747052.Sub w322504
variable {K : Type} [Field K] {M : w322504.{0} K} {ι : Type}

def w270753 (f : ι → K[X]) (n : ℕ) : Matrix (Fin n) ι K := fun i j => (f j).coeff i

theorem w884667 (p : K[X]) {f : ι → K[X]} {n : ℕ} (hf : ∀ j, (f j).natDegree < n) (n' : ℕ) :
    w165934 p n n' * w270753 f n = w270753 (fun j => p * f j) n' := by
  ext r j
  simp only [Matrix.mul_apply, w165934, w270753]
  conv_rhs => rw [(f j).as_sum_range' n (hf j), Finset.mul_sum, finsetSum_coeff, ← Fin.sum_univ_eq_sum_range]
  congr! 1 with i
  rw [← C_mul_X_pow_eq_monomial, mul_left_comm, coeff_C_mul, mul_comm]

theorem w434862 (p : K[X]) (j : ℕ) : (p * X ^ j).natDegree ≤ p.natDegree + j :=
  natDegree_mul_le.trans (by simp)

theorem w250377 (p' : K[X]) {p : K[X]} {e e' : ℕ} (hp : p.natDegree + e ≤ e') (e'' : ℕ) :
    w165934 p' e' e'' * w165934 p e e' = w165934 (p' * p) e e'' := by
  refine (w884667 p' (f := fun i : Fin e => p * X ^ (i : ℕ)) (n := e')
    (fun i => (w434862 p i).trans_lt (by omega)) e'').trans (by ext r i; simp [w270753, w165934, mul_assoc])

theorem w078104 (q e : ℕ) : trunc K q e = w165934 1 e q := by
  ext i j; simp [trunc, w165934, coeff_X_pow]

theorem w672041 (e : ℕ) : w165934 (1 : K[X]) e e = 1 := by
  ext i j; simp [w165934, coeff_X_pow, Matrix.one_apply, Fin.ext_iff]

theorem w258307 {f : ι → K[X]} {n : ℕ} (hf : ∀ j, (f j).natDegree < n) (q : ℕ) :
    trunc K q n * w270753 f n = w270753 f q := by
  simpa [w078104] using w884667 1 hf q

theorem w188303 {p : K[X]} {e e' : ℕ} (hp : p.natDegree + e ≤ e') (q : ℕ) :
    trunc K q e' * w165934 p e e' = w165934 p e q := by
  rw [w078104, w250377 _ hp, one_mul]

theorem w267693 (r : K[X]) {i q n : ℕ} (hn : n ≤ q + i) (e : ℕ) :
    w165934 (r * X ^ i) q n * trunc K q e = w165934 (r * X ^ i) e n := by
  ext a j
  simp only [Matrix.mul_apply, w165934, trunc, mul_ite, mul_one, mul_zero]
  by_cases hj : (j : ℕ) < q
  · rw [Finset.sum_eq_single ⟨j, hj⟩] <;> simp_all [Fin.ext_iff]
  · rw [Finset.sum_eq_zero fun k _ => if_neg (by omega)]
    simp [mul_assoc, ← pow_add, coeff_mul_X_pow']
    omega

theorem w620242 {q q' : ℕ} (h : q ≤ q') (e : ℕ) : trunc K q q' * trunc K q' e = trunc K q e := by
  simpa [← w078104] using w267693 (1 : K[X]) (i := 0) (show q ≤ q' + 0 by omega) e

private theorem w530096 (q e : ℕ) (x : Fin e → M.W) (k : Fin q) :
    v089970 M.W (trunc K q e) x k = if h : (k : ℕ) < e then x ⟨k, h⟩ else 0 := by
  simp only [w830422, trunc, ite_smul, one_smul, zero_smul]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨k, h⟩] <;> simp_all [Fin.ext_iff, eq_comm]
  · exact Finset.sum_eq_zero fun j _ => if_neg (by omega)

private theorem w161923 (i q n : ℕ) (y : Fin q → M.W) (r : Fin n) :
    v089970 M.W (w165934 (X ^ i : K[X]) q n) y r = if h : i ≤ r ∧ (r : ℕ) - i < q then y ⟨r - i, h.2⟩ else 0 := by
  simp only [w830422, w165934, ← pow_add, coeff_X_pow, ite_smul, one_smul, zero_smul]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨r - i, h.2⟩] <;> simp_all [Fin.ext_iff]
    omega
  · exact Finset.sum_eq_zero fun j _ => if_neg (by omega)

theorem w441130 (i q : ℕ) :
    v663963 (trunc K i (q + i)) (⊥ : M.Sub _) = (⊤ : M.Sub _).map (w165934 (X ^ i) q (q + i)) := by
  ext x
  rw [v205885, v860310, v501117]
  refine ⟨fun hx => ⟨fun j => x ⟨j + i, by omega⟩, v900321 _, funext fun r => ?_⟩, ?_⟩
  · rw [w161923]
    split_ifs with h
    · congr 1; ext; simp; omega
    · simpa [w530096] using (congrFun hx ⟨r, by omega⟩).symm
  · rintro ⟨y, -, rfl⟩
    funext k
    simp [w530096, w161923]

theorem w198078 (i q : ℕ) : v663963 (w165934 (X ^ i : K[X]) q (q + i)) (⊥ : M.Sub _) = ⊥ := by
  refine bot_unique fun y hy => v860310.2 (funext fun j => ?_)
  simpa [w161923] using congrFun ((v205885.trans v860310).1 hy) ⟨j + i, by omega⟩

theorem w949625 (α β : K) : (C α * X + C β).natDegree ≤ 1 := natDegree_linear_le

theorem w710165 (g : Matrix (Fin 2) (Fin 2) K) {e : ℕ} (j : Fin e) :
    (w881701 g 0 ^ (j : ℕ) * w881701 g 1 ^ (e - 1 - j)).natDegree < e := by
  have := j.2
  grw [natDegree_mul_le, w881701, w881701, natDegree_pow_le_of_le _ natDegree_linear_le,
    natDegree_pow_le_of_le _ natDegree_linear_le]
  omega

theorem w312428 (g : Matrix (Fin 2) (Fin 2) K) (n e : ℕ) : trunc K n e * w741098 g e =
    w270753 (fun j : Fin e => w881701 g 0 ^ (j : ℕ) * w881701 g 1 ^ (e - 1 - j)) n :=
  w258307 (w710165 g) n

variable {a : w889322 M}

private theorem w132857 (α β : K) (e : ℕ) : w271316 α β e = w165934 (C α * X + C β) e (e + 1) := by
  ext i j
  simp only [w271316, w165934, add_mul, coeff_add, mul_assoc, ← pow_succ', coeff_C_mul, coeff_X_pow]
  split_ifs <;> simp_all

theorem w618261 (h : a.v795985) : a.v813164 := by
  intro α β e
  by_cases hab : (α, β) = 0
  · simp_all [show w271316 (0 : K) 0 e = 0 by ext; simp [w271316]]
  · exact w122697.2 (h α β e hab).ge

theorem w337181 (h : a.v813164) (e d : ℕ) : ∀ k ≤ d, (a e).map (w165934 (X ^ k) e (e + d)) ≤ a (e + d) := by
  induction d with
  | zero =>
    intro k hk
    simp [Nat.le_zero.1 hk, w672041]
  | succ d ih =>
    intro k hk
    obtain ⟨α, β, k', hk', hX⟩ : ∃ α β : K, ∃ k' ≤ d, (C α * X + C β) * X ^ k' = X ^ k := by
      rcases Nat.lt_or_ge d k with h' | h'
      · exact ⟨1, 0, d, le_rfl, by simp [show k = d + 1 by omega, pow_succ']⟩
      · exact ⟨0, 1, k, h', by simp⟩
    have hm := v747052.Sub.v708928 (w165934 (C α * X + C β) (e + d) (e + d + 1)) (w165934 (X ^ k') e (e + d)) (a e)
    rw [w250377 _ (by simp; omega), hX, ← w132857] at hm
    rw [← add_assoc, ← hm]
    exact (v146988 _ (ih k' hk')).trans (h α β _)

private theorem w003473 (p : K[X]) (e e' : ℕ) :
    w165934 p e e' = ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • w165934 (X ^ k) e e' := by
  ext r i
  conv_lhs => rw [w165934, p.as_sum_range_C_mul_X_pow, Finset.sum_mul, finsetSum_coeff]
  simp [Matrix.sum_apply, w165934, mul_assoc]

theorem w487153 (h : a.v813164) {p : K[X]} {e e' : ℕ} (hp : ∀ j < e, p.natDegree + j < e') :
    (a e).map (w165934 p e e') ≤ a e' := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp [show a 0 = ⊥ from bot_unique fun x _ => v860310.2 (funext fun i => i.elim0)]
  have := hp (e - 1) (by omega)
  obtain ⟨d, rfl⟩ : ∃ d, e' = e + d := ⟨e' - e, by omega⟩
  rw [w003473]
  exact v138734 _ _ fun k hk =>
    (w605169 _ _ _).trans (w337181 h e d k (by simp at hk; omega))

structure w046221 (a : w889322 M) (p : K[X]) (d : ℕ) : Prop where
  deg : p.natDegree ≤ d
  comap_eq : ∀ e e', e' = e + d → (a e').v663963 (w165934 p e e') = a e

theorem w046221.v122109 : w046221 a 1 0 :=
  ⟨by simp, fun e _ he => by rw [he, add_zero, w672041, w814341]⟩

theorem w046221.v957874 (h : a.v795985) {α β : K} (h₀ : (α, β) ≠ 0) : w046221 a (C α * X + C β) 1 :=
  ⟨w949625 α β, fun e _ he => he ▸ w132857 α β e ▸ h α β e h₀⟩

theorem w046221.mul {p p' : K[X]} {d d' : ℕ} (h : w046221 a p d) (h' : w046221 a p' d') : w046221 a (p * p') (d + d') := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add h.deg h'.deg), fun e e' he => ?_⟩
  rw [← w250377 p (e' := e + d') (by have := h'.deg; omega), ← v915491,
    h.comap_eq _ _ (by omega), h'.comap_eq _ _ rfl]

theorem w046221.v227210 {J : Type} (s : Finset J) {p : J → K[X]} {d : J → ℕ} (h : ∀ j, w046221 a (p j) (d j)) :
    w046221 a (∏ j ∈ s, p j) (∑ j ∈ s, d j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact w046221.v122109
  | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj]; exact (h j).mul ih

theorem w046221.pow {p : K[X]} (h : w046221 a p 1) (n : ℕ) : w046221 a (p ^ n) n := by
  simpa using w046221.v227210 (Finset.range n) fun _ => h

theorem w046221.v235622 (h : a.v795985) (n : ℕ) : w046221 a (X ^ n) n := by
  simpa using (w046221.v957874 h (α := 1) (β := 0) (by simp)).pow n

end w042289
end w904492
end w357961
