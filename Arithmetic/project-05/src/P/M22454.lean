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
  ext i j
  simp only [Matrix.mul_apply, w165934, w270753]
  conv_rhs => rw [(f j).as_sum_range_C_mul_X_pow' (hf j), Finset.mul_sum, finsetSum_coeff]
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_left_comm, coeff_C_mul, mul_comm]

theorem w434862 (p : K[X]) (j : ℕ) : (p * X ^ j).natDegree ≤ p.natDegree + j :=
  natDegree_mul_le.trans (by simp)

theorem w250377 (p' : K[X]) {p : K[X]} {e e' : ℕ} (hp : p.natDegree + e ≤ e') (e'' : ℕ) :
    w165934 p' e' e'' * w165934 p e e' = w165934 (p' * p) e e'' := by
  refine (w884667 p' (f := fun j : Fin e => p * X ^ (j : ℕ)) (fun j => ?_) e'').trans ?_
  · have := w434862 p j
    omega
  · simp only [← mul_assoc]
    rfl

theorem w078104 (q e : ℕ) : trunc K q e = w165934 1 e q := by
  ext i j
  simp [trunc, w165934, coeff_X_pow]

theorem w672041 (e : ℕ) : w165934 (1 : K[X]) e e = 1 := by
  ext i j
  simp [w165934, coeff_X_pow, Matrix.one_apply, Fin.ext_iff]

theorem w258307 {f : ι → K[X]} {n : ℕ} (hf : ∀ j, (f j).natDegree < n) (q : ℕ) :
    trunc K q n * w270753 f n = w270753 f q := by
  simp only [w078104, w884667 1 hf, one_mul]

theorem w188303 {p : K[X]} {e e' : ℕ} (hp : p.natDegree + e ≤ e') (q : ℕ) :
    trunc K q e' * w165934 p e e' = w165934 p e q := by
  rw [w078104, w250377 1 hp, one_mul]

theorem w267693 (r : K[X]) {i q n : ℕ} (hn : n ≤ q + i) (e : ℕ) :
    w165934 (r * X ^ i) q n * trunc K q e = w165934 (r * X ^ i) e n := by
  ext m j
  simp only [Matrix.mul_apply, trunc, mul_ite, mul_one, mul_zero]
  by_cases hj : (j : ℕ) < q
  · rw [Finset.sum_eq_single ⟨j, hj⟩ (fun k _ hk => ite_eq_right fun h => hk (Fin.ext h)) (by simp), ite_eq_left rfl]
    rfl
  · rw [Finset.sum_eq_zero fun k _ => ite_eq_right (by omega), w165934, mul_assoc, ← pow_add, coeff_mul_X_pow',
      ite_eq_right]
    omega

theorem w620242 {q q' : ℕ} (h : q ≤ q') (e : ℕ) : trunc K q q' * trunc K q' e = trunc K q e := by
  simpa [← w078104] using w267693 (1 : K[X]) (i := 0) h e

theorem w441130 (i q : ℕ) :
    v663963 (trunc K i (q + i)) (⊥ : M.Sub _) = (⊤ : M.Sub _).map (w165934 (X ^ i) q (q + i)) := by
  apply le_antisymm
  · intro x hx
    refine ⟨fun k => x ⟨k + i, by omega⟩, v900321 _, funext fun r => ?_⟩
    simp only [w830422, w165934, ← pow_add, coeff_X_pow, ite_smul, one_smul, zero_smul]
    by_cases hr : (r : ℕ) < i
    · have h := congrFun (v860310.1 (v205885.1 hx)) ⟨r, hr⟩
      rw [w830422, Finset.sum_eq_single r (fun k _ hk => by simp [trunc, Fin.ext_iff.not.1 hk.symm])
        (by simp)] at h
      rw [Finset.sum_eq_zero fun k _ => ite_eq_right (by omega)]
      simpa [trunc] using h.symm
    · rw [Finset.sum_eq_single ⟨r - i, by omega⟩ (fun k _ hk => ite_eq_right fun h => hk (Fin.ext (by simp; omega)))
        (by simp), ite_eq_left (by simp; omega)]
      congr 1
      exact Fin.ext (by simp; omega)
  · rw [← w122697, v747052.Sub.v708928, w188303 (by simp [add_comm])]
    have : w165934 (X ^ i : K[X]) q i = 0 := by
      ext r k
      rw [w165934, ← pow_add, coeff_X_pow, ite_eq_right (by omega), Matrix.zero_apply]
    rw [this, w679744]

theorem w198078 (i q : ℕ) : v663963 (w165934 (X ^ i : K[X]) q (q + i)) (⊥ : M.Sub _) = ⊥ :=
  w011500 (pow_ne_zero i X_ne_zero) q i (by simp)

theorem w949625 (α β : K) : (C α * X + C β).natDegree ≤ 1 := natDegree_linear_le

theorem w710165 (g : Matrix (Fin 2) (Fin 2) K) {e : ℕ} (j : Fin e) :
    (w881701 g 0 ^ (j : ℕ) * w881701 g 1 ^ (e - 1 - j)).natDegree < e := by
  have h : ∀ i n, (w881701 g i ^ n).natDegree ≤ n := fun i n =>
    natDegree_pow_le.trans ((Nat.mul_le_mul_left n (w949625 (g i 0) (g i 1))).trans_eq (mul_one n))
  have := natDegree_mul_le.trans (add_le_add (h 0 j) (h 1 (e - 1 - j)))
  omega

theorem w312428 (g : Matrix (Fin 2) (Fin 2) K) (n e : ℕ) : trunc K n e * w741098 g e =
    w270753 (fun j : Fin e => w881701 g 0 ^ (j : ℕ) * w881701 g 1 ^ (e - 1 - j)) n :=
  w258307 (w710165 g) n

variable {a : w889322 M}

theorem w618261 (h : a.v795985) : a.v813164 := fun α β e => by
  by_cases h₀ : (α, β) = 0
  · obtain ⟨rfl, rfl⟩ := Prod.mk_eq_zero.1 h₀
    have : w271316 (0 : K) 0 e = 0 := by
      ext i j
      simp [w271316]
    rw [this, w679744]
    exact bot_le
  · exact w122697.2 (h α β e h₀).ge

theorem w337181 (h : a.v813164) (e d : ℕ) : ∀ k ≤ d, (a e).map (w165934 (X ^ k) e (e + d)) ≤ a (e + d) := by
  induction d with
  | zero =>
    intro k hk
    rw [Nat.le_zero.1 hk, pow_zero]
    exact le_of_eq (by rw [show w165934 (1 : K[X]) e (e + 0) = 1 from w672041 e, v747052.Sub.v117787]; rfl)
  | succ d ih =>
    have step : ∀ (α β : K) (k : ℕ), k ≤ d →
        (a e).map (w165934 ((C α * X + C β) * X ^ k) e (e + d + 1)) ≤ a (e + d + 1) := fun α β k hk => by
      rw [← w250377 _ (e' := e + d) (by simp; omega), ← v747052.Sub.v708928, ← w132857]
      exact (v146988 _ (ih k hk)).trans (h α β _)
    intro k hk
    rw [← add_assoc]
    rcases hk.eq_or_lt with rfl | hk
    · simpa [pow_succ'] using step 1 0 d le_rfl
    · simpa using step 0 1 k (by omega)

theorem w487153 (h : a.v813164) {p : K[X]} {e e' : ℕ} (hp : ∀ j < e, p.natDegree + j < e') :
    (a e).map (w165934 p e e') ≤ a e' := by
  rcases e.eq_zero_or_pos with rfl | he
  · rw [Subsingleton.elim (w165934 p 0 e') 0, w679744]
    exact bot_le
  obtain ⟨d, rfl⟩ : ∃ d, e' = e + d := ⟨e' - e, by have := hp (e - 1) (by omega); omega⟩
  have hd : p.natDegree ≤ d := by
    have := hp (e - 1) (by omega)
    omega
  have : w165934 p e (e + d) = ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • w165934 (X ^ k) e (e + d) := by
    ext i j
    conv_lhs => rw [w165934, p.as_sum_range_C_mul_X_pow, Finset.sum_mul, finsetSum_coeff]
    simp only [Matrix.sum_apply, Matrix.smul_apply, w165934, mul_assoc, coeff_C_mul, smul_eq_mul]
  rw [this]
  exact v138734 _ _ fun k hk => (w605169 _ _ _).trans
    (w337181 h e d k (by have := Finset.mem_range.1 hk; omega))

structure w046221 (a : w889322 M) (p : K[X]) (d : ℕ) : Prop where
  deg : p.natDegree ≤ d
  comap_eq : ∀ e e', e' = e + d → (a e').v663963 (w165934 p e e') = a e

theorem w046221.v122109 : w046221 a 1 0 :=
  ⟨by simp, fun e e' h => by rw [h.trans (add_zero e), w672041, v747052.Sub.w814341]⟩

theorem w046221.v957874 (h : a.v795985) {α β : K} (h₀ : (α, β) ≠ 0) : w046221 a (C α * X + C β) 1 :=
  ⟨w949625 α β, by rintro e _ rfl; rw [← w132857]; exact h α β e h₀⟩

theorem w046221.mul {p p' : K[X]} {d d' : ℕ} (h : w046221 a p d) (h' : w046221 a p' d') : w046221 a (p * p') (d + d') where
  deg := natDegree_mul_le.trans (add_le_add h.deg h'.deg)
  comap_eq e e' he := by
    rw [← w250377 p (e' := e + d') (by have := h'.deg; omega), ← v915491,
      h.comap_eq _ _ (by omega), h'.comap_eq _ _ rfl]

theorem w046221.pow {p : K[X]} (h : w046221 a p 1) (n : ℕ) : w046221 a (p ^ n) n := by
  induction n with
  | zero => simpa using w046221.v122109
  | succ n ih => exact pow_succ p n ▸ ih.mul h

theorem w046221.v227210 {J : Type} (s : Finset J) {p : J → K[X]} {d : J → ℕ} (h : ∀ j, w046221 a (p j) (d j)) :
    w046221 a (∏ j ∈ s, p j) (∑ j ∈ s, d j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w046221.v122109
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact (h j).mul ih

theorem w046221.v235622 (h : a.v795985) (n : ℕ) : w046221 a (X ^ n) n := by
  simpa using (w046221.v957874 h (α := 1) (β := 0) (by simp)).pow n

end w042289
end w904492
end w357961
