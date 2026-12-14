module

public import P.M92196

@[expose] public section

namespace w387988

open WeierstrassCurve WeierstrassCurve.Affine Finset

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}

private def w468873 (v : AbsoluteValue K ℝ) (w573381 : IsNonarchimedean v) : Subring K where
  carrier := {a | v a ≤ 1}
  mul_mem' {a b} ha hb := by
    simpa using mul_le_mul (show v a ≤ 1 from ha) (show v b ≤ 1 from hb) (v.nonneg b) zero_le_one
  one_mem' := by simp
  add_mem' {a b} ha hb := (w573381 a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using (show v a ≤ 1 from ha)

private lemma w406357 (w573381 : IsNonarchimedean v) {a₀ a₁ a₂ a₃ a₄ : K} (h₀ : v a₀ ≤ 1)
    (h₁ : v a₁ ≤ 1) (h₂ : v a₂ ≤ 1) (h₃ : v a₃ ≤ 1) (h₄ : v a₄ ≤ 1) (x : K) :
    v (a₀ + a₁ * x + a₂ * x ^ 2 + a₃ * x ^ 3 + a₄ * x ^ 4) ≤ max 1 (v x) ^ 4 := by
  have hm : 1 ≤ max 1 (v x) := le_max_left _ _
  have term : ∀ {a : K} (i : ℕ), v a ≤ 1 → i ≤ 4 → v (a * x ^ i) ≤ max 1 (v x) ^ 4 := by
    intro a i ha hi
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left (by positivity) ha).trans
      ((pow_le_pow_left₀ (v.nonneg x) (le_max_right _ _) i).trans (pow_le_pow_right₀ hm hi))
  have add : ∀ {a b : K} {C : ℝ}, v a ≤ C → v b ≤ C → v (a + b) ≤ C :=
    fun ha hb ↦ (w573381 _ _).trans (max_le ha hb)
  refine add (add (add (add (h₀.trans (one_le_pow₀ hm)) ?_) (term 2 h₂ (by norm_num)))
    (term 3 h₃ (by norm_num))) (term 4 h₄ (by norm_num))
  simpa using term 1 h₁ (by norm_num)

private def w350625 (W : WeierstrassCurve K) (x : K) : K :=
  x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈

private lemma w863006 (w573381 : IsNonarchimedean v) {W : WeierstrassCurve K}
    (h₂ : v W.b₂ ≤ 1) (h₄ : v W.b₄ ≤ 1) (h₆ : v W.b₆ ≤ 1) (h₈ : v W.b₈ ≤ 1) (x : K) :
    v W.Δ * max 1 (v x) ^ 4 ≤ max (v (w350625 W x)) (v (w526547 W x)) := by
  set S := w468873 v w573381
  have w209945 : W.b₂ ∈ S := h₂
  have w316134 : W.b₄ ∈ S := h₄
  have w299819 : W.b₆ ∈ S := h₆
  have w286043 : W.b₈ ∈ S := h₈
  have mem : ∀ {a : K}, a ∈ S → v a ≤ 1 := fun h ↦ h
  have hx : 0 ≤ max 1 (v x) ^ 4 := by positivity
  set M := max (v (w350625 W x)) (v (w526547 W x))
  have comb : ∀ a b : K, v a ≤ max 1 (v x) ^ 4 → v b ≤ max 1 (v x) ^ 4 →
      v (a * w350625 W x + b * w526547 W x) ≤ max 1 (v x) ^ 4 * M := by
    intro a b ha hb
    refine (w573381 _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
    · exact mul_le_mul ha (le_max_left _ _) (v.nonneg _) hx
    · exact mul_le_mul hb (le_max_right _ _) (v.nonneg _) hx
  have e₁ : W.Δ = ((W.b₂ ^ 2 - 32 * W.b₄) + (-8 * W.b₂) * x + (-48) * x ^ 2 + 0 * x ^ 3 +
      0 * x ^ 4) * w350625 W x + ((W.b₂ * W.b₄ - 27 * W.b₆) + (-10 * W.b₄) * x +
      (-W.b₂) * x ^ 2 + 12 * x ^ 3 + 0 * x ^ 4) * w526547 W x := by
    unfold w350625 w526547 Δ
    linear_combination (-2 * (W.b₂ * x + 4 * W.b₄ + 6 * x ^ 2)) * W.b_relation
  have e₂ : W.Δ * x ^ 8 = (0 + (6 * W.b₄ * W.b₆ * W.b₈ - 6 * W.b₆ ^ 3) * x +
      (-W.b₂ * W.b₆ * W.b₈ + W.b₄ * W.b₆ ^ 2 + 12 * W.b₄ ^ 2 * W.b₈ - 12 * W.b₄ * W.b₆ ^ 2) *
        x ^ 2 +
      (4 * W.b₂ * W.b₄ * W.b₈ - 4 * W.b₄ ^ 2 * W.b₆ - 20 * W.b₆ * W.b₈) * x ^ 3 + W.Δ * x ^ 4) *
      w350625 W x + (0 + (6 * W.b₄ * W.b₈ ^ 2 - 6 * W.b₆ ^ 2 * W.b₈) * x +
      (-W.b₂ * W.b₈ ^ 2 + W.b₄ * W.b₆ * W.b₈ + 12 * W.b₄ * W.b₆ * W.b₈ - 12 * W.b₆ ^ 3) * x ^ 2 +
      (4 * W.b₂ * W.b₆ * W.b₈ - 4 * W.b₄ * W.b₆ ^ 2 - 20 * W.b₈ ^ 2) * x ^ 3 +
      (-W.b₂ * W.b₄ * W.b₈ + W.b₄ ^ 2 * W.b₆ + 5 * W.b₆ * W.b₈) * x ^ 4) * w526547 W x := by
    unfold w350625 w526547 Δ
    linear_combination (-2 * x ^ 4 * (-3 * W.b₂ * W.b₈ * x + 4 * W.b₄ ^ 2 * x ^ 2 +
      11 * W.b₄ * W.b₆ * x - 2 * W.b₄ * W.b₈ + 6 * W.b₆ ^ 2 - 10 * W.b₈ * x ^ 2)) * W.b_relation
  have w545071 : W.Δ ∈ S := by
    unfold Δ
    repeat' first | assumption | apply S.add_mem | apply S.sub_mem | apply S.mul_mem |
      apply S.neg_mem | apply S.pow_mem | apply ofNat_mem
  have d₁ : v W.Δ ≤ max 1 (v x) ^ 4 * M := by
    rw [e₁]
    refine comb _ _ (w406357 w573381 ?_ ?_ ?_ ?_ ?_ x) (w406357 w573381 ?_ ?_ ?_ ?_ ?_ x) <;>
      apply mem <;>
      repeat' first | assumption | apply S.add_mem | apply S.sub_mem | apply S.mul_mem |
        apply S.neg_mem | apply S.pow_mem | apply ofNat_mem | exact S.zero_mem
  have d₂ : v W.Δ * v x ^ 8 ≤ max 1 (v x) ^ 4 * M := by
    rw [← map_pow, ← map_mul, e₂]
    refine comb _ _ (w406357 w573381 ?_ ?_ ?_ ?_ ?_ x) (w406357 w573381 ?_ ?_ ?_ ?_ ?_ x) <;>
      apply mem <;>
      repeat' first | assumption | apply S.add_mem | apply S.sub_mem | apply S.mul_mem |
        apply S.neg_mem | apply S.pow_mem | apply ofNat_mem | exact S.zero_mem
  rcases le_total (v x) 1 with h | h
  · rw [max_eq_left h] at d₁ ⊢
    simpa using d₁
  · rw [max_eq_right h] at d₂ ⊢
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < v x ^ 4)
    calc v W.Δ * v x ^ 4 * v x ^ 4 = v W.Δ * v x ^ 8 := by ring
      _ ≤ v x ^ 4 * M := d₂
      _ = M * v x ^ 4 := mul_comm _ _

private lemma w187530 [DecidableEq K] (w573381 : IsNonarchimedean v)
    {W : WeierstrassCurve K} (h₂ : v W.b₂ ≤ 1) (h₄ : v W.b₄ ≤ 1) (h₆ : v W.b₆ ≤ 1)
    (h₈ : v W.b₈ ≤ 1) {P : W.toAffine.Point} (hP : P ≠ 0) (w322482 : P + P ≠ 0) :
    v W.Δ * max 1 (v (P.xRep 0)) ^ 4 ≤
      v (w526547 W (P.xRep 0)) * max 1 (v ((P + P).xRep 0)) := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h =>
    have hy : y ≠ W.toAffine.negY x y := fun hy ↦ w322482 (Point.add_self_of_Y_eq hy)
    have hψ : w526547 W x ≠ 0 := (den_duplication_eq_zero_iff h.1).not.mpr hy
    rw [Point.xRep_add_self_of_Y_ne h hy]
    simp only [Point.xRep_some, Matrix.cons_val_zero]
    change v W.Δ * max 1 (v x) ^ 4 ≤
      v (w526547 W x) * max 1 (v (w350625 W x / w526547 W x))
    have key := w863006 w573381 h₂ h₄ h₆ h₈ x
    rwa [map_div₀, mul_max_of_nonneg _ _ (v.nonneg _), mul_one, mul_div_cancel₀ _ (v.ne_zero hψ),
      max_comm (v (w526547 W x))]

private lemma w933280 {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) {k : ℕ} (hk : k ∈ Ico 1 p) :
    2 * k % p ∈ Ico 1 p := by
  rw [mem_Ico] at hk ⊢
  refine ⟨Nat.pos_of_ne_zero fun h ↦ ?_, Nat.mod_lt _ hp.pos⟩
  rcases (Nat.Prime.dvd_mul hp).mp (Nat.dvd_of_mod_eq_zero h) with h2 | hk'
  · exact absurd (Nat.le_of_dvd two_pos h2) (by omega)
  · exact absurd (Nat.le_of_dvd (by omega) hk') (by omega)

private lemma w327885 {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    Set.InjOn (fun k ↦ 2 * k % p) (Ico 1 p) := by
  intro a ha b hb hab
  simp only [coe_Ico, Set.mem_Ico] at ha hb
  have hc : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).mpr (by omega)
  have := Nat.ModEq.cancel_left_of_coprime hc hab
  rwa [Nat.ModEq, Nat.mod_eq_of_lt ha.2, Nat.mod_eq_of_lt hb.2] at this

private lemma w687531 {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (g : ℕ → ℝ) :
    ∏ k ∈ Ico 1 p, g (2 * k % p) = ∏ k ∈ Ico 1 p, g k := by
  rw [← prod_image (w327885 hp hp3)]
  congr 1
  refine eq_of_subset_of_card_le (fun j hj ↦ ?_) (card_image_of_injOn (w327885 hp hp3)).ge
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
  exact w933280 hp hp3 hk

theorem w998780 : w539547 := by
  intro K _ v W w573381 hΔ h₂ h₄ h₆ h₈ p T hp hp3 hT
  classical
  set f : ℕ → ℝ := fun k ↦ max 1 (v ((k • T).xRep 0))
  have w814852 : ∀ k ∈ Ico 1 p, k • T ≠ 0 := fun k hk ↦
    nsmul_ne_zero_of_lt_addOrderOf (by have := (mem_Ico.mp hk).1; omega) (hT ▸ (mem_Ico.mp hk).2)
  have key : ∀ k ∈ Ico 1 p,
      v W.Δ * f k ^ 4 ≤ v (w526547 W ((k • T).xRep 0)) * f (2 * k % p) := by
    intro k hk
    have h2 : k • T + k • T = (2 * k % p) • T := by
      rw [← add_nsmul, ← two_mul, ← hT, mod_addOrderOf_nsmul]
    have := w187530 w573381 h₂ h₄ h₆ h₈ (w814852 k hk)
      (h2 ▸ w814852 _ (w933280 hp hp3 hk))
    rwa [h2] at this
  have w728137 := prod_le_prod₀ (fun k _ ↦ by positivity) key
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, Nat.card_Ico, prod_pow,
    w687531 hp hp3] at w728137
  set M := ∏ k ∈ Ico 1 p, f k
  have hM : 1 ≤ M := one_le_prod₀ fun k _ ↦ le_max_left _ _
  have hψ : v W.Δ ^ (p - 1) ≤ ∏ k ∈ Ico 1 p, v (w526547 W ((k • T).xRep 0)) := by
    refine (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hM : 1 ≤ M ^ 3)).trans
      (le_of_mul_le_mul_right ?_ (by positivity : 0 < M))
    calc v W.Δ ^ (p - 1) * M ^ 3 * M = v W.Δ ^ (p - 1) * M ^ 4 := by ring
      _ ≤ _ := w728137
  unfold w546650
  rw [map_div₀, map_pow, map_pow, map_prod, le_div_iff₀ (pow_pos (v.pos hΔ) _), ← sq]
  exact pow_le_pow_left₀ (by positivity) hψ 2

end w387988
