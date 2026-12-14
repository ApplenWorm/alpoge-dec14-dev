module

public import P.M86779

@[expose] public section

noncomputable section
namespace w387988.w897473

namespace w749123

open MvPolynomial

variable {L A : Type} [Field L]

theorem w363425 {J : Type} (x : J → L) (g : A → MvPolynomial J L) (R : MvPolynomial A L) :
    eval x (aeval g R) = eval (fun a => eval x (g a)) R := by
  induction R using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p b hp => rw [map_mul, map_mul, hp, aeval_X, map_mul, eval_X]

theorem v565175 [Fintype A] {m : ℕ} {R : MvPolynomial A L} (hR : R.IsHomogeneous m) (t : L) (y : A → L) :
    eval (t • y) R = t ^ m * eval y R := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have w795580 : ∑ i, d i = m := by
    rw [← Finsupp.degree_eq_sum]
    by_contra h
    exact (mem_support_iff.mp hd) (hR.coeff_eq_zero h)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, w795580]
  ring

theorem w457850 {J : Type} [Fintype J] [DecidableEq J] {m : ℕ} {P : MvPolynomial J L}
    (hP : P.IsHomogeneous m) (i : J) : P.coeff (Finsupp.single i m) = eval (Pi.single i 1) P := by
  rw [eval_eq', Finset.sum_eq_single (Finsupp.single i m)]
  · rw [Finset.prod_eq_one, mul_one]
    intro k _
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  · intro d hd w713276
    have w795580 : Finsupp.degree d = m := by
      by_contra h
      exact (mem_support_iff.mp hd) (hP.coeff_eq_zero h)
    obtain ⟨k, hki, hk⟩ : ∃ k, k ≠ i ∧ d k ≠ 0 := by
      by_contra! h
      apply w713276
      ext k
      by_cases hk : k = i
      · subst hk
        rw [Finsupp.single_eq_same, ← w795580, Finsupp.degree_eq_sum,
          Finset.sum_eq_single k (fun b _ hb => h b hb) (by simp)]
      · simp [h k hk, Ne.symm hk]
    rw [Finset.prod_eq_zero (Finset.mem_univ k), mul_zero]
    simp [hki, hk]
  · intro h
    simp [notMem_support_iff.mp h]

theorem w370885 {J : Type} [Fintype J] (u : J → A → L) {m : ℕ} {R : MvPolynomial A L}
    (hR : R.IsHomogeneous m) : (w578634 u R).IsHomogeneous m := by
  have h := hR.aeval (fun a => ∑ j, C (u j a) * X j) fun a =>
    IsHomogeneous.sum Finset.univ _ _ fun j _ => isHomogeneous_C_mul_X (u j a) j
  rwa [one_mul] at h

theorem w275189 {J : Type} [Fintype J] [DecidableEq J] (u : J → A → L) (R : MvPolynomial A L) (i : J) :
    eval (Pi.single i 1) (w578634 u R) = eval (u i) R := by
  rw [w578634, w363425]
  congr 2
  funext a
  simp [Pi.single_apply]

theorem w114266 [Fintype A] [DecidableEq A] {m : ℕ} {R : MvPolynomial A L} (v : Module.Basis A L (A → L))
    (a : A) (hR : R.IsHomogeneous m)
    (hinv : ∀ w ∈ Submodule.span L (v '' ↑(Finset.univ.erase a)),
      aeval (fun c => X c + C (w c)) R = R) (x : A → L) :
    eval x R = eval (v a) R * v.repr x a ^ m := by
  set w := ∑ b ∈ Finset.univ.erase a, v.repr x b • v b with w032782
  have hw : w ∈ Submodule.span L (v '' ↑(Finset.univ.erase a)) :=
    Submodule.sum_mem _ fun b hb => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, hb, rfl⟩)
  have hx : x = v.repr x a • v a + w := by
    rw [w032782, Finset.add_sum_erase Finset.univ (fun b => v.repr x b • v b) (Finset.mem_univ a)]
    exact (v.sum_repr x).symm
  calc eval x R = eval (v.repr x a • v a + w) R := by rw [← hx]
    _ = eval (v.repr x a • v a) (aeval (fun c => X c + C (w c)) R) := by
        rw [w363425]
        congr 2
        funext c
        simp
    _ = eval (v.repr x a • v a) R := by rw [hinv w hw]
    _ = eval (v a) R * v.repr x a ^ m := by rw [v565175 hR, mul_comm]

theorem w060488 [Fintype A] [DecidableEq A] {N : ℕ} {ℋ : Finset (MvPolynomial A L)}
    (v : Module.Basis A L (A → L)) (a : A)
    (h : w528823 (Submodule.span L (v '' ↑(Finset.univ.erase a))) N ℋ) : ∃ R ∈ ℋ, eval (v a) R ≠ 0 := by
  by_contra! w264725
  let ℓ : A → L := fun c => v.repr (fun j => if c = j then 1 else 0) a
  have hℓ : ∀ y : A → L, ∑ c, ℓ c * y c = v.repr y a := by
    intro y
    conv_rhs => rw [pi_eq_sum_univ y]
    simp [ℓ, map_sum, map_smul, mul_comm]
  have hW : ∀ w ∈ Submodule.span L (v '' ↑(Finset.univ.erase a)), v.repr w a = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b, hb, rfl⟩ := hy
      simp [Finset.ne_of_mem_erase hb]
    | zero => simp
    | add y z _ _ hy hz => simp [hy, hz]
    | smul c y _ hy => simp [hy]
  have w477261 : ∀ y ∈ Submodule.span (AlgebraicClosure L) ((fun w c => algebraMap L (AlgebraicClosure L) (w c)) ''
      (Submodule.span L (v '' ↑(Finset.univ.erase a)) : Set (A → L))),
      ∑ c, algebraMap L (AlgebraicClosure L) (ℓ c) * y c = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, hw, rfl⟩ := hy
      simp only [← map_mul, ← map_sum, hℓ, hW w hw, map_zero]
    | zero => simp
    | add y z _ _ hy hz => simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hy, hz, add_zero]
    | smul c y _ hy =>
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum, hy, mul_zero]
  have hmem := h.zeros (fun c => algebraMap L (AlgebraicClosure L) (v a c)) fun R hR => by
    rw [show (fun c => algebraMap L (AlgebraicClosure L) (v a c)) = algebraMap L _ ∘ v a from rfl,
      aeval_algebraMap_apply]
    have h0 : aeval (v a) R = 0 := w264725 R hR
    rw [h0, map_zero]
  have h1 := w477261 _ hmem
  simp only [← map_mul, ← map_sum, hℓ, Module.Basis.repr_self, Finsupp.single_eq_same, map_one] at h1
  exact one_ne_zero h1

theorem w195284 [Fintype A] [DecidableEq A] [CharZero L] (hE : w506806) (n : ℕ) (hn : 0 < n)
    (ℋ : Finset (MvPolynomial A L)) (v : Module.Basis A L (A → L)) (h₀ : w528823 ⊥ n ℋ) (s : Finset A) :
    ∃ (N : ℕ) (w245713 : Finset (MvPolynomial A L)) (e : A → ℕ), 0 < N ∧
      w528823 (Submodule.span L (v '' ↑s)) N w245713 ∧ (∀ b, e b + N ≤ 2 ^ s.card * N) ∧
      ∀ (M J : Type) [Fintype J] (S : w645814 L M) (wt : J → M → ℤ) (u : J → A → L) (j : A → J) (η : ℝ),
        (∀ b, u (j b) = v b) → (∀ H ∈ ℋ, S.Poly wt (w578634 u H) 0 (η * n)) →
          ∀ H ∈ w245713, S.Poly wt (w578634 u H) (∑ b, e b • wt (j b)) (2 ^ s.card * η * N) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨n, ℋ, 0, hn, by simpa using h₀, fun b => by simp, ?_⟩
    intro M J _ S wt u j η _ w708660 H hH
    simpa using w708660 H hH
  | insert b s hb ih =>
    obtain ⟨N, w245713, e, hN, w317217, he, hsize⟩ := ih
    obtain ⟨w168278, w619238, hsize'⟩ := hE L A _ N w245713 (v b) w317217
      (v.linearIndependent.notMem_span_image (by simpa using hb))
    refine ⟨N ^ 2, w168278, fun c => 2 * N * e c + if c = b then N ^ 2 else 0, by positivity, ?_, ?_, ?_⟩
    · have w477261 : Submodule.span L (v '' ↑(insert b s)) =
          Submodule.span L (v '' ↑s) ⊔ Submodule.span L {v b} := by
        rw [Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert, sup_comm]
      rw [w477261]
      exact w619238
    · intro c
      rw [Finset.card_insert_of_notMem hb, pow_succ 2 s.card]
      dsimp only
      have h2 := Nat.mul_le_mul_left (2 * N) (he c)
      split_ifs <;> nlinarith
    · intro M J _ S wt u j η hu w708660 H hH
      have h := hsize' M J S wt u (j b) _ _ (hu b) (hsize M J S wt u j η hu w708660) H hH
      have hα : (2 * N) • ∑ c, e c • wt (j c) + N ^ 2 • wt (j b) =
          ∑ c, (2 * N * e c + if c = b then N ^ 2 else 0) • wt (j c) := by
        simp only [add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul, ite_smul, zero_smul,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hρ : 2 * (N : ℝ) * (2 ^ s.card * η * N) = 2 ^ (insert b s).card * η * ((N ^ 2 : ℕ) : ℝ) := by
        rw [Finset.card_insert_of_notMem hb]
        push_cast
        ring
      rwa [hα, hρ] at h

end w749123

open w749123 MvPolynomial in
theorem w314242 : w749123 := by
  classical
  intro hE L A _ _ _ _ n ℋ v a hn h₀
  obtain ⟨m, w245713, e, hm, w317217, he, hsize⟩ := w195284 hE n hn ℋ v h₀ (Finset.univ.erase a)
  obtain ⟨R, hR, w533920⟩ := w060488 v a w317217
  have hcard : (Finset.univ.erase a).card ≤ Fintype.card A := Finset.card_erase_le
  refine ⟨eval (v a) R, m, e, w533920, hm, fun b => ?_, ?_⟩
  · calc e b ≤ 2 ^ (Finset.univ.erase a).card * m := by have := he b; omega
      _ ≤ 2 ^ Fintype.card A * m := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos hcard)
  · intro M J _ S wt u j η hη hu w708660 i
    have h := hsize M J S wt u j η hu w708660 R hR (Finsupp.single i m)
    rw [Finsupp.sum_single_index (zero_smul ℕ (wt i)),
      w457850 (w370885 u (w317217.homogeneous R hR)), w275189,
      w114266 v a (w317217.homogeneous R hR) (w317217.invariant R hR)] at h
    refine S.mono _ _ _ ?_ h
    have h2 : (2 : ℝ) ^ (Finset.univ.erase a).card ≤ 2 ^ Fintype.card A :=
      pow_le_pow_right₀ (by norm_num) hcard
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have := mul_le_mul_of_nonneg_right h2 (mul_nonneg hη hm0)
    nlinarith

end w387988.w897473
