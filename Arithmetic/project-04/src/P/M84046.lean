import Mathlib
set_option autoImplicit false
open MvPolynomial NumberField
namespace w756626.K.w286255

variable {k K F σ κ : Type} [Field k] [Field K] [Field F]

theorem hom (i : σ) (e : κ → σ) (R : MvPolynomial κ ℤ) : ∃ (n : ℕ) (P : MvPolynomial σ k),
    ∀ (L : Type) [Field L] [Algebra k L] (z : σ → L), z i ≠ 0 → aeval z P = z i ^ n * aeval (fun l => z (e l) / z i) R := by
  induction R using MvPolynomial.induction_on with
  | C c => exact ⟨0, (c : MvPolynomial σ k), fun L _ _ z _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨n, P, h⟩ := hp
    obtain ⟨m, Q, h'⟩ := hq
    exact ⟨n + m, X i ^ m * P + X i ^ n * Q, fun L _ _ z hz => by
      simp only [map_add, map_mul, map_pow, aeval_X, h L z hz, h' L z hz]; ring⟩
  | mul_X p l hp =>
    obtain ⟨n, P, h⟩ := hp
    refine ⟨n + 1, P * X (e l), fun L _ _ z hz => ?_⟩
    simp only [map_mul, aeval_X, h L z hz]
    rw [pow_succ, mul_mul_mul_comm, mul_div_cancel₀ _ hz]

theorem spec [Algebra k K] [Algebra k F] {z : σ → K} {z' : σ → F} (h : ∀ P : MvPolynomial σ k, aeval z P = 0 → aeval z' P = 0)
    (i : σ) (e : κ → σ) (hi : z' i ≠ 0) : z i ≠ 0 ∧ ∀ R : MvPolynomial κ ℤ, aeval (fun l => z (e l) / z i) R = 0 →
      aeval (fun l => z' (e l) / z' i) R = 0 := by
  have h0 : z i ≠ 0 := fun c => hi (by simpa using h (X i) (by simpa using c))
  refine ⟨h0, fun R r => ?_⟩
  obtain ⟨n, P, p⟩ := hom (k := k) i e R
  have := h P (by rw [p K z h0, r, mul_zero])
  rw [p F z' hi] at this
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero n hi)

theorem w952183 (O : ValuationSubring F) {t : σ → F} {P : MvPolynomial σ ℤ} {N : ℕ} (w314287 : (N : F) ≠ 0)
    (d : constantCoeff P ∣ N) (e : aeval t P = 0) : ∃ l, O.valuation N ≤ O.valuation (t l) := by
  by_contra! h
  have w674330 : ∀ c : ℤ, O.valuation (c : F) ≤ 1 := fun c => (O.valuation_le_one_iff _).2 (intCast_mem O c)
  have n1 : O.valuation (N : F) ≤ 1 := (O.valuation_le_one_iff _).2 (natCast_mem O N)
  have key : ∀ Q : MvPolynomial σ ℤ, O.valuation (aeval t Q) ≤ 1 ∧
      O.valuation (aeval t Q - (constantCoeff Q : ℤ)) < O.valuation N := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C c =>
      rw [aeval_C, constantCoeff_C, eq_intCast, sub_self, map_zero]
      exact ⟨w674330 c, (Valuation.pos_iff _).2 w314287⟩
    | add p q hp hq =>
      rw [map_add, map_add constantCoeff, Int.cast_add, add_sub_add_comm]
      exact ⟨O.valuation.map_add_le hp.1 hq.1, O.valuation.map_add_lt hp.2 hq.2⟩
    | mul_X p l hp =>
      have : O.valuation (aeval t (p * X l)) < O.valuation N := by
        rw [map_mul, map_mul, aeval_X]
        exact (mul_le_of_le_one_left' hp.1).trans_lt (h l)
      rw [map_mul constantCoeff, constantCoeff_X, mul_zero, Int.cast_zero, sub_zero]
      exact ⟨this.le.trans n1, this⟩
  have := (key P).2
  obtain ⟨m, hm⟩ := d
  rw [e, zero_sub, Valuation.map_neg, ← Int.cast_natCast N, hm, Int.cast_mul, map_mul] at this
  exact this.not_ge (mul_le_of_le_one_right' (w674330 m))

theorem v447657 (f : AbsoluteValue F ℝ) (hf : ∀ c : ℤ, f c = c.natAbs) {t : σ → F} {P : MvPolynomial σ ℤ} {N : ℕ}
    (b : ∑ a ∈ P.support, (P.coeff a).natAbs ≤ N) (n : P.coeff 0 ≠ 0) (e : aeval t P = 0) : ∃ l, 1 ≤ N * f (t l) := by
  classical
  by_contra! h
  have c1 : 1 ≤ (P.coeff 0).natAbs := Int.natAbs_pos.2 n
  rw [← Finset.add_sum_erase _ _ (mem_support_iff.2 n)] at b
  have w966260 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have t1 : ∀ l, f (t l) ≤ 1 := fun l => by nlinarith [h l, f.nonneg (t l)]
  have mon : ∀ α ∈ P.support.erase 0, N * f (∏ l ∈ α.support, t l ^ α l) ≤ 1 := fun α hα => by
    obtain ⟨l, m⟩ := Finsupp.support_nonempty_iff.2 (Finset.ne_of_mem_erase hα)
    rw [← Finset.mul_prod_erase _ _ m, map_mul, map_pow, map_prod]
    have a1 : ∏ i ∈ α.support.erase l, f (t i ^ α i) ≤ 1 := Finset.prod_le_one₀ (fun _ _ => f.nonneg _) fun i _ => by
      rw [map_pow]; exact pow_le_one₀ (f.nonneg _) (t1 i)
    have a2 : f (t l) ^ α l ≤ f (t l) := pow_le_of_le_one (f.nonneg _) (t1 l) (Finsupp.mem_support_iff.1 m)
    exact le_trans (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (by positivity) a1).trans a2) (by positivity)) (h l).le
  rw [aeval_def, eval₂_eq, ← Finset.add_sum_erase _ _ (mem_support_iff.2 n)] at e
  have e' : ((P.coeff 0 : ℤ) : F) = -∑ α ∈ P.support.erase 0, (P.coeff α : F) * ∏ l ∈ α.support, t l ^ α l :=
    eq_neg_of_add_eq_zero_left (by simpa only [eq_intCast, Finsupp.support_zero, Finset.prod_empty, mul_one] using e)
  have u : (N : ℝ) * (P.coeff 0).natAbs ≤ ∑ α ∈ P.support.erase 0, ((P.coeff α).natAbs : ℝ) := by
    rw [← hf, e', f.map_neg]
    refine (mul_le_mul_of_nonneg_left (f.sum_le _ _) (by positivity)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun α hα => ?_
    rw [map_mul, hf, mul_left_comm]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (mon α hα)
  rw [← Nat.cast_mul, ← Nat.cast_sum, Nat.cast_le] at u
  nlinarith

theorem both [CharZero F] [Fintype σ] [Fintype κ] {α : σ → F} {β : κ → F} {G : ℕ} (h : ∀ i, α i ≠ 0 → ∃ R : MvPolynomial κ ℤ,
    ∑ a ∈ R.support, (R.coeff a).natAbs ≤ G ∧ aeval (fun l => β l / α i) R = 0 ∧ R.coeff 0 ≠ 0) :
    (∀ v : InfinitePlace F, ⨆ i, v (α i) ≤ (G.factorial : ℕ) * ⨆ l, v (β l)) ∧ ∀ O : ValuationSubring F,
      O.valuation (G.factorial : ℕ) * (Finset.univ.sup fun i => O.valuation (α i)) ≤ Finset.univ.sup fun l => O.valuation (β l) := by
  refine ⟨fun v => ?_, fun O => ?_⟩
  · have p : 0 ≤ (G.factorial : ℝ) * ⨆ l, v (β l) := mul_nonneg (Nat.cast_nonneg _) (Real.iSup_nonneg fun _ => apply_nonneg v _)
    refine Real.iSup_le (fun i => ?_) p
    obtain e | e := eq_or_ne (α i) 0
    · rwa [e, map_zero]
    obtain ⟨R, r1, r2, w080042⟩ := h i e
    obtain ⟨l, m⟩ := v447657 v.1 (fun c => by
      rw [show v.1 (c : F) = v (c : F) from rfl, ← v.norm_embedding_eq, map_intCast, Complex.norm_intCast]; simp)
      (r1.trans (Nat.self_le_factorial G)) w080042 r2
    rw [map_div₀, ← mul_div_assoc, one_le_div (v.1.pos e)] at m
    exact le_trans m (mul_le_mul_of_nonneg_left (le_ciSup (f := fun l => v (β l)) (Finite.bddAbove_range _) l) (Nat.cast_nonneg _))
  · refine Finset.sup_induction (p := fun s => O.valuation (G.factorial : ℕ) * s ≤ _) (by rw [bot_eq_zero, mul_zero]; exact zero_le)
      (fun x p y q => by rcases le_total x y with c | c; exacts [by rwa [sup_eq_right.2 c], by rwa [sup_eq_left.2 c]]) fun i _ => ?_
    obtain e | e := eq_or_ne (α i) 0
    · rw [e, map_zero, mul_zero]; exact zero_le
    obtain ⟨R, r1, r2, w080042⟩ := h i e
    obtain ⟨l, m⟩ := w952183 O (N := G.factorial) (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero G))
      (Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 w080042)
        ((Finset.single_le_sum (f := fun a => (R.coeff a).natAbs) (fun _ _ => Nat.zero_le _) (mem_support_iff.2 w080042)).trans r1)))) r2
    rw [map_div₀, le_div_iff₀ ((Valuation.pos_iff _).2 e)] at m
    exact m.trans (Finset.le_sup (f := fun l => O.valuation (β l)) (Finset.mem_univ l))

theorem w278090 [Fintype σ] [Fintype κ] (O : ValuationSubring K) {a : σ → K} {b : κ → K}
    (h : (Finset.univ.sup fun i => O.valuation (a i)) ≤ Finset.univ.sup fun l => O.valuation (b l)) {i : σ} (hi : a i ≠ 0) :
    ∃ l, 1 ≤ O.valuation (b l / a i) := by
  have v0 : 0 < O.valuation (a i) := (Valuation.pos_iff _).2 hi
  obtain ⟨l, -, m⟩ := (Finset.le_sup_iff (by rwa [bot_eq_zero])).1
    ((Finset.le_sup (f := fun i => O.valuation (a i)) (Finset.mem_univ i)).trans h)
  exact ⟨l, by rwa [map_div₀, le_div_iff₀ v0, one_mul]⟩

theorem w700363 {_ : Algebra ℚ k} (a : Algebra.IsAlgebraic ℚ k) [Algebra k K] [CharZero K] (O : ValuationSubring K)
    (h : ∀ q : ℚ, (q : K) ∈ O) (c : k) : algebraMap k K c ∈ O := by
  letI : Algebra ℚ O := ((algebraMap ℚ K).codRestrict O h).toAlgebra
  haveI : IsScalarTower ℚ O K := .of_algebraMap_eq fun _ => rfl
  have i : IsIntegral ℚ (algebraMap k K c) := (a.isAlgebraic c).isIntegral.map_of_comp_eq (RingHom.id ℚ) (algebraMap k K)
    (Subsingleton.elim _ _)
  obtain ⟨y, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (i.tower_top (A := O))
  exact e ▸ y.2

theorem w077719 [CharZero k] [CharZero K] [Algebra k K] {y : σ → K} (h : AlgebraicIndependent k y) : AlgebraicIndependent ℚ y :=
  h.restrictScalars (algebraMap ℚ k).injective

theorem v469795 [Algebra k K] [Fintype σ] (c : σ → K) : ∃ (τ : Type) (_ : Fintype τ) (y : τ → K), Fintype.card τ ≤ Fintype.card σ ∧
    AlgebraicIndependent k y ∧ Set.range y ⊆ Set.range c ∧ ∀ l, IsAlgebraic (IntermediateField.adjoin k (Set.range y)) (c l) := by
  classical
  obtain ⟨B, hB⟩ := (AlgebraicIndependent.matroid k K).exists_isBasis (Set.range c) (by simp)
  rw [AlgebraicIndependent.matroid_isBasis_iff] at hB
  obtain ⟨hi, hBs, halg⟩ := hB
  let := ((Set.finite_range c).subset hBs).fintype
  refine ⟨B, this, (↑), (Set.card_le_card hBs).trans (Fintype.card_range_le c), hi, by rwa [Subtype.range_coe], fun l => ?_⟩
  rw [Subtype.range_coe, IntermediateField.isAlgebraic_adjoin_iff]
  exact halg _ ⟨l, rfl⟩

theorem w034423 {G : ℕ} (h : 1 ≤ G) (j : σ) : (X j : MvPolynomial σ ℤ).totalDegree ≤ G ∧
    ∑ a ∈ (X j : MvPolynomial σ ℤ).support, ((X j : MvPolynomial σ ℤ).coeff a).natAbs ≤ 2 ^ G :=
  ⟨(totalDegree_X j).le.trans h, by rw [support_X]; simpa using Nat.one_le_two_pow⟩

end w756626.K.w286255
