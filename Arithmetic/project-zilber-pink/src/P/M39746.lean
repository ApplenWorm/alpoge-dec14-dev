import P.M76195
import P.M02070

namespace w277889

open Complex MvPolynomial

private theorem w693633 (b n : ℕ) :
    (n + 1) * (b * (2 * (b * b + b * b) * (n + 1)) ^ 3 ^ n) ≤ (2 * b * (n + 1 + 1)) ^ 3 ^ (n + 1) := by
  rw [pow_succ' 3, pow_mul, ← mul_assoc]
  refine (Nat.mul_le_mul_right _ (Nat.le_self_pow (n := 3 ^ n) (by positivity) _)).trans ?_
  rw [← mul_pow]
  refine Nat.pow_le_pow_left ?_ _
  calc (n + 1) * b * (2 * (b * b + b * b) * (n + 1)) = b ^ 3 * (4 * (n + 1) ^ 2) := by ring
    _ ≤ b ^ 3 * (8 * (n + 1 + 1) ^ 3) := Nat.mul_le_mul_left _ (by nlinarith [Nat.zero_le (n ^ 3)])
    _ = _ := by ring

theorem w678006 {ρ υ : Type} (s : Finset υ) {b : ℕ} (hb : 0 < b) {A : ρ → υ → ℂ}
    (hA : ∀ r, ∀ u ∈ s, w624957 b (A r u)) {q : υ → ℂ} (hq : ∀ r, ∑ u ∈ s, A r u * q u = 0) {o : υ} (ho : o ∈ s)
    (w713276 : q o ≠ 0) : ∃ c : υ → ℂ, (∀ r, ∑ u ∈ s, A r u * c u = 0) ∧ c o ≠ 0 ∧
      ∀ u, w624957 ((2 * b * (s.card + 1)) ^ 3 ^ s.card) (c u) := by
  classical
  induction hn : s.card generalizing s b A with
  | zero => simp [Finset.card_eq_zero.1 hn] at ho
  | succ n ih =>
    by_cases hp : ∀ r, ∀ u ∈ s, u ≠ o → A r u = 0
    · refine ⟨fun u => if u = o then 1 else 0, fun r => ?_, by simp, fun u => ?_⟩
      · have h := hq r
        rw [Finset.sum_eq_single_of_mem o ho fun u hu k => by rw [hp r u hu k, zero_mul]] at h ⊢
        rw [(mul_eq_zero.1 h).resolve_right w713276, zero_mul]
      · beta_reduce
        split_ifs
        exacts [(w624957.w251297 IsOfFinOrder.one).mono (Nat.one_le_pow _ _ (by positivity)), .v665726]
    push Not at hp
    obtain ⟨r₀, u₀, w407711, w074567, hp⟩ := hp
    have hc : (s.erase u₀).card = n := by rw [Finset.card_erase_of_mem w407711, hn, Nat.add_sub_cancel]
    have key (x : υ → ℂ) (r) : ∑ u ∈ s.erase u₀, (A r₀ u₀ * A r u + -(A r u₀ * A r₀ u)) * x u =
        A r₀ u₀ * ∑ u ∈ s.erase u₀, A r u * x u - A r u₀ * ∑ u ∈ s.erase u₀, A r₀ u * x u := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u _ => by ring
    obtain ⟨c, hc₁, hc₂, hc₃⟩ := ih (s.erase u₀) (b := b * b + b * b) (by positivity)
      (A := fun r u => A r₀ u₀ * A r u + -(A r u₀ * A r₀ u))
      (fun r u hu => ((hA r₀ u₀ w407711).mul (hA r u (Finset.mem_of_mem_erase hu))).add
        ((hA r u₀ w407711).mul (hA r₀ u (Finset.mem_of_mem_erase hu))).v480196)
      (fun r => by
        have h₁ := hq r
        have h₂ := hq r₀
        rw [← Finset.add_sum_erase _ _ w407711] at h₁ h₂
        rw [key]
        linear_combination A r₀ u₀ * h₁ - A r u₀ * h₂)
      (Finset.mem_erase.2 ⟨w074567.symm, ho⟩) hc
    refine ⟨fun u => if u = u₀ then -∑ v ∈ s.erase u₀, A r₀ v * c v else A r₀ u₀ * c u, fun r => ?_,
      by simp [w074567.symm, hp, hc₂], fun u => ?_⟩
    · have h := hc₁ r
      rw [key, Finset.mul_sum] at h
      rw [← Finset.add_sum_erase _ _ w407711, ← h, sub_eq_neg_add]
      refine congrArg₂ _ (by simp) (Finset.sum_congr rfl fun u hu => ?_)
      simp only [Finset.ne_of_mem_erase hu, ite_false, mul_left_comm]
    · refine w624957.mono ?_ (w693633 b n)
      beta_reduce
      split_ifs
      · refine (w624957.v078602 fun v w573381 => (hA r₀ v (Finset.mem_of_mem_erase w573381)).mul (hc₃ v)).v480196.mono ?_
        rw [hc]
        exact Nat.mul_le_mul_right _ n.le_succ
      · exact ((hA r₀ u₀ w407711).mul (hc₃ u)).mono (Nat.le_mul_of_pos_left _ n.succ_pos)

private theorem w819964 {τ : Type} {P : MvPolynomial τ ℂ} {n : ℕ} (hP : P.IsHomogeneous n)
    {d : τ →₀ ℕ} (hd : d ∈ P.support) : d.degree = n := by
  rw [Finsupp.degree_eq_weight_one]
  exact hP (mem_support_iff.1 hd)

theorem w797177 {τ : Type} [Fintype τ] {B : ℕ} (hτ : Fintype.card τ ≤ B + 1) {P : MvPolynomial τ ℂ}
    (hP : P.IsHomogeneous (w742928 B)) : P.support.card ≤ w035161 B := by
  classical
  refine (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ : τ => Finset.range (w742928 B + 1))
    (fun (d : τ →₀ ℕ) i => d i) (fun d hd => ?_) fun _ _ _ _ k => Finsupp.ext (congrFun k)).trans ?_
  · refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le ?_))
    exact (w819964 hP hd).symm ▸ Finsupp.le_degree i d
  · rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ]
    exact Nat.pow_le_pow_right (Nat.succ_pos _) hτ

private theorem w155553 {σ τ : Type} (a : τ → MvPowerSeries σ ℂ) (s : Finset (τ →₀ ℕ)) (c : (τ →₀ ℕ) → ℂ)
    (d : σ →₀ ℕ) : MvPowerSeries.coeff d (aeval a (∑ u ∈ s, monomial u (c u))) =
      ∑ u ∈ s, MvPowerSeries.coeff d (aeval a (monomial u (1 : ℂ))) * c u := by
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← mul_one (c u), ← smul_eq_mul, ← smul_monomial, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]

theorem System.w140375 {σ ι S τ : Type} [Fintype σ] [Fintype ι] [Fintype S] [Fintype τ] {B : ℕ}
    (X : System σ ι S B) (w713276 : X.v439092.Nonempty) (y : τ → ι) (hτ : Fintype.card τ ≤ B + 1) {P : MvPolynomial τ ℂ}
    (hP : P.IsHomogeneous (w742928 B)) (h : ∀ p ∈ X.v439092, eval (fun o => p (y o)) P = 0) {e : τ →₀ ℕ}
    (he : P.coeff e ≠ 0) : ∃ Q : MvPolynomial τ ℂ, Q.IsHomogeneous (w742928 B) ∧ Q.coeff e ≠ 0 ∧
      (∀ d, w624957 (w410792 B) (Q.coeff d)) ∧ ∀ p ∈ X.v439092, eval (fun o => p (y o)) Q = 0 := by
  classical
  obtain ⟨c, hc₁, hc₂, hc₃⟩ := w678006 (ρ := S × {d : σ →₀ ℕ // d.degree ≤ B ^ 2 * w742928 B})
    P.support (b := (B ^ 2 * w742928 B + 2) ^ (2 * B * w742928 B)) (by positivity)
    (A := fun r u => MvPowerSeries.coeff r.2.1 (aeval (X.w930249 r.1 ∘ y) (monomial u (1 : ℂ))))
    (fun r u hu => (w572801 (fun o => X.w055961 r.1 (y o)) u r.2.1).mono (by
      rw [w819964 hP hu]
      refine (Nat.pow_le_pow_left (Nat.add_le_add_right r.2.2 2) _).trans (Nat.pow_le_pow_right (by omega) ?_)
      rw [mul_comm]
      exact Nat.mul_le_mul_right _ (by have := X.w455934; omega)))
    (q := P.coeff) (fun r => by
      rw [← w155553, ← P.as_sum, ← aeval_rename,
        X.v754373 w713276 fun p hp => (eval_rename y p P).trans (h p hp), map_zero])
    (mem_support_iff.2 he) he
  have hQ : (∑ u ∈ P.support, monomial u (c u)).IsHomogeneous (w742928 B) :=
    .sum _ _ _ fun u hu => isHomogeneous_monomial _ (w819964 hP hu)
  have w734129 (d) : (∑ u ∈ P.support, monomial u (c u)).coeff d = if d ∈ P.support then c d else 0 := by
    simp [coeff_monomial]
  refine ⟨_, hQ, by rwa [w734129, ite_eq_left (mem_support_iff.2 he)], fun d => ?_, fun p hp => ?_⟩
  · rw [w734129]
    split_ifs
    · have hl := w797177 hτ hP
      refine (hc₃ d).mono ((Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.succ_le_succ hl)) _).trans
        (Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_right (by omega) hl)))
    · exact .v665726
  · refine (eval_rename y p _).symm.trans (X.w712243 hQ.rename_isHomogeneous (fun s d hd => ?_) p hp)
    rw [aeval_rename, w155553]
    exact hc₁ (s, ⟨d, hd⟩)

end w277889
