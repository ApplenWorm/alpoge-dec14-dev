import P.M61093

noncomputable section
namespace w403962.w180618.w683542
open w439130
open D Polynomial

variable {F : Type} [Field F]

section w644346
open Height AdmissibleAbsValues

private lemma w638719 {K : Type*} [Field K] {N : ℕ} (hN : 1 ≤ N) (b : ℕ → K) {s : K}
    (hs : s ≠ 0)
    (h : s ^ N + ∑ l ∈ Finset.range N, b l * s ^ l = 0) :
    s = -∑ l ∈ Finset.range N, b l / s ^ (N - 1 - l) := by
  have hp : s ^ (N - 1) ≠ 0 := pow_ne_zero _ hs
  have key : (s + ∑ l ∈ Finset.range N, b l / s ^ (N - 1 - l)) * s ^ (N - 1) = 0 := by
    rw [add_mul, Finset.sum_mul, ← h]
    congr 1
    · rw [← pow_succ']
      congr 1
      omega
    · refine Finset.sum_congr rfl fun l hl => ?_
      have hl' : l < N := Finset.mem_range.mp hl
      have hsplit : s ^ (N - 1) = s ^ (N - 1 - l) * s ^ l := by
        rw [← pow_add]
        congr 1
        omega
      rw [hsplit, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hs)]
  have h0 := (mul_eq_zero.mp key).resolve_right hp
  linear_combination h0

private lemma w388125 {K : Type*} [Field K] (v : AbsoluteValue K ℝ) {N : ℕ} (hN : 1 ≤ N)
    (b : ℕ → K)
    {s : K} (h : s ^ N + ∑ l ∈ Finset.range N, b l * s ^ l = 0) {c : ℝ} (hc : 1 ≤ c)
    (hsum : ∀ x : ℕ → K,
      max (v (∑ l ∈ Finset.range N, x l)) 1 ≤ c * ∏ l ∈ Finset.range N, max (v (x l)) 1) :
    max (v s) 1 ≤ c * ∏ l ∈ Finset.range N, max (v (b l)) 1 := by
  have h1 : 1 ≤ ∏ l ∈ Finset.range N, max (v (b l)) 1 :=
      Finset.one_le_prod₀ fun _ _ => le_max_right _ _
  rcases le_or_gt (v s) 1 with hs1 | hs1
  · rw [max_eq_right hs1]
    nlinarith
  have hs : s ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hs1
    linarith
  have w573381 : v s = v (∑ l ∈ Finset.range N, b l / s ^ (N - 1 - l)) := by
    conv_lhs => rw [w638719 hN b hs h]
    exact map_neg_eq_map v _
  rw [w573381]
  refine (hsum _).trans (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
    (fun _ _ => zero_le_one.trans (le_max_right _ _)) fun l _ => ?_) (zero_le_one.trans hc))
  refine max_le_max ?_ le_rfl
  rw [map_div₀, map_pow]
  exact div_le_self (v.nonneg _) (one_le_pow₀ hs1.le)

open Finset Multiset in
private lemma w867356 {K : Type*} [Field K] [AdmissibleAbsValues K] {N : ℕ} (hN : 1 ≤ N)
    (b : ℕ → K)
    {s : K} (h : s ^ N + ∑ l ∈ Finset.range N, b l * s ^ l = 0) :
    mulHeight₁ s ≤ (N : ℝ) ^ totalWeight K * ∏ l ∈ Finset.range N, mulHeight₁ (b l) := by
  have w713276 : (Finset.range N).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  have hc : (1 : ℝ) ≤ N := by exact_mod_cast hN
  simp only [mulHeight₁_eq, totalWeight]
  rw [prod_mul_distrib, ← prod_replicate, ← map_const, ← finprod_prod_comm _ _ (by fun_prop),
    ← prod_map_prod, ← mul_assoc, ← prod_map_mul]
  simp only [Function.const_apply]
  gcongr
  · exact finprod_nonneg fun _ ↦ by positivity
  · exact prod_map_nonneg fun _ h ↦ by positivity
  · exact prod_map_le_prod_map₀ _ _ (fun _ _ ↦ by positivity) fun v _ ↦
      w388125 v hN b h hc fun x => by
        have := Finset.max_abv_sum_one_le v w713276 x
        rwa [Finset.card_range] at this
  · exact finprod_le_finprod₀ (by fun_prop) (fun _ ↦ by grind) (by fun_prop) <| fun v ↦ by
      have := w388125 v.val hN b h le_rfl fun x => by
        rw [one_mul]
        exact Finset.max_abv_sum_one_le_of_isNonarchimedean (isNonarchimedean _ v.prop) _ x
      rwa [one_mul] at this

end w644346

section Helpers
variable [NumberField F]
open NumberField Height

private lemma w051990 (x : F) : 0 ≤ w351061.ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma w586136 (x y : F) : w351061.ht (x * y) ≤ w351061.ht x + w351061.ht y := by
  unfold w351061.ht
  rw [← add_div]
  exact div_le_div_of_nonneg_right (logHeight₁_mul_le x y) (Nat.cast_nonneg _)

private lemma w593230 (x : F) (n : ℕ) : w351061.ht (x ^ n) = n * w351061.ht x := by
  unfold w351061.ht
  rw [logHeight₁_pow, mul_div_assoc]

private lemma w536190 {α : Type*} (s : Finset α) (x : α → F) :
    w351061.ht (∑ a ∈ s, x a) ≤ Real.log s.card + ∑ a ∈ s, w351061.ht (x a) := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have w731930 : ((totalWeight F : ℕ) : ℝ) = Module.finrank ℚ F := by
    exact_mod_cast totalWeight_eq_finrank F
  have h := logHeight₁_sum_le s x
  rw [w731930] at h
  unfold w351061.ht
  rw [← Finset.sum_div, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith

private lemma w180134 (n : ℕ) : Real.log n ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n by exact_mod_cast hn)
    linarith

private lemma w106035 {N : ℕ} (hN : 1 ≤ N) (b : ℕ → F) {s : F}
    (h : s ^ N + ∑ l ∈ Finset.range N, b l * s ^ l = 0) :
    w351061.ht s ≤ Real.log N + ∑ l ∈ Finset.range N, w351061.ht (b l) := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have w731930 : ((totalWeight F : ℕ) : ℝ) = Module.finrank ℚ F := by
    exact_mod_cast totalWeight_eq_finrank F
  have hm := w867356 hN b h
  have w128625 : (0 : ℝ) < N := by exact_mod_cast hN
  have hpos : 0 < (N : ℝ) ^ totalWeight F := pow_pos w128625 _
  have w728137 : 0 < ∏ l ∈ Finset.range N, mulHeight₁ (b l) :=
      Finset.prod_pos fun l _ => mulHeight₁_pos _
  have hl : logHeight₁ s ≤ (totalWeight F : ℝ) * Real.log N + ∑ l ∈ Finset.range N,
      logHeight₁ (b l) := by
    simp only [logHeight₁_eq_log_mulHeight₁]
    rw [← Real.log_pow, ← Real.log_prod (fun l _ => (mulHeight₁_pos _).ne'),
      ← Real.log_mul hpos.ne' w728137.ne']
    exact Real.log_le_log (mulHeight₁_pos _) hm
  rw [w731930] at hl
  unfold w351061.ht
  rw [← Finset.sum_div, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith [mul_comm (Real.log N) (Module.finrank ℚ F : ℝ)]

private lemma w214668 (P : w387038 F) : 0 ≤ v088786 P :=
  Finset.sum_nonneg fun _ _ => w051990 _

private lemma w574052 {n N : ℕ} {P : w387038 F} (hom : P.IsHomogeneous n) (hn : n ≤ N) (t : F) :
    w351061.ht (MvPolynomial.eval ![1, t] P) ≤
        ((N : ℝ) + 1) + v088786 P + ((N : ℝ) + 1) * N * w351061.ht t := by
  classical
  have hsum : ∀ m ∈ P.support, m 0 + m 1 = n := fun m hm => by
    have := hom.degree_eq_sum_deg_support hm
    rw [← Finsupp.degree_apply, Finsupp.degree_eq_sum, Fin.sum_univ_two] at this
    exact this.symm
  have hcard : P.support.card ≤ N + 1 := by
    calc P.support.card ≤ (Finset.range (N + 1)).card :=
          Finset.card_le_card_of_injOn (fun m => m 1)
            (fun m hm => Finset.mem_coe.2 (Finset.mem_range.2
                (by have := hsum m hm; dsimp only; omega)))
            (fun m hm m' hm' he => by
              have h1 := hsum m hm
              have h2 := hsum m' hm'
              have w681963 : m 1 = m' 1 := he
              exact Finsupp.ext (Fin.forall_fin_two.2 ⟨by omega, w681963⟩))
      _ = N + 1 := Finset.card_range _
  have he : MvPolynomial.eval ![1, t] P = ∑ m ∈ P.support, P.coeff m * t ^ m 1 := by
    rw [MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [Fin.prod_univ_two]
  have w846707 := w051990 t
  have w220495 : ∀ m ∈ P.support,
      w351061.ht (P.coeff m * t ^ m 1) ≤ w351061.ht (P.coeff m) + N * w351061.ht t := fun m hm => by
    refine (w586136 _ _).trans ?_
    rw [w593230]
    have hm1 : m 1 ≤ N := by
      have := hsum m hm
      omega
    have : (m 1 : ℝ) ≤ N := by exact_mod_cast hm1
    nlinarith
  rw [he]
  refine (w536190 P.support _).trans ?_
  have hc : (P.support.card : ℝ) ≤ N + 1 := by exact_mod_cast hcard
  have w744165 : 0 ≤ (N : ℝ) * w351061.ht t := mul_nonneg (Nat.cast_nonneg _) w846707
  calc Real.log P.support.card + ∑ m ∈ P.support, w351061.ht (P.coeff m * t ^ m 1)
      ≤ P.support.card + ∑ m ∈ P.support, (w351061.ht (P.coeff m) + N * w351061.ht t) :=
        add_le_add (w180134 _) (Finset.sum_le_sum w220495)
    _ = P.support.card + v088786 P + P.support.card * (N * w351061.ht t) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        simp only [v088786]
        ring
    _ ≤ ((N : ℝ) + 1) + v088786 P + ((N : ℝ) + 1) * N * w351061.ht t := by
        nlinarith

end Helpers

theorem w560716 [NumberField F] {N : ℕ} {G : (w387038 F)[X]} (hF : w042895 1 N G) {s t : F}
    (h : v080867 G 1 s t = 0) :
    w351061.ht s ≤ v152075 G + (N + 1) ^ 3 * w351061.ht t + (N + 1) ^ 2 := by
  classical
  have hc : G.coeff N = 1 := by
    have := hF.monic.coeff_natDegree
    rwa [hF.deg] at this
  have w432456 : s ^ N + ∑ l ∈ Finset.range N, MvPolynomial.eval ![1, t] (G.coeff l) * s ^ l = 0 := by
    have h' := h
    simp only [v080867] at h'
    rw [Polynomial.eval₂_eq_sum_range, hF.deg, Finset.sum_range_succ, hc, map_one, one_mul] at h'
    rw [add_comm]
    exact h'
  have hN : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      simp at w432456
    · exact h0
  have h1 := w106035 hN (fun l => MvPolynomial.eval ![1, t] (G.coeff l)) w432456
  have w639332 : ∀ l ∈ Finset.range N, w351061.ht (MvPolynomial.eval ![1, t] (G.coeff l)) ≤
      ((N : ℝ) + 1) + v088786 (G.coeff l) + ((N : ℝ) + 1) * N * w351061.ht t := fun l hl =>
    w574052 (hF.hom l (Finset.mem_range.1 hl).le) (by omega) t
  have w662413 := Finset.sum_le_sum w639332
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      Finset.card_range,
    nsmul_eq_mul, nsmul_eq_mul] at w662413
  have w465089 : ∑ l ∈ Finset.range N, v088786 (G.coeff l) ≤ v152075 G := by
    have w494584 : ∑ l ∈ (Finset.range N).filter (· ∈ G.support), v088786 (G.coeff l) =
        ∑ l ∈ Finset.range N, v088786 (G.coeff l) :=
      Finset.sum_filter_of_ne fun l _ w713276 => by
        by_contra hl
        rw [Polynomial.notMem_support_iff.1 hl] at w713276
        exact w713276 (by simp [v088786])
    rw [← w494584]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun l hl => (Finset.mem_filter.1 hl).2)
      fun l _ _ => w214668 _
  have w587115 := w180134 N
  have w846707 := w051990 t
  have w271105 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have w570746 : (N : ℝ) * (((N : ℝ) + 1) * N * w351061.ht t) ≤ ((N : ℝ) + 1) ^ 3 * w351061.ht t := by
    have hk : (N : ℝ) * (((N : ℝ) + 1) * N) ≤ ((N : ℝ) + 1) ^ 3 := by nlinarith
    have := mul_le_mul_of_nonneg_right hk w846707
    linarith
  have hconst : Real.log N + (N : ℝ) * ((N : ℝ) + 1) ≤ ((N : ℝ) + 1) ^ 2 := by nlinarith
  linarith

end w403962.w180618.w683542
