module
public import P.M15303
public import P.M75296
public import P.M42706
public import P.M77049
public import P.M53020
public import P.M00611

@[expose] public section

noncomputable section
namespace w387988.w530595
open NumberField Height Real Module Polynomial IsDedekindDomain w439130.V.w618655 w439130.w642147 w439130.w203918
  w387988.w897473

namespace w460496

section w687158
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

theorem w959304 {c : F} (h : w698702 v c = 0) : v.valuation F c ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  have h0 : v.valuation F c ≠ 0 := (Valuation.ne_zero_iff _).2 hc
  have hl : WithZero.log (v.valuation F c) = 0 := by simp only [w698702] at h; omega
  rw [← WithZero.exp_log h0, hl, WithZero.exp_zero]

theorem w590082 {c : F} (hc : c ≠ 0) (h : w698702 v c = 0) : v.valuation F c = 1 := by
  have h0 : v.valuation F c ≠ 0 := (Valuation.ne_zero_iff _).2 hc
  have hl : WithZero.log (v.valuation F c) = 0 := by simp only [w698702] at h; omega
  rw [← WithZero.exp_log h0, hl, WithZero.exp_zero]

theorem w932325 {c : F} (h : v.valuation F c = 1) : w698702 v c = 0 := by
  simp [w698702, h]

theorem w315608 {c : F} (hc : c ≠ 0) (h : v.valuation F c < 1) : 0 < w698702 v c := by
  have h0 : v.valuation F c ≠ 0 := (Valuation.ne_zero_iff _).2 hc
  rw [← WithZero.exp_log h0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h
  simp only [w698702]; omega

theorem w433317 (m : ℤ) : v.valuation F (m : F) ≤ 1 := by
  simpa using v.valuation_le_one (K := F) (m : 𝓞 F)

theorem w296117 {q : F[X]} (hq : ∀ i, v.valuation F (q.coeff i) ≤ 1) {s : F}
    (hs : v.valuation F s ≤ 1) : v.valuation F (q.eval s) ≤ 1 := by
  rw [eval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul, map_pow]
  exact mul_le_one' (hq i) (pow_le_one' hs i)

theorem w409539 {q : F[X]} (hq : ∀ i, v.valuation F (q.coeff i) ≤ 1) {s a : F}
    (hs : v.valuation F s ≤ 1) (ha : v.valuation F a ≤ 1) :
    v.valuation F (q.eval s - q.eval a) ≤ v.valuation F (s - a) := by
  rw [eval_eq_sum_range, eval_eq_sum_range, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [← mul_sub, ← geom_sum₂_mul, map_mul, map_mul]
  have hg : v.valuation F (∑ j ∈ Finset.range i, s ^ j * a ^ (i - 1 - j)) ≤ 1 :=
    Valuation.map_sum_le _ fun j _ => by
      rw [map_mul, map_pow, map_pow]
      exact mul_le_one' (pow_le_one' hs j) (pow_le_one' ha _)
  simpa using mul_le_mul' (hq i) (mul_le_mul' hg (le_refl (v.valuation F (s - a))))

theorem w649966 {q : F[X]} (hq : ∀ i, v.valuation F (q.coeff i) ≤ 1) {s a w : F} (m : ℤ)
    (hs : v.valuation F s ≤ 1) (ha : v.valuation F a ≤ 1) (hw : v.valuation F w ≤ 1)
    (hqa : v.valuation F (q.eval a) = 1) (heq : m * (s - a) * w = q.eval s) :
    v.valuation F (s - a) = 1 := by
  have hsa : v.valuation F (s - a) ≤ 1 := (Valuation.map_sub _ _ _).trans (max_le hs ha)
  refine le_antisymm hsa (not_lt.1 fun hlt => ?_)
  have h1 : v.valuation F (q.eval s - q.eval a) < 1 := (w409539 v hq hs ha).trans_lt hlt
  have h2 : v.valuation F (q.eval s) = 1 := by
    have := Valuation.map_add_eq_of_lt_left (v.valuation F) (x := q.eval a) (y := q.eval s - q.eval a)
      (by rw [hqa]; exact h1)
    rwa [add_sub_cancel, hqa] at this
  have h3 : v.valuation F (m * (s - a) * w) < 1 := by
    rw [map_mul, map_mul]
    calc _ ≤ 1 * v.valuation F (s - a) * 1 :=
          mul_le_mul' (mul_le_mul' (w433317 v m) le_rfl) hw
      _ < 1 := by simpa using hlt
  rw [heq, h2] at h3
  exact lt_irrefl _ h3

theorem w898437 {p r : F[X]} {α β s : F} (m : ℤ)
    (hp : ∀ i, v.valuation F (p.coeff i) ≤ 1) (hr : ∀ i, v.valuation F (r.coeff i) ≤ 1)
    (hα : v.valuation F α ≤ 1) (hβ : v.valuation F β ≤ 1) (hαβ : v.valuation F (α - β) = 1)
    (hpα : v.valuation F (p.eval α) = 1) (w298629 : v.valuation F (p.eval β) = 1)
    (hsα : s ≠ α) (w168988 : s ≠ β) (heq : m * (s - α) * (s - β) * r.eval s = p.eval s)
    (w562577 : w698702 v ((s - α) / (s - β)) ≠ 0 ∨ w698702 v ((s - α) / (s - β) - 1) ≠ 0) :
    0 < w698702 v (((s - α) / (s - β) - 1) / ((s - α) / (s - β))) := by
  have hsa : s - α ≠ 0 := sub_ne_zero.2 hsα
  have w718680 : s - β ≠ 0 := sub_ne_zero.2 w168988
  have e1 : (s - α) / (s - β) - 1 = (β - α) / (s - β) := by field_simp; ring
  have e2 : ((s - α) / (s - β) - 1) / ((s - α) / (s - β)) = (β - α) / (s - α) := by
    rw [e1]; field_simp
  have hba : v.valuation F (β - α) = 1 := by rw [← neg_sub, Valuation.map_neg, hαβ]
  have w723904 : β - α ≠ 0 := fun h => by rw [h, map_zero] at hba; exact zero_ne_one hba
  rcases le_or_gt (v.valuation F s) 1 with hs | hs
  · have hrs := w296117 v hr hs
    have w898209 : v.valuation F (s - β) ≤ 1 := (Valuation.map_sub _ _ _).trans (max_le hs hβ)
    have w583986 : v.valuation F (s - α) ≤ 1 := (Valuation.map_sub _ _ _).trans (max_le hs hα)
    have w350689 := w649966 v hp (w := (s - β) * r.eval s) m hs hα
      (by rw [map_mul]; exact mul_le_one' w898209 hrs) hpα (by rw [← heq]; ring)
    have hb1 := w649966 v hp (w := (s - α) * r.eval s) m hs hβ
      (by rw [map_mul]; exact mul_le_one' w583986 hrs) w298629 (by rw [← heq]; ring)
    exfalso
    rcases w562577 with h | h
    · exact h (w932325 v (by rw [map_div₀, w350689, hb1, div_one]))
    · exact h (w932325 v (by rw [e1, map_div₀, hba, hb1, div_one]))
  · rw [e2]
    refine w315608 v (div_ne_zero w723904 hsa) ?_
    have : v.valuation F (s - α) = v.valuation F s := Valuation.map_sub_eq_of_lt_left _ (hα.trans_lt hs)
    rw [map_div₀, hba, this, one_div]
    exact inv_lt_one_of_one_lt₀ hs

end w687158

section w075803
variable {F : Type} [Field F] [NumberField F]

theorem w160270 {m : ℤ} {J : ℝ} (w513829 : 0 ≤ J) (hm : |(m : ℝ)| ≤ exp J) :
    logHeight₁ (m : F) ≤ finrank ℚ F * J := by
  have h1 : logHeight₁ (m : F) ≤ finrank ℚ F * log m.natAbs := by
    have h := logHeight₁_sum_le (K := F) (Finset.range m.natAbs) (fun _ => (1 : F))
    rcases Int.natAbs_eq m with h' | h' <;> rw [h'] <;> simpa [totalWeight_eq_finrank] using h
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rcases Nat.eq_zero_or_pos m.natAbs with h0 | h0
  · rw [h0, Nat.cast_zero, log_zero]; exact w513829
  · calc log m.natAbs ≤ log (exp J) :=
          log_le_log (by exact_mod_cast h0) (by rw [Nat.cast_natAbs, Int.cast_abs]; exact hm)
      _ = J := log_exp J

theorem w974875 {q : F[X]} {n : ℕ} (hq : q.natDegree ≤ n) {a b : ℝ}
    (hc : ∀ i, logHeight₁ (q.coeff i) ≤ a) {x : F} (hx : logHeight₁ x ≤ b) :
    logHeight₁ (q.eval x) ≤ finrank ℚ F * log (n + 1) + (n + 1) * (a + n * b) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hq)]
  refine (logHeight₁_sum_le _ _).trans ?_
  rw [totalWeight_eq_finrank, Finset.card_range]
  push_cast
  gcongr
  calc ∑ i ∈ Finset.range (n + 1), logHeight₁ (q.coeff i * x ^ i)
      ≤ ∑ _i ∈ Finset.range (n + 1), (a + n * b) := Finset.sum_le_sum fun i hi => by
        refine (logHeight₁_mul_le _ _).trans ?_
        rw [logHeight₁_pow]
        have hi' : (i : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have h0 := zero_le_logHeight₁ x
        have hb : 0 ≤ b := h0.trans hx
        nlinarith [hc i]
    _ = (n + 1) * (a + n * b) := by simp; ring

theorem w090133 {N J d Q a u : ℝ} (hN : 0 ≤ N) (w513829 : 1 ≤ J) (hl : d * log (N + 1) ≤ N * N)
    (w667311 : d * log 2 ≤ N) (hQ : Q ≤ d * log (N + 1) + (N + 1) * (J + N * (N * J)))
    (hA : a ≤ d * log (N + 1) + (N + 1) * (Q + N * (N * J))) (hu : u ≤ 2 * (d * log 2 + (a + Q) + J)) :
    u ≤ 32 * (N + 1) ^ 4 * J := by
  set M := N + 1 with w357003
  have hM : 1 ≤ M := by linarith
  have w632629 : 0 ≤ J := by linarith
  have m1 : M ≤ M ^ 2 := by nlinarith
  have w066881 : M ^ 2 ≤ M ^ 3 := by nlinarith
  have w894543 : M ^ 3 ≤ M ^ 4 := by nlinarith
  have w630743 : M * J ≤ M ^ 2 * J := mul_le_mul_of_nonneg_right m1 w632629
  have w367541 : M ^ 2 * J ≤ M ^ 3 * J := mul_le_mul_of_nonneg_right w066881 w632629
  have w030712 : M ^ 3 * J ≤ M ^ 4 * J := mul_le_mul_of_nonneg_right w894543 w632629
  have w271445 : J ≤ M * J := by nlinarith
  have n1 : N ≤ M * J := by nlinarith
  have w570428 : N * N ≤ M ^ 2 * J := by nlinarith
  have w074350 : N * (N * J) ≤ M ^ 2 * J := by nlinarith
  have w087246 : Q ≤ 3 * (M ^ 3 * J) := by
    have : M * (J + N * (N * J)) ≤ M * (M * J + M ^ 2 * J) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  have a1 : a ≤ 5 * (M ^ 4 * J) := by
    have : M * (Q + N * (N * J)) ≤ M * (3 * (M ^ 3 * J) + M ^ 2 * J) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  nlinarith

theorem w139188 {n d : ℕ} {J : ℝ} (w513829 : 1 ≤ J) (hF : finrank ℚ F ≤ n) (hdn : d ≤ n)
    {A : F[X][X]} {B : F[X]} (hAB : w868847 (fun c => logHeight₁ c ≤ J) d n A B) {α β x y : F}
    (hα : logHeight₁ α ≤ J) (hβ : logHeight₁ β ≤ J) (hx : logHeight₁ x ≤ n * J) (hy : logHeight₁ y ≤ n * J) :
    logHeight₁ ((A.evalEval x y / B.eval x - α) / (A.evalEval x y / B.eval x - β)) ≤
      32 * (n + 1) ^ 4 * J := by
  obtain ⟨w057948, w539986, -, w259668, hS, hSB⟩ := hAB
  have hd : (finrank ℚ F : ℝ) ≤ n := by exact_mod_cast hF
  have hN : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have w463900 : log ((n : ℝ) + 1) ≤ n := by linarith [log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n + 1)]
  have w823810 : 0 ≤ log ((n : ℝ) + 1) := log_nonneg (by linarith)
  have hl : (finrank ℚ F : ℝ) * log (n + 1) ≤ n * n := mul_le_mul hd w463900 w823810 hN
  have w667311 : (finrank ℚ F : ℝ) * log 2 ≤ n := by
    nlinarith [log_two_lt_d9, log_nonneg (by norm_num : (1 : ℝ) ≤ 2), Nat.cast_nonneg (α := ℝ) (finrank ℚ F)]
  set Q := (finrank ℚ F : ℝ) * log (n + 1) + (n + 1) * (J + n * (n * J)) with hQ
  have hc : ∀ i, logHeight₁ ((A.coeff i).eval x) ≤ Q := fun i => w974875 (w539986 i) (hS i) hx
  have hB : logHeight₁ (B.eval x) ≤ Q := w974875 w259668 hSB hx
  have hA : logHeight₁ (A.evalEval x y) ≤ (finrank ℚ F : ℝ) * log (n + 1) + (n + 1) * (Q + n * (n * J)) := by
    rw [← map_evalRingHom_eval]
    refine w974875 (natDegree_map_le.trans (by omega)) (fun i => ?_) hy
    rw [coeff_map, coe_evalRingHom]
    exact hc i
  set s := A.evalEval x y / B.eval x
  have hs : logHeight₁ s ≤ logHeight₁ (A.evalEval x y) + Q := by
    have h := logHeight₁_mul_le (A.evalEval x y) (B.eval x)⁻¹
    rw [logHeight₁_inv, ← div_eq_mul_inv] at h
    linarith
  have hsub : ∀ c : F, logHeight₁ c ≤ J →
      logHeight₁ (s - c) ≤ finrank ℚ F * log 2 + (logHeight₁ (A.evalEval x y) + Q) + J := fun c hc' => by
    have := logHeight₁_sub_le s c
    rw [totalWeight_eq_finrank] at this
    linarith
  have hu : logHeight₁ ((s - α) / (s - β)) ≤
      2 * (finrank ℚ F * log 2 + (logHeight₁ (A.evalEval x y) + Q) + J) := by
    have h := logHeight₁_mul_le (s - α) (s - β)⁻¹
    rw [logHeight₁_inv, ← div_eq_mul_inv] at h
    linarith [hsub α hα, hsub β hβ]
  exact w090133 hN w513829 hl w667311 le_rfl hA hu
end w075803

section Line
variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
theorem w624688 : w439130.w642147.v852754 (fun _ : Fin 1 => (1 : F)) 0 = 0 := rfl

omit [NumberField F] in
theorem w162163 : w439130.w642147.v852754 (fun _ : Fin 1 => (1 : F)) 1 = 1 := rfl

theorem w580898 : w065634 (fun _ : Fin 1 => (1 : F)) := by
  refine ⟨rfl, fun a b h => ?_⟩
  fin_cases a <;> fin_cases b <;> simp_all [w439130.w642147.v852754]

omit [NumberField F] in
theorem w520005 (x : F) : w941099 (fun _ : Fin 1 => (1 : F)) x = x * (x - 1) := by
  simp [w941099, Fin.prod_univ_two, w624688, w162163]

theorem w857585 (x : F) :
    w600003 (fun _ : Fin 1 => (1 : F)) x = {v | w698702 v x ≠ 0 ∨ w698702 v (x - 1) ≠ 0} := by
  ext v
  simp [w600003, Fin.exists_fin_two, w624688, w162163]

theorem w829701 {x : F} (h0 : x ≠ 0) (h1 : x ≠ 1) :
    w937487 (fun _ : Fin 1 => (1 : F)) x = logHeight₁ ((x - 1) / x) := by
  rw [logHeight₁_div_eq_logHeight, w937487]
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.2 h1
  have : ![x - 1, x] = (x * (x - 1)) • (fun a : Fin 2 => (x - w439130.w642147.v852754 (fun _ : Fin 1 => (1 : F)) a)⁻¹) := by
    ext a
    fin_cases a <;> simp [w624688, w162163] <;> field_simp
  rw [this, logHeight_smul_eq_logHeight _ (mul_ne_zero h0 hx1)]

theorem w714920 {y : F} (hy : y ≠ 0) {S : Set (HeightOneSpectrum (𝓞 F))}
    (hS : ∀ v ∈ S, 0 < w698702 v y) : w341241 S ≤ logHeight₁ y := by
  have hfin : {v : HeightOneSpectrum (𝓞 F) | w698702 v y ≠ 0}.Finite := w445964 F y hy
  have w430589 : S.Finite := hfin.subset fun v w573381 => (hS v w573381).ne'
  have hnn : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ w370835 v := fun v => Real.log_natCast_nonneg _
  have hsupp : Function.support (fun v : HeightOneSpectrum (𝓞 F) => max 0 (w698702 v y : ℝ) * w370835 v) ⊆
      hfin.toFinset := by
    intro v w573381
    simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
    intro h
    apply w573381
    simp [h]
  have w512847 := w173694 (w213645 w336708) w249218 F y
  rw [finsum_eq_sum_of_support_subset _ hsupp] at w512847
  rw [w341241, finsum_mem_eq_finite_toFinset_sum _ w430589]
  refine le_trans ?_ w512847
  calc ∑ v ∈ w430589.toFinset, w370835 v ≤ ∑ v ∈ w430589.toFinset, max 0 (w698702 v y : ℝ) * w370835 v :=
        Finset.sum_le_sum fun v w573381 => by
          have h1 : (1 : ℝ) ≤ w698702 v y := by exact_mod_cast hS v (by simpa using w573381)
          nlinarith [le_max_right (0 : ℝ) (w698702 v y), hnn v]
    _ ≤ ∑ v ∈ hfin.toFinset, max 0 (w698702 v y : ℝ) * w370835 v :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun v w573381 => by
            simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at w573381 ⊢
            exact (hS v w573381).ne')
          (fun v _ _ => mul_nonneg (le_max_left _ _) (hnn v))

end Line

section Data
variable {F : Type} [Field F]

def w388423 (p r : F[X]) (α β : F) (n : ℕ) : List F :=
  [α, β, α - β, p.eval α, p.eval β] ++ (List.range (n + 1)).map p.coeff ++ (List.range (n + 1)).map r.coeff

theorem w987317 (p r : F[X]) (α β : F) (n : ℕ) : (w388423 p r α β n).length = 2 * n + 7 := by
  simp [w388423]
  ring

def w366383 (p r : F[X]) (α β : F) (n m : ℕ) : Fin m → F := fun j => (w388423 p r α β n).getD j 0

theorem w491484 {p r : F[X]} {α β c : F} {n m : ℕ} (hm : 2 * n + 7 ≤ m)
    (hc : c ∈ w388423 p r α β n) : ∃ j, w366383 p r α β n m j = c := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
  have hi' : i < m := by rw [w987317] at hi; omega
  exact ⟨⟨i, hi'⟩, List.getD_eq_getElem _ _ hi⟩

theorem w729740 {p r : F[X]} {α β : F} {n m : ℕ} (j : Fin m) :
    w366383 p r α β n m j ∈ w388423 p r α β n ∨ w366383 p r α β n m j = 0 := by
  simp only [w366383]
  by_cases h : (j : ℕ) < (w388423 p r α β n).length
  · exact Or.inl (by rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h)
  · exact Or.inr (List.getD_eq_default _ _ (not_lt.1 h))

theorem w043248 {p r : F[X]} {α β : F} {n i : ℕ} (hi : i ≤ n) : p.coeff i ∈ w388423 p r α β n := by
  simp only [w388423, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inl (Or.inr ⟨i, by omega, rfl⟩)

theorem w438747 {p r : F[X]} {α β : F} {n i : ℕ} (hi : i ≤ n) : r.coeff i ∈ w388423 p r α β n := by
  simp only [w388423, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inr ⟨i, by omega, rfl⟩

theorem w716181 {α β s t : F} (hαβ : α ≠ β) (hs : s ≠ β) (ht : t ≠ β)
    (h : (s - α) / (s - β) = (t - α) / (t - β)) : s = t := by
  rw [div_eq_div_iff (sub_ne_zero.2 hs) (sub_ne_zero.2 ht)] at h
  have h' : (α - β) * (s - t) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h' with h1 | h1
  · exact absurd (sub_eq_zero.1 h1) hαβ
  · exact sub_eq_zero.1 h1

end Data

theorem w014367 {G G' : ℕ → ℕ} (hG : Lift G G') (n : ℕ) :
    n * n + 16 * n ^ 3 * G (32 * (n + 1) ^ 4 * (n + 1)) ≤ G' n := by
  have h := hG.1
  have a2 : n + 2 ≤ G^[2] n := h.w877084 2 n
  have w475049 : 1000 ≤ G^[2] n := h.w397981 n
  have w042049 : (n + 1) ^ 4 ≤ G^[3] n := h.v049081 (by omega : n + 1 ≤ G^[2] n) (by omega : 4 ≤ G^[2] n)
  have w258653 : 32 * (n + 1) ^ 4 ≤ G^[4] n :=
    h.v904578 (h.up (by omega : 32 ≤ G^[2] n) (by norm_num : 2 ≤ 3)) w042049
  have w743280 : 32 * (n + 1) ^ 4 * (n + 1) ≤ G^[5] n :=
    h.v904578 w258653 (h.up (by omega : n + 1 ≤ G^[2] n) (by norm_num : 2 ≤ 4))
  have w393090 : G (32 * (n + 1) ^ 4 * (n + 1)) ≤ G^[6] n := h.v073861 w743280
  have w915672 : n ^ 3 ≤ G^[3] n := h.v049081 (by omega : n ≤ G^[2] n) (by omega : 3 ≤ G^[2] n)
  have w905775 : 16 * n ^ 3 ≤ G^[4] n := h.v904578 (h.up (by omega : 16 ≤ G^[2] n) (by norm_num : 2 ≤ 3)) w915672
  have w548892 : 16 * n ^ 3 * G (32 * (n + 1) ^ 4 * (n + 1)) ≤ G^[7] n :=
    h.v904578 (h.up w905775 (by norm_num : 4 ≤ 6)) w393090
  have w624511 : n * n ≤ G^[3] n := h.v904578 (by omega : n ≤ G^[2] n) (by omega : n ≤ G^[2] n)
  exact hG.le (h.v707039 (h.up w624511 (by norm_num : 3 ≤ 7)) w548892) (by norm_num)

theorem w179264 {F : Type} [Field F] [NumberField F] {n : ℕ} {J : ℝ} (w513829 : 1 ≤ J)
    (hF : finrank ℚ F ≤ n) {p r : F[X]} {α β : F} (hpd : p.natDegree ≤ n) (hp : ∀ i, logHeight₁ (p.coeff i) ≤ J)
    (hr : ∀ i, logHeight₁ (r.coeff i) ≤ J) (hα : logHeight₁ α ≤ J) (hβ : logHeight₁ β ≤ J) :
    ∀ c ∈ w388423 p r α β n, logHeight₁ c ≤ 32 * (n + 1) ^ 4 * J := by
  have hN : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hd : (finrank ℚ F : ℝ) ≤ n := by exact_mod_cast hF
  have w463900 : log ((n : ℝ) + 1) ≤ n := by linarith [log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n + 1)]
  have w823810 : 0 ≤ log ((n : ℝ) + 1) := log_nonneg (by linarith)
  have hl : (finrank ℚ F : ℝ) * log (n + 1) ≤ n * n := mul_le_mul hd w463900 w823810 hN
  have w667311 : (finrank ℚ F : ℝ) * log 2 ≤ n := by
    nlinarith [log_two_lt_d9, log_nonneg (by norm_num : (1 : ℝ) ≤ 2), Nat.cast_nonneg (α := ℝ) (finrank ℚ F)]
  have hM2 : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have key : ∀ x : ℝ, x ≤ 3 * ((n : ℝ) + 1) ^ 2 * J → x ≤ 32 * (n + 1) ^ 4 * J := fun x hx => by
    nlinarith
  have hJ1 : J ≤ 3 * ((n : ℝ) + 1) ^ 2 * J := by nlinarith
  have w000881 : ∀ a : F, logHeight₁ a ≤ J → logHeight₁ (p.eval a) ≤ 32 * (n + 1) ^ 4 * J := fun a ha => by
    refine key _ ((w974875 hpd hp ha).trans ?_)
    nlinarith
  intro c hc
  simp only [w388423, List.mem_append, List.mem_cons, List.mem_map, List.mem_range] at hc
  rcases hc with ((h | h | h | h | h | h) | ⟨i, -, rfl⟩) | ⟨i, -, rfl⟩
  · exact h ▸ key _ (hα.trans hJ1)
  · exact h ▸ key _ (hβ.trans hJ1)
  · rw [h]
    refine key _ ((logHeight₁_sub_le α β).trans ?_)
    rw [totalWeight_eq_finrank]
    nlinarith
  · exact h ▸ w000881 α hα
  · exact h ▸ w000881 β hβ
  · simp at h
  · exact key _ ((hp i).trans hJ1)
  · exact key _ ((hr i).trans hJ1)

theorem w456845 {n : ℕ} {J : ℝ} {P : ℚ[X][X]} {T : Finset (Fin 2 → ℤ)} (E : Finset ℤ) (w295639 : P.Monic)
    (w795580 : w027929 P n) (w512847 : w756211 P J T) (hE : E.card ≤ n) :
    (T.filter fun z => z 0 ∈ E).card ≤ n * n := by
  classical
  refine (Finset.card_le_mul_card_image (f := fun z : Fin 2 → ℤ => z 0) _ n fun e _ => ?_).trans
    (Nat.mul_le_mul_left n ?_)
  · set q := P.map (evalRingHom (e : ℚ)) with w072005
    have hq : q.Monic := w295639.map _
    have w190203 : q ≠ 0 := hq.ne_zero
    refine (Finset.card_le_card_of_injOn (fun z => (z 1 : ℚ)) (t := q.roots.toFinset) ?_ ?_).trans ?_
    · intro z hz
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_filter] at hz
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots w190203, IsRoot.def, w072005, map_evalRingHom_eval, ← hz.2]
      exact (w512847 z hz.1.1).2
    · intro z hz z' hz' h
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_filter] at hz hz'
      funext i
      fin_cases i
      · show z 0 = z' 0
        rw [hz.2, hz'.2]
      · show z 1 = z' 1
        have h' : ((z 1 : ℤ) : ℚ) = z' 1 := h
        exact_mod_cast h'
    · exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (by rw [w072005, w295639.natDegree_map]; exact w795580.1))
  · refine (Finset.card_le_card fun e he => ?_).trans hE
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 he
    exact (Finset.mem_filter.1 hz).2

end w460496

open w460496 in
theorem w545015 (common : w957346) (G G' : ℕ → ℕ) (hG : w439130.V.w618655.Lift G G')
    (line : w878718 G) : w239489 G' w993515 := by
  classical
  intro n J P T F _ _ w513829 w295639 hirr w795580 w512847 hF hD
  obtain ⟨A, B, p, r, α, β, E, hAB, w539986, hαβ, hpα, w298629, hpd, hrd, hSα, w101389, w450775, hE, hT⟩ := hD
  have w632629 : 0 ≤ J := by linarith
  set n' := 32 * (n + 1) ^ 4 * (n + 1) with hn'
  set J' : ℝ := 32 * (n + 1) ^ 4 * J with hJ'
  have hK : (1 : ℝ) ≤ 32 * (n + 1) ^ 4 := by
    have : (1 : ℝ) ≤ (n + 1) ^ 4 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  have w989827 : J ≤ J' := by nlinarith
  have w216746 : 2 * n + 7 ≤ n' := by
    have : 1 ≤ (n + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hnn' : n ≤ n' := by omega
  set w074002 := T.filter fun z => z 0 ∉ E
  set s : (Fin 2 → ℤ) → F := fun z => v080867 A B z with hs
  set u : (Fin 2 → ℤ) → F := fun z => (s z - α) / (s z - β) with hu
  have w270907 : ∀ z ∈ w074002, B.eval (z 0 : F) ≠ 0 ∧
      (z 0 : F) * (s z - α) * (s z - β) * r.eval (s z) = p.eval (s z) := fun z hz =>
    hT z (Finset.mem_filter.1 hz).1 (Finset.mem_filter.1 hz).2
  have hsα : ∀ z ∈ w074002, s z ≠ α := fun z hz h => hpα (by
    have := (w270907 z hz).2
    rw [h] at this
    simpa using this.symm)
  have w168988 : ∀ z ∈ w074002, s z ≠ β := fun z hz h => w298629 (by
    have := (w270907 z hz).2
    rw [h] at this
    simpa using this.symm)
  have w423081 : ∀ x ∈ w074002.image u, (w074002.filter fun z => u z = x).card ≤ 16 * n ^ 3 := by
    intro x hx
    obtain ⟨z₀, hz₀, rfl⟩ := Finset.mem_image.1 hx
    set c := s z₀
    set H : F[X][X] := A - C (C c * B)
    have w152520 : H ≠ 0 := sub_ne_zero.2 (w539986 c)
    have w579870 : 0 < P.natDegree := lt_of_le_of_lt (Nat.zero_le _) hAB.1
    have w830699 : H.natDegree < P.natDegree :=
      (natDegree_sub_le _ _).trans_lt (by rw [natDegree_C]; exact max_lt hAB.1 w579870)
    have w069535 : ∀ i, (H.coeff i).natDegree ≤ n := by
      intro i
      rw [coeff_sub, coeff_C]
      refine (natDegree_sub_le _ _).trans (max_le (hAB.2.1 i) ?_)
      split_ifs
      · exact (natDegree_C_mul_le _ _).trans hAB.2.2.2.1
      · simp
    have hc := common F n P H w295639 hirr w795580 w152520 w830699 w069535
    have hsub : (↑(w074002.filter fun z => u z = u z₀) : Set (Fin 2 → ℤ)) ⊆
        {z | P.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0 ∧ H.evalEval (z 0 : F) (z 1 : F) = 0} := by
      intro z hz
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hz
      obtain ⟨w650175, hzu⟩ := hz
      refine ⟨(w512847 z (Finset.mem_filter.1 w650175).1).2, ?_⟩
      have w240261 : s z = c := w716181 hαβ (w168988 z w650175) (w168988 z₀ hz₀) hzu
      have hB0 := (w270907 z w650175).1
      have w573381 : v080867 A B z = c := w240261
      unfold v080867 at w573381
      rw [div_eq_iff hB0] at w573381
      rw [evalEval_sub, evalEval_C, eval_mul, eval_C, w573381]
      ring
    have := (Set.encard_le_encard hsub).trans hc
    rw [Set.encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this

  set X := w074002.image u
  set ρ : Fin 1 → F := fun _ => 1
  set w := w366383 p r α β n n'
  have w681518 := w179264 w513829 hF.1 hpd (fun i => (w450775 i).1) (fun i => (w450775 i).2) hSα w101389
  have hwH : ∀ j, logHeight₁ (w j) ≤ J' := fun j => by
    change logHeight₁ (w366383 p r α β n n' j) ≤ J'
    rcases w729740 (p := p) (r := r) (α := α) (β := β) (n := n) j with h | h
    · exact w681518 _ h
    · rw [h, logHeight₁_zero]; linarith
  have hX : ∀ x ∈ X, w941099 ρ x ≠ 0 ∧ logHeight₁ x ≤ J' ∧ ∀ x₀ ∈ X,
      w341241 (w600003 ρ x \ (w544684 ρ ∪ w600003 ρ x₀ ∪ w360184 w)) ≤ w937487 ρ x + n' := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
    have hsa : s z - α ≠ 0 := sub_ne_zero.2 (hsα z hz)
    have w718680 : s z - β ≠ 0 := sub_ne_zero.2 (w168988 z hz)
    have hu0 : u z ≠ 0 := div_ne_zero hsa w718680
    have hu1 : u z ≠ 1 := fun h => hαβ (by
      have := (div_eq_one_iff_eq w718680).1 h
      linear_combination -this)
    refine ⟨by rw [w520005]; exact mul_ne_zero hu0 (sub_ne_zero.2 hu1), ?_, fun x₀ _ => ?_⟩
    · have hzb := (w512847 z (Finset.mem_filter.1 hz).1).1
      have hd : (finrank ℚ F : ℝ) * J ≤ n * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hF.1) w632629
      exact w139188 w513829 hF.1 w795580.1 hAB hSα w101389 ((w160270 w632629 (hzb 0)).trans hd)
        ((w160270 w632629 (hzb 1)).trans hd)
    · rw [w829701 hu0 hu1]
      refine (w714920 (div_ne_zero (sub_ne_zero.2 hu1) hu0) fun v w573381 => ?_).trans
        (le_add_of_nonneg_right (Nat.cast_nonneg _))
      obtain ⟨hvm, w865778⟩ := w573381
      rw [w857585] at hvm
      have hvw : v ∉ w360184 w := fun h => w865778 (Or.inr h)
      have w472461 : ∀ c ∈ w388423 p r α β n, w698702 v c = 0 := fun c hc => by
        obtain ⟨j, hj⟩ := w491484 w216746 hc
        by_contra h
        exact hvw ⟨j, by show w698702 v (w366383 p r α β n n' j) ≠ 0; rw [hj]; exact h⟩
      have hp : ∀ i, v.valuation F (p.coeff i) ≤ 1 := fun i => by
        by_cases hi : i ≤ n
        · exact w959304 v (w472461 _ (w043248 hi))
        · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
      have hr : ∀ i, v.valuation F (r.coeff i) ≤ 1 := fun i => by
        by_cases hi : i ≤ n
        · exact w959304 v (w472461 _ (w438747 hi))
        · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
      exact w898437 v (z 0) hp hr (w959304 v (w472461 α (by simp [w388423])))
        (w959304 v (w472461 β (by simp [w388423])))
        (w590082 v (sub_ne_zero.2 hαβ) (w472461 _ (by simp [w388423])))
        (w590082 v hpα (w472461 _ (by simp [w388423])))
        (w590082 v w298629 (w472461 _ (by simp [w388423]))) (hsα z hz) (w168988 z hz) (w270907 z hz).2 hvm
  have w706694 := line 0 n' J' F ρ w X (Nat.zero_le _) ⟨hF.1.trans hnn', hF.2.trans w989827⟩ (w513829.trans w989827)
    w580898 (fun _ => by show logHeight₁ (1 : F) ≤ J'; rw [logHeight₁_one]; linarith) hwH hX
  have h1 := w456845 E w295639 w795580 w512847 hE
  have h2 : w074002.card ≤ 16 * n ^ 3 * X.card := Finset.card_le_mul_card_image _ _ w423081
  have hsplit : (T.filter fun z => z 0 ∈ E).card + w074002.card = T.card :=
    Finset.card_filter_add_card_filter_not _
  have w354342 : exp (J' / (n' + 1)) ≤ exp (J / (n + 1)) := by
    refine exp_le_exp.2 ?_
    have w733131 : ((n' : ℕ) : ℝ) = 32 * ((n : ℝ) + 1) ^ 4 * (n + 1) := by rw [hn']; push_cast; ring
    rw [w733131, hJ', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have w400209 : 1 ≤ exp (J / (n + 1)) := one_le_exp (by positivity)
  have w875819 := w014367 hG n
  have hcast : (T.card : ℝ) ≤ n * n + 16 * n ^ 3 * X.card := by
    have : T.card ≤ n * n + 16 * n ^ 3 * X.card := by omega
    exact_mod_cast this
  have w256576 : ((n * n + 16 * n ^ 3 * G n' : ℕ) : ℝ) ≤ G' n := by exact_mod_cast w875819
  push_cast at w256576
  have w966046 : (0 : ℝ) ≤ 16 * n ^ 3 := by positivity
  calc (T.card : ℝ) ≤ n * n + 16 * n ^ 3 * (G n' * exp (J / (n + 1))) := by
        refine hcast.trans ?_
        gcongr
        exact w706694.trans (mul_le_mul_of_nonneg_left w354342 (Nat.cast_nonneg _))
    _ ≤ (n * n + 16 * n ^ 3 * G n') * exp (J / (n + 1)) := by
        have : (0 : ℝ) ≤ n * n := by positivity
        nlinarith
    _ ≤ G' n * exp (J / (n + 1)) := mul_le_mul_of_nonneg_right w256576 (exp_pos _).le

end w387988.w530595
