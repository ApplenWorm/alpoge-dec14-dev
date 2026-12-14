module
public import Mathlib

@[expose] public section

namespace w439130.w056416

theorem w820178 {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] (l : ι → κ → ℂ)
    (hl : ∀ i, ∑ c, ‖l i c‖ ≤ 1) (r : κ → ι → ℂ) :
    ‖(Matrix.of fun i j => ∑ c, l i c * r c j).det‖ ≤
      ‖fun f : ι → κ => (Matrix.of fun i j => r (f i) j).det‖ := by
  classical
  have hM : (Matrix.of fun i j => ∑ c, l i c * r c j) = fun i => ∑ c, l i c • r c := by
    funext i j
    simp [Finset.sum_apply]
  have w354342 : (Matrix.of fun i j => ∑ c, l i c * r c j).det =
      ∑ f : ι → κ, (∏ i, l i (f i)) * (Matrix.of fun i j => r (f i) j).det := by
    calc (Matrix.of fun i j => ∑ c, l i c * r c j).det
        = Matrix.detRowAlternating fun i => ∑ c, l i c • r c := by rw [hM]; rfl
      _ = ∑ f : ι → κ, Matrix.detRowAlternating fun i => l i (f i) • r (f i) :=
          (Matrix.detRowAlternating (n := ι) (R := ℂ)).toMultilinearMap.map_sum
            (fun i c => l i c • r c)
      _ = ∑ f : ι → κ, (∏ i, l i (f i)) * (Matrix.of fun i j => r (f i) j).det :=
          Finset.sum_congr rfl fun f _ => by rw [AlternatingMap.map_smul_univ, smul_eq_mul]; rfl
  rw [w354342]
  set N := ‖fun f : ι → κ => (Matrix.of fun i j => r (f i) j).det‖
  calc ‖∑ f : ι → κ, (∏ i, l i (f i)) * (Matrix.of fun i j => r (f i) j).det‖
      ≤ ∑ f : ι → κ, ‖(∏ i, l i (f i)) * (Matrix.of fun i j => r (f i) j).det‖ := norm_sum_le _ _
    _ ≤ ∑ f : ι → κ, (∏ i, ‖l i (f i)‖) * N := by
        refine Finset.sum_le_sum fun f _ => ?_
        rw [norm_mul, norm_prod]
        exact mul_le_mul_of_nonneg_left
          (norm_le_pi_norm (fun f : ι → κ => (Matrix.of fun i j => r (f i) j).det) f)
          (Finset.prod_nonneg fun i _ => norm_nonneg _)
    _ = (∏ i, ∑ c, ‖l i c‖) * N := by rw [Fintype.prod_sum, Finset.sum_mul]
    _ ≤ 1 * N := mul_le_mul_of_nonneg_right
        (Finset.prod_le_one₀ (fun i _ => Finset.sum_nonneg fun c _ => norm_nonneg _) fun i _ => hl i)
        (norm_nonneg _)
    _ = N := one_mul N

theorem w843401 {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (hA : A.det ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ B : Matrix ι ι ℂ, (∀ i j, ‖B i j - A i j‖ ≤ δ) → ‖A.det‖ / 2 ≤ ‖B.det‖ := by
  have hc : Continuous fun M : ι → ι → ℂ => (Matrix.of M).det := Continuous.matrix_det continuous_id
  have w970366 : ContinuousAt (fun M : ι → ι → ℂ => (Matrix.of M).det) A := hc.continuousAt
  obtain ⟨δ, hδ, w699849⟩ := Metric.continuousAt_iff.mp w970366 (‖A.det‖ / 2)
    (half_pos (norm_pos_iff.mpr hA))
  refine ⟨δ / 2, half_pos hδ, fun B hB => ?_⟩
  have hd : @dist (ι → ι → ℂ) _ B A < δ := by
    refine lt_of_le_of_lt ?_ (half_lt_self hδ)
    refine (dist_pi_le_iff (half_pos hδ).le).mpr fun i => (dist_pi_le_iff (half_pos hδ).le).mpr fun j => ?_
    rw [dist_eq_norm]
    exact hB i j
  have h := w699849 hd
  change dist B.det A.det < ‖A.det‖ / 2 at h
  rw [dist_eq_norm, norm_sub_rev] at h
  have := norm_sub_norm_le A.det B.det
  linarith

private def w323311 {g : ℕ} : Option {p : Fin g × Fin g // p.1 ≤ p.2} → Fin g → ℤ
  | none, _ => 0
  | some q, k => if k = q.1.1 ∨ k = q.1.2 then 1 else 0

@[simp] private lemma w415025 {g : ℕ} (k : Fin g) : w323311 none k = 0 := rfl

@[simp] private lemma w779226 {g : ℕ} (q : {p : Fin g × Fin g // p.1 ≤ p.2}) (k : Fin g) :
    w323311 (some q) k = if k = q.1.1 ∨ k = q.1.2 then 1 else 0 := rfl

theorem w219939 (g : ℕ) :
    ∃ v : Option {p : Fin g × Fin g // p.1 ≤ p.2} → Fin g → ℤ, (∀ s j, |v s j| ≤ 1) ∧
      (Matrix.of fun s t : Option {p : Fin g × Fin g // p.1 ≤ p.2} =>
        t.elim (1 : ℂ) fun p => (v s p.1.1 : ℂ) * v s p.1.2).det ≠ 0 := by
  classical
  refine ⟨w323311, fun s j => ?_, fun w557112 => ?_⟩
  · cases s with
    | none => simp
    | some q =>
      rw [w779226]
      split_ifs <;> simp
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr w557112
  apply hc0
  have row : ∀ s, ∑ t : Option {p : Fin g × Fin g // p.1 ≤ p.2},
      t.elim (1 : ℂ) (fun p => (w323311 s p.1.1 : ℂ) * w323311 s p.1.2) * c t = 0 :=
    fun s => congrFun hc s
  have hnone : c none = 0 := by
    have h := row none
    rw [Fintype.sum_option] at h
    simpa using h
  have hsome : ∀ q : {p : Fin g × Fin g // p.1 ≤ p.2}, ∑ p : {p : Fin g × Fin g // p.1 ≤ p.2},
      (if (p.1.1 = q.1.1 ∨ p.1.1 = q.1.2) ∧ (p.1.2 = q.1.1 ∨ p.1.2 = q.1.2) then c (some p) else 0) = 0 := by
    intro q
    have h := row (some q)
    rw [Fintype.sum_option] at h
    simp only [Option.elim, hnone, mul_zero, zero_add] at h
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [w779226]
    by_cases h1 : p.1.1 = q.1.1 ∨ p.1.1 = q.1.2 <;> by_cases h2 : p.1.2 = q.1.1 ∨ p.1.2 = q.1.2 <;>
      simp [h1, h2]
  have hdiag : ∀ q : {p : Fin g × Fin g // p.1 ≤ p.2}, q.1.1 = q.1.2 → c (some q) = 0 := by
    intro q hq
    have h := hsome q
    rw [Finset.sum_eq_single_of_mem q (Finset.mem_univ q)] at h
    · simpa using h
    · intro p _ hpq
      rw [ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      rw [← hq, or_self] at h1 h2
      exact absurd (Subtype.ext (Prod.ext h1 (h2.trans hq))) hpq
  funext s
  cases s with
  | none => exact hnone
  | some q =>
    have h := hsome q
    rw [Finset.sum_eq_single_of_mem q (Finset.mem_univ q)] at h
    · simpa using h
    · intro p _ hpq
      split_ifs with hp
      · apply hdiag
        rcases hp with ⟨h1 | h1, h2 | h2⟩
        · exact h1.trans h2.symm
        · exact absurd (Subtype.ext (Prod.ext h1 h2)) hpq
        · have hp2 := p.2
          rw [h1, h2] at hp2
          rw [h1, h2]
          exact le_antisymm hp2 q.2
        · exact h1.trans h2.symm
      · rfl

private lemma w154631 {κ : Type*} (s : Finset κ) (a b : κ → ℂ) (δ : ℝ) (hδ : 0 ≤ δ)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) (hb : ∀ i ∈ s, ‖b i‖ ≤ 2) (hab : ∀ i ∈ s, ‖b i - a i‖ ≤ δ) :
    ‖∏ i ∈ s, b i - ∏ i ∈ s, a i‖ ≤ s.card * δ * 2 ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have ih' := ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
      (fun j hj => hb j (Finset.mem_insert_of_mem hj)) (fun j hj => hab j (Finset.mem_insert_of_mem hj))
    have hpa : ‖∏ j ∈ s, a j‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun j _ => norm_nonneg _) fun j hj => ha j (Finset.mem_insert_of_mem hj)
    have w521748 := hb i (Finset.mem_insert_self i s)
    have w434196 := hab i (Finset.mem_insert_self i s)
    have hx : (1 : ℝ) ≤ 2 ^ s.card := one_le_pow₀ (by norm_num)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    have key : b i * ∏ j ∈ s, b j - a i * ∏ j ∈ s, a j =
        b i * (∏ j ∈ s, b j - ∏ j ∈ s, a j) + (b i - a i) * ∏ j ∈ s, a j := by ring
    rw [key]
    calc ‖b i * (∏ j ∈ s, b j - ∏ j ∈ s, a j) + (b i - a i) * ∏ j ∈ s, a j‖
        ≤ ‖b i‖ * ‖∏ j ∈ s, b j - ∏ j ∈ s, a j‖ + ‖b i - a i‖ * ‖∏ j ∈ s, a j‖ := by
          rw [← norm_mul, ← norm_mul]; exact norm_add_le _ _
      _ ≤ 2 * (s.card * δ * 2 ^ s.card) + δ * 1 := by gcongr
      _ ≤ ((s.card + 1 : ℕ) : ℝ) * δ * 2 ^ (s.card + 1) := by
          push_cast
          rw [pow_succ]
          nlinarith [mul_nonneg hδ (by linarith : (0 : ℝ) ≤ 2 * 2 ^ s.card - 1)]
theorem w575697 {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ)
    (hA : ∀ i j, ‖A i j‖ ≤ 1) (w557112 : 1 ≤ ‖A.det‖)
    (hB : ∀ i j, ‖B i j - A i j‖ ≤
      1 / (2 * (Fintype.card ι).factorial * Fintype.card ι * 2 ^ Fintype.card ι)) :
    ‖A.det‖ / 2 ≤ ‖B.det‖ := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp only [Matrix.det_isEmpty, norm_one]
    norm_num
  set n := Fintype.card ι with hn
  set D : ℝ := 2 * (n.factorial : ℝ) * n * 2 ^ n with hD
  set δ : ℝ := 1 / D with hδ
  have hf : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast Fintype.card_pos
  have hp : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hD1 : 1 ≤ D :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hf) hnR) hp
  have w348293 : 0 < D := lt_of_lt_of_le one_pos hD1
  have w522544 : 0 ≤ δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one w348293]; exact hD1
  have w321252 : δ * D = 1 := by rw [hδ]; exact one_div_mul_cancel w348293.ne'
  have w109975 : ∀ i j, ‖B i j‖ ≤ 2 := fun i j => by
    calc ‖B i j‖ = ‖(B i j - A i j) + A i j‖ := by rw [sub_add_cancel]
      _ ≤ ‖B i j - A i j‖ + ‖A i j‖ := norm_add_le _ _
      _ ≤ 2 := by linarith [hB i j, hA i j]
  have hsum : ‖B.det - A.det‖ ≤ ∑ _σ : Equiv.Perm ι, (n : ℝ) * δ * 2 ^ n := by
    rw [Matrix.det_apply', Matrix.det_apply', ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
    rw [← mul_sub, norm_mul]
    have hs : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hs, one_mul]
    have h := w154631 Finset.univ (fun i => A (σ i) i) (fun i => B (σ i) i) δ w522544
      (fun i _ => hA _ _) (fun i _ => w109975 _ _) (fun i _ => hB _ _)
    rwa [Finset.card_univ] at h
  have w117673 : ∑ _σ : Equiv.Perm ι, (n : ℝ) * δ * 2 ^ n = 1 / 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]
    calc (n.factorial : ℝ) * (n * δ * 2 ^ n) = δ * D / 2 := by rw [hD]; ring
      _ = 1 / 2 := by rw [w321252]
  have h := norm_sub_norm_le A.det B.det
  rw [norm_sub_rev] at h
  linarith

end w439130.w056416
