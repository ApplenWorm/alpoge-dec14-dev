module

public import P.M44935
public import P.M27731

@[expose] public section

open Finset

namespace w357961.v816579.w410888
open w080086

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {κ h k n u : ℕ}

noncomputable abbrev w755032 (pos : Λ → v297605) (u : ℕ) :=
  v386819 (univ : Finset Λ).offDiag (fun e => dist (pos e.1) (pos e.2)) u

def w704956 (pos : Λ → v297605) (hm : v879065 κ → Λ) (h : ℕ) : Prop :=
  ∀ load : w379801 (κ * h) → Fin 4 → ℝ, (∀ s i, 0 ≤ load s i) → ∃ π : w552288 (κ * h) → Λ,
    ∑ s, ∑ i, load s i *
        dist (pos (π (w544040 s (w575383 i false)))) (pos (π (w544040 s (w575383 i true)))) ≤
      √2 / (2 * h) * ∑ s, ∑ i, load s i ∧
    ∀ e, dist (pos (π (v614483 e))) (pos (hm (w387122 e))) ≤ 3

theorem w515792 [Nontrivial Λ] {pos : Λ → v297605} (hpos : Function.Injective pos)
    {hm : v879065 κ → Λ} (w734129 : w704956 pos hm h) {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (R : w379801 (κ * h) → (w651222 → Q) → ℚ) (sz : w379801 (κ * h) → Fin 4 → ℕ) (w240261 : ∀ s i, 0 < sz s i)
    {H : ℝ} (hR : ∀ s, w476846 H (R s) (w372561 w575383 fun i => Fin (sz s i))) (hu : 0 < u) {m : ℕ}
    (hlen : √2 / (2 * h) * ∑ s, ∑ i, Real.log (sz s i) +
      4 * (κ * h) * (3 * Real.log (Fintype.card Q)) + u * #(univ : Finset Λ).offDiag ≤ u * m) :
    w476846 (H ^ (κ * h) ^ 2) (push (hm ∘ w387122) (v923275 R)) (w857491 m (w755032 pos u)) := by
  obtain ⟨π, hπ, w601777⟩ := w734129 (fun s i => Real.log (sz s i)) fun s i => Real.log_natCast_nonneg _
  have : ∀ w : w379801 (κ * h) × Fin 4 ⊕ v879065 (κ * h),
      Nonempty (Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) := by
    rintro (w | e)
    exacts [⟨⟨0, w240261 _ _⟩⟩, ⟨⟨0, Fintype.card_pos⟩⟩]
  have hab (a b : Λ) : a = b ∨ (a, b) ∈ (univ : Finset Λ).offDiag ∧
      dist (pos (a, b).1) (pos (a, b).2) ≤ dist (pos a) (pos b) :=
    (eq_or_ne a b).imp_right fun h => ⟨by simpa using h, le_rfl⟩
  refine (w353947 R sz w240261 hR π (hm ∘ w387122)).w125422 (w394033 _ _
    (Sum.elim (fun w => dist (pos (π (w544040 w.1 (w575383 w.2 false))))
      (pos (π (w544040 w.1 (w575383 w.2 true)))))
      fun e => dist (pos (π (v614483 e))) (pos (hm (w387122 e))))
    ?_ (by exact_mod_cast hu) ?_ (by rintro (w | e) <;> exact dist_nonneg)
    (by rintro (w | e) <;> exact hab _ _) ?_)
  · obtain ⟨a, b, hab⟩ := exists_pair_ne Λ
    exact ⟨(a, b), by simpa using hab⟩
  · rintro ⟨a, b⟩ he
    exact dist_pos.2 (hpos.ne (by simpa using he))
  · refine le_trans (add_le_add ?_ le_rfl) hlen
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    refine add_le_add ((sum_le_sum fun s _ => sum_le_sum fun i _ => ?_).trans hπ) ?_
    · show dist (pos (π (w544040 s (w575383 i false)))) (pos (π (w544040 s (w575383 i true)))) *
        Real.log (Fintype.card (Fin (sz s i))) ≤ Real.log (sz s i) * _
      rw [Fintype.card_fin, mul_comm]
    · refine (sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (w601777 e)
        (Real.log_natCast_nonneg _)).trans_eq ?_
      show ∑ _ : v879065 (κ * h), 3 * Real.log (Fintype.card (Fin (Fintype.card Q))) = _
      simp only [Fintype.card_fin, sum_const, card_univ, Fintype.card_prod, Fintype.card_bool,
        nsmul_eq_mul]
      push_cast; ring

theorem w289836 {g J : ℕ} (hu : 300 ≤ u) (w632629 : 0 < J) (w513829 : (J : ℝ) ≤ 2 ^ (1 / 100 * (u : ℝ)))
    {τ : Fin 1 → w624524 g k} (hτ : τ ∈ w403448 g k 1 (k * g ^ 2 / 100 + 1) (k * g ^ 2 / 100 + 1))
    (x : w379801 g → ℝ)
    (hx : ∀ s, x s ≤ (2 * u * k + 2 * u * (k - (τ 0 s 0 : ℕ)) + 3 * k) * Real.log 2 +
      3 * k * Real.log J) : ∑ s, x s ≤ 208 / 100 * u * (k * g ^ 2) * Real.log 2 := by
  simp only [w403448, Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_one] at hτ
  obtain ⟨hs, h2, h1⟩ := hτ
  have hL : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hJ' : Real.log J ≤ u / 100 * Real.log 2 := by
    refine (Real.log_le_log (by exact_mod_cast w632629) w513829).trans_eq ?_
    rw [Real.log_rpow two_pos]; ring
  have hD : 100 * ∑ s, ((τ 0 s 1 : ℕ) + (τ 0 s 2 : ℕ) : ℝ) ≤ 2 * (k * g ^ 2) := by
    have : 100 * ∑ s, ((τ 0 s 1 : ℕ) + (τ 0 s 2 : ℕ)) ≤ 2 * (k * g ^ 2) := by
      rw [sum_add_distrib]; generalize k * g ^ 2 = a at *; omega
    exact_mod_cast this
  calc ∑ s, x s ≤ ∑ s, ((2 * u * k + 3 * k) * Real.log 2 + 3 * k * Real.log J +
        2 * u * Real.log 2 * ((τ 0 s 1 : ℕ) + (τ 0 s 2 : ℕ) : ℝ)) := by
        refine sum_le_sum fun s _ => (hx s).trans_eq ?_
        have := hs 0 s
        simp only [Fin.sum_univ_three] at this
        rw [show (k : ℝ) = (τ 0 s 0 : ℕ) + (τ 0 s 1 : ℕ) + (τ 0 s 2 : ℕ) by
          exact_mod_cast this.symm]
        ring
    _ ≤ 208 / 100 * u * (k * g ^ 2) * Real.log 2 := by
      rw [sum_add_distrib, ← mul_sum, sum_const, card_univ]
      simp only [Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
      have hu' : (300 : ℝ) ≤ u := by exact_mod_cast hu
      nlinarith [mul_le_mul_of_nonneg_left hJ' (by positivity : (0 : ℝ) ≤ (g : ℝ) ^ 2 * (3 * k)),
        mul_le_mul_of_nonneg_left hD (by positivity : (0 : ℝ) ≤ u * Real.log 2),
        mul_le_mul_of_nonneg_left hu' (by positivity : (0 : ℝ) ≤ k * g ^ 2 * Real.log 2)]

end w357961.v816579.w410888
