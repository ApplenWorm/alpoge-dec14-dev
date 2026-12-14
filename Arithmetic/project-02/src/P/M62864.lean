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
    ∑ s, ∑ i, load s i * dist (pos (π (w544040 s (w575383 i false)))) (pos (π (w544040 s (w575383 i true)))) ≤
      √2 / (2 * h) * ∑ s, ∑ i, load s i ∧
    ∀ e, dist (pos (π (v614483 e))) (pos (hm (w387122 e))) ≤ 3

theorem w515792 [Nontrivial Λ] {pos : Λ → v297605} (hpos : Function.Injective pos) {hm : v879065 κ → Λ}
    (w734129 : w704956 pos hm h) {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (R : w379801 (κ * h) → (w651222 → Q) → ℚ) (sz : w379801 (κ * h) → Fin 4 → ℕ) (w240261 : ∀ s i, 0 < sz s i) {H : ℝ}
    (hR : ∀ s, w476846 H (R s) (w372561 w575383 fun i => Fin (sz s i))) (hu : 0 < u) {m : ℕ}
    (hlen : √2 / (2 * h) * ∑ s, ∑ i, Real.log (sz s i) + 4 * (κ * h) * (3 * Real.log (Fintype.card Q)) +
      u * #(univ : Finset Λ).offDiag ≤ u * m) :
    w476846 (H ^ (κ * h) ^ 2) (push (hm ∘ w387122) (v923275 R)) (w857491 m (w755032 pos u)) := by
  obtain ⟨π, w660186, w890221⟩ := w734129 (fun s i => Real.log (sz s i)) fun s i => Real.log_natCast_nonneg _
  refine (w353947 R sz w240261 hR π (hm ∘ w387122)).w125422 ?_
  have w713276 : ∀ w : w379801 (κ * h) × Fin 4 ⊕ v879065 (κ * h),
      Nonempty (Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) := by
    rintro (w | w)
    · exact ⟨⟨0, w240261 _ _⟩⟩
    · exact ⟨⟨0, Fintype.card_pos⟩⟩
  set en : w379801 (κ * h) × Fin 4 ⊕ v879065 (κ * h) → Bool → Λ :=
    Sum.elim (fun w b => π (w544040 w.1 (w575383 w.2 b))) fun e b => cond b ((hm ∘ w387122) e) (π (v614483 e)) with w841737
  obtain ⟨p, q, hpq⟩ := exists_pair_ne Λ
  refine w394033 en _ (fun w => dist (pos (en w false)) (pos (en w true)))
    ⟨(p, q), by simp [hpq]⟩ (by exact_mod_cast hu) (fun e he => dist_pos.2 (hpos.ne (mem_offDiag.1 he).2.2))
    (fun _ => dist_nonneg) (fun w => ?_) (le_trans ?_ hlen)
  · by_cases hw : en w false = en w true
    · exact Or.inl hw
    · exact Or.inr ⟨by simp [hw], le_rfl⟩
  · simp only [Fintype.card_fin]
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [w841737, Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false, Function.comp]
    gcongr
    · simpa only [mul_comm] using w660186
    · have hQ : 0 ≤ Real.log (Fintype.card Q) := Real.log_natCast_nonneg _
      calc _ ≤ ∑ _e : v879065 (κ * h), 3 * Real.log (Fintype.card Q) :=
            sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (w890221 e) hQ
        _ = 4 * (κ * h) * (3 * Real.log (Fintype.card Q)) := by
            have hc : (Fintype.card (v879065 (κ * h)) : ℝ) = 4 * (κ * h) := by simp; ring
            rw [sum_const, card_univ, nsmul_eq_mul, hc]

theorem w289836 {g J : ℕ} (hu : 300 ≤ u) (w632629 : 0 < J) (w513829 : (J : ℝ) ≤ 2 ^ (1 / 100 * (u : ℝ)))
    {τ : Fin 1 → w624524 g k} (hτ : τ ∈ w403448 g k 1 (k * g ^ 2 / 100 + 1) (k * g ^ 2 / 100 + 1))
    (x : w379801 g → ℝ) (hx : ∀ s, x s ≤ (2 * u * k + 2 * u * (k - (τ 0 s 0 : ℕ)) + 3 * k) * Real.log 2 +
      3 * k * Real.log J) : ∑ s, x s ≤ 208 / 100 * u * (k * g ^ 2) * Real.log 2 := by
  have w079641 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hu' : (300 : ℝ) ≤ u := by exact_mod_cast hu
  simp only [w403448, mem_filter, mem_univ, true_and, Fin.sum_univ_three, univ_unique, sum_singleton,
    Fin.default_eq_zero] at hτ
  obtain ⟨hsum, h2, h1⟩ := hτ
  have w463900 : Real.log J ≤ 1 / 100 * u * Real.log 2 := by
    rw [← Real.log_rpow two_pos]; exact Real.log_le_log (by exact_mod_cast w632629) w513829
  have w220781 : 100 * ∑ s, ((k : ℝ) - (τ 0 s 0 : ℕ)) ≤ 2 * (k * g ^ 2) := by
    have e : ∀ s, (k : ℝ) - (τ 0 s 0 : ℕ) = (τ 0 s 1 : ℕ) + (τ 0 s 2 : ℕ) := fun s => by
      have : (((τ 0 s 0 : ℕ) + (τ 0 s 1 : ℕ) + (τ 0 s 2 : ℕ) : ℕ) : ℝ) = k := by rw [hsum 0 s]
      push_cast at this; linarith
    have : 100 * (∑ s, (τ 0 s 1 : ℕ) + ∑ s, (τ 0 s 2 : ℕ)) ≤ 2 * (k * g ^ 2) := by omega
    simp only [e, sum_add_distrib]
    exact_mod_cast this
  have hN : (0 : ℝ) ≤ k * g ^ 2 := by positivity
  calc ∑ s, x s ≤ ∑ s, (((2 * u * k + 3 * k + 3 / 100 * u * k) * Real.log 2) +
        2 * u * Real.log 2 * ((k : ℝ) - (τ 0 s 0 : ℕ))) := by
        refine sum_le_sum fun s _ => (hx s).trans ?_
        have := mul_le_mul_of_nonneg_left w463900 (show (0 : ℝ) ≤ 3 * k by positivity)
        linarith
    _ = (2 * u + 3 + 3 / 100 * u) * (k * g ^ 2) * Real.log 2 +
        2 * u * Real.log 2 * ∑ s, ((k : ℝ) - (τ 0 s 0 : ℕ)) := by
        rw [sum_add_distrib, sum_const, ← mul_sum]; simp [- sum_sub_distrib]; ring
    _ ≤ (2 * u + 1 / 100 * u + 3 / 100 * u) * (k * g ^ 2) * Real.log 2 +
        2 * u * Real.log 2 * (2 / 100 * (k * g ^ 2)) := by gcongr <;> linarith
    _ = _ := by ring

end w357961.v816579.w410888
