module
public import P.M38376
public import P.M63198
public import P.M24752
public import P.M54104
public import P.M84118
public import P.M87932

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace w883580

open w742362 in
theorem w031576 {e : ℝ → ℝ} (he : w163219 (1 / 20) e) (g : w566519) {A m : ℕ} (hA : 1 ≤ A) (hm : 2 ≤ m) {j₀ M a : ℝ} (w095346 : 0 < j₀) (hM : 8 * j₀ ≤ M)
    (ha : 8 * M ≤ a) (hβ : g.β ≤ j₀ / 3) (hK : 2 * a ≤ g.β * Real.exp (g.K * g.η))
    (hη : g.η ≤ ((m : ℝ) ^ 40)⁻¹) :
    let h₀ : ℝ := ((m : ℝ) ^ 40)⁻¹
    let β' : ℝ := j₀ / 2
    let j₂ : ℤ := ⌊Real.log (M / β') / h₀⌋
    let j₃ : ℤ := ⌊Real.log (a / β') / h₀⌋
    let w682067 : ℝ → ℝ := w725566 e (1 / 20) h₀ β' 0 j₂
    let w794390 : ℝ → ℝ := w725566 e (1 / 20) h₀ β' j₂ j₃
    ∃ (iA w563421 : ℕ → ℕ),
      (∀ α < A, iA α ≤ w563421 α ∧ w563421 α ≤ g.K ∧
        0.8 * M ≤ g.β * Real.exp (iA α * g.η) ∧ g.β * Real.exp (iA α * g.η) ≤ 1.3 * M * Real.exp g.η ∧
        0.8 * a ≤ g.β * Real.exp (w563421 α * g.η) ∧ g.β * Real.exp (w563421 α * g.η) ≤ 1.3 * a * Real.exp g.η) ∧
      ∑ α ∈ Finset.range A, ∫ μ in Set.Ioi (0 : ℝ),
          (v117186 A α (w794390 μ) - g.w771401 (iA α) (w563421 α) 0 μ) ^ 2 / μ ≤ 2 + 4 * A * g.η ∧
      A * ∫ μ in Set.Ioi (0 : ℝ), w794390 μ ≤ ∑ α ∈ Finset.range A, g.β * Real.exp (w563421 α * g.η) + 2 * a ∧
      ∑ α ∈ Finset.range A, ∫ μ in Set.Ioi j₀,
          (v117186 A (A - 1 - α) (w682067 μ) - if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ ≤
        2 + 2 * A * g.η ∧
      ∀ μ, μ ≤ j₀ / 3 → w682067 μ = 0 := by
  intro h₀ β' j₂ j₃ w682067 w794390
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hh : 0 < h₀ := by show 0 < ((m : ℝ) ^ 40)⁻¹; positivity
  have hh' : h₀ ≤ 1 / 40000 := by
    show ((m : ℝ) ^ 40)⁻¹ ≤ 1 / 40000
    have w560937 : (40000 : ℝ) ≤ (m : ℝ) ^ 40 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hm' 40)
    rw [one_div]
    exact inv_anti₀ (by norm_num) w560937
  have hβ' : 0 < β' := by show 0 < j₀ / 2; positivity
  have w568152 : j₀ = 2 * β' := by show j₀ = 2 * (j₀ / 2); ring
  have w646646 : 0 < M := by linarith
  have ha0 : 0 < a := by linarith
  have w312361 := g.w751549
  have w486733 := g.w890138
  have w007996 := g.w551512
  have w535232 : Real.exp g.η ≤ 10 / 9 := w338944 (by linarith)
  have hρ := w323789 hh
  have w401770 : (0 : ℝ) ≤ (w108474 (1 / 20) h₀ : ℝ) := Nat.cast_nonneg _
  have w540962 : β' * Real.exp (Real.log (M / β')) = M := by
    rw [Real.exp_log (div_pos w646646 hβ')]; field_simp
  have w093696 : β' * Real.exp (Real.log (a / β')) = a := by
    rw [Real.exp_log (div_pos ha0 hβ')]; field_simp
  have hj₂ : (j₂ : ℝ) ≤ Real.log (M / β') / h₀ := Int.floor_le _
  have w984364 : Real.log (M / β') / h₀ < (j₂ : ℝ) + 1 := Int.lt_floor_add_one _
  have hj₃ : (j₃ : ℝ) ≤ Real.log (a / β') / h₀ := Int.floor_le _
  have w919142 : Real.log (a / β') / h₀ < (j₃ : ℝ) + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ hh] at hj₂ hj₃
  rw [div_lt_iff₀ hh, add_mul, one_mul] at w984364 w919142
  have w944725 : 15 / 16 ≤ Real.log (M / β') := by
    have w306891 : (16 : ℝ) ≤ M / β' := by rw [le_div_iff₀ hβ']; linarith
    have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < M / β' by positivity)
    have h2 : (M / β')⁻¹ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) w306891
    linarith
  have w364312 : Real.log (M / β') + 7 / 8 ≤ Real.log (a / β') := by
    have e : a / β' = a / M * (M / β') := by field_simp
    have w376869 : (8 : ℝ) ≤ a / M := by rw [le_div_iff₀ w646646]; linarith
    have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < a / M by positivity)
    have h2 : (a / M)⁻¹ ≤ 1 / 8 := by rw [one_div]; exact inv_anti₀ (by norm_num) w376869
    rw [e, Real.log_mul (by positivity) (by positivity)]
    linarith
  have w328243 : j₂ + (w108474 (1 / 20) h₀ : ℤ) < j₃ - w108474 (1 / 20) h₀ := by
    have : ((j₂ + w108474 (1 / 20) h₀ : ℤ) : ℝ) < ((j₃ - w108474 (1 / 20) h₀ : ℤ) : ℝ) := by
      push_cast
      by_contra hc
      push Not at hc
      have := mul_le_mul_of_nonneg_right hc hh.le
      rw [sub_mul, add_mul] at this
      linarith
    exact_mod_cast this
  have w815159 : 0 ≤ j₂ := by
    have : (0 : ℝ) ≤ j₂ := by
      by_contra hc
      push Not at hc
      have := mul_neg_of_neg_of_pos hc hh
      linarith
    exact_mod_cast this
  have hj₂₃ : j₂ ≤ j₃ := by omega
  have w780724 : ∀ s : ℤ, j₂ - (w108474 (1 / 20) h₀ : ℤ) ≤ s → s ≤ j₂ + w108474 (1 / 20) h₀ →
      9 / 10 * M ≤ β' * Real.exp (s * h₀) ∧ β' * Real.exp (s * h₀) ≤ 10 / 9 * M := by
    intro s h1 h2
    have w860464 : (j₂ : ℝ) - (w108474 (1 / 20) h₀ : ℝ) ≤ s := by exact_mod_cast h1
    have h2' : (s : ℝ) ≤ (j₂ : ℝ) + (w108474 (1 / 20) h₀ : ℝ) := by exact_mod_cast h2
    have m1 := mul_le_mul_of_nonneg_right w860464 hh.le
    have w066881 := mul_le_mul_of_nonneg_right h2' hh.le
    rw [sub_mul] at m1
    rw [add_mul] at w066881
    exact w451281 hβ' w540962 (by linarith) (by linarith)
  have w745417 : ∀ s : ℤ, j₃ - (w108474 (1 / 20) h₀ : ℤ) ≤ s → s ≤ j₃ + w108474 (1 / 20) h₀ →
      9 / 10 * a ≤ β' * Real.exp (s * h₀) ∧ β' * Real.exp (s * h₀) ≤ 10 / 9 * a := by
    intro s h1 h2
    have w860464 : (j₃ : ℝ) - (w108474 (1 / 20) h₀ : ℝ) ≤ s := by exact_mod_cast h1
    have h2' : (s : ℝ) ≤ (j₃ : ℝ) + (w108474 (1 / 20) h₀ : ℝ) := by exact_mod_cast h2
    have m1 := mul_le_mul_of_nonneg_right w860464 hh.le
    have w066881 := mul_le_mul_of_nonneg_right h2' hh.le
    rw [sub_mul] at m1
    rw [add_mul] at w066881
    exact w451281 hβ' w093696 (by linarith) (by linarith)
  have w924888 : ∀ s t : ℤ, s ≤ t → β' * Real.exp (s * h₀) ≤ β' * Real.exp (t * h₀) := fun s t hst =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hst) hh.le)) hβ'.le
  have hpq : ∀ α : ℕ, ∃ p q : ℤ, α < A → (j₂ - (w108474 (1 / 20) h₀ : ℤ) ≤ p ∧
      p ≤ j₂ + w108474 (1 / 20) h₀ ∧ j₃ - (w108474 (1 / 20) h₀ : ℤ) ≤ q ∧
      q ≤ j₃ + w108474 (1 / 20) h₀ ∧ ∀ μ, 0 < μ → ((α : ℝ) + 1 ≤ A * w794390 μ ↔
        β' * Real.exp (p * h₀) ≤ μ ∧ μ < β' * Real.exp (q * h₀))) := by
    intro α
    by_cases hα : α < A
    · obtain ⟨p, q, h⟩ := w881975 he hh hh' hβ' w328243 hα
      exact ⟨p, q, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hα⟩
  choose p q hpq using hpq
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℝ, ∀ α, u α = β' * Real.exp (p α * h₀) := ⟨_, fun _ => rfl⟩
  obtain ⟨v, w573381⟩ : ∃ v : ℕ → ℝ, ∀ α, v α = β' * Real.exp (q α * h₀) := ⟨_, fun _ => rfl⟩
  have hu1 : ∀ α < A, 9 / 10 * M ≤ u α ∧ u α ≤ 10 / 9 * M := fun α hα => by
    rw [hu]; exact w780724 _ (hpq α hα).1 (hpq α hα).2.1
  have hv1 : ∀ α < A, 9 / 10 * a ≤ v α ∧ v α ≤ 10 / 9 * a := fun α hα => by
    rw [w573381]; exact w745417 _ (hpq α hα).2.2.1 (hpq α hα).2.2.2.1
  have hI : ∀ α < A, ∀ μ, 0 < μ → ((α : ℝ) + 1 ≤ A * w794390 μ ↔ u α ≤ μ ∧ μ < v α) :=
    fun α hα μ hμ => by rw [hu, w573381]; exact (hpq α hα).2.2.2.2 μ hμ
  have w361038 : ∀ α < A, β' * Real.exp (((j₃ - w108474 (1 / 20) h₀ : ℤ) : ℝ) * h₀) ≤ v α :=
    fun α hα => by rw [w573381]; exact w924888 _ _ (hpq α hα).2.2.1
  have w522971 : ∀ α < A, g.β ≤ u α := fun α hα => by linarith [(hu1 α hα).1]
  have huv : ∀ α < A, u α ≤ v α := fun α hα => by linarith [(hu1 α hα).2, (hv1 α hα).1]
  have w075072 : ∀ α < A, 0 < u α := fun α hα => by linarith [w522971 α hα]
  have w598398 : ∀ α < A, 0 < v α := fun α hα => by linarith [w522971 α hα, huv α hα]
  obtain ⟨iA, w050955⟩ : ∃ iA : ℕ → ℕ, ∀ α, iA α = ⌈Real.log (u α / g.β) / g.η⌉₊ := ⟨_, fun _ => rfl⟩
  obtain ⟨w563421, htA⟩ : ∃ w563421 : ℕ → ℕ, ∀ α, w563421 α = ⌈Real.log (v α / g.β) / g.η⌉₊ := ⟨_, fun _ => rfl⟩
  have hU : ∀ α < A, u α ≤ g.β * Real.exp (iA α * g.η) ∧
      g.β * Real.exp (iA α * g.η) < u α * Real.exp g.η :=
    fun α hα => by rw [w050955]; exact w533366 w312361 (w522971 α hα) w486733
  have hV : ∀ α < A, v α ≤ g.β * Real.exp (w563421 α * g.η) ∧
      g.β * Real.exp (w563421 α * g.η) < v α * Real.exp g.η :=
    fun α hα => by rw [htA]; exact w533366 w312361 (le_trans (w522971 α hα) (huv α hα)) w486733
  have w571671 : ∀ α < A, iA α ≤ w563421 α := fun α hα => by
    rw [w050955, htA]; exact w953193 w312361 (w075072 α hα) (huv α hα) w486733
  have w858620 : ∀ α < A, w563421 α ≤ g.K := fun α hα => by
    rw [htA]; exact w361120 w312361 (w598398 α hα) w486733 (by linarith [(hv1 α hα).2])
  have hx : ∀ μ, w794390 μ ∈ Set.Icc 0 1 := w568212 he hh hh' j₂ j₃
  have w208364 : ∀ μ, 0 < μ → 0 < w794390 μ → w794390 μ < 1 →
      (β' * Real.exp (((j₂ - w108474 (1 / 20) h₀ : ℤ) : ℝ) * h₀) ≤ μ ∧
        μ ≤ β' * Real.exp (((j₂ + w108474 (1 / 20) h₀ : ℤ) : ℝ) * h₀)) ∨
      (β' * Real.exp (((j₃ - w108474 (1 / 20) h₀ : ℤ) : ℝ) * h₀) ≤ μ ∧
        μ ≤ β' * Real.exp (((j₃ + w108474 (1 / 20) h₀ : ℤ) : ℝ) * h₀)) := by
    intro μ hμ h0 h1
    rcases v735209 he hh hh' hβ' j₂ j₃ hμ h0 h1 with h | h
    · exact Or.inl ⟨h.1, h.2.le⟩
    · exact Or.inr ⟨h.1, h.2.le⟩
  have hP₁ : 0 < β' * Real.exp (((j₂ - w108474 (1 / 20) h₀ : ℤ) : ℝ) * h₀) := by positivity
  have hP₂ : 0 < β' * Real.exp (((j₃ - w108474 (1 / 20) h₀ : ℤ) : ℝ) * h₀) := by positivity
  have w740920 := w924888 (j₂ - w108474 (1 / 20) h₀) (j₂ + w108474 (1 / 20) h₀) (by omega)
  have w501043 := w924888 (j₃ - w108474 (1 / 20) h₀) (j₃ + w108474 (1 / 20) h₀) (by omega)
  have w826143 : ∀ s : ℤ, Real.log (β' * Real.exp (((s + w108474 (1 / 20) h₀ : ℤ) : ℝ) * h₀)) -
      Real.log (β' * Real.exp (((s - w108474 (1 / 20) h₀ : ℤ) : ℝ) * h₀)) ≤ 1 := by
    intro s
    rw [w226119 hβ', w226119 hβ']
    push_cast
    linarith
  have w273629 : (0 : ℝ) ≤ A * g.η := by positivity
  refine ⟨iA, w563421, ?_, ?_, ?_, ?_, ?_⟩
  · intro α hα
    have w038542 : (0.8 : ℝ) = 4 / 5 := by norm_num
    have w499652 : (1.3 : ℝ) = 13 / 10 := by norm_num
    rw [w038542, w499652]
    have w262441 := mul_le_mul_of_nonneg_right (hu1 α hα).2 (Real.exp_pos g.η).le
    have hae := mul_le_mul_of_nonneg_right (hv1 α hα).2 (Real.exp_pos g.η).le
    have w719019 : 0 ≤ M * Real.exp g.η := by positivity
    have w839361 : 0 ≤ a * Real.exp g.η := by positivity
    refine ⟨w571671 α hα, w858620 α hα, ?_, ?_, ?_, ?_⟩
    · linarith [(hu1 α hα).1, (hU α hα).1]
    · linarith [(hU α hα).2]
    · linarith [(hv1 α hα).1, (hV α hα).1]
    · linarith [(hV α hα).2]
  · refine le_trans (w542612 g (φ := w794390) (w641152 _ _ _ _ _ _) hx w208364 hP₁ hP₂
      w740920 w501043 u v iA w563421 hI w075072 w598398 hU hV w571671) ?_
    linarith [w826143 j₂, w826143 j₃]
  · refine w419762 g hx (fun μ hμ => ?_) (by linarith) (fun μ hμ h0 => ?_) u v w563421 hI
      (fun α hα => (hV α hα).1)
    · show w725566 e (1 / 20) h₀ β' j₂ j₃ μ = 0
      rw [w725566, if_neg (not_lt.2 hμ)]
    · have h1 := w729181 he hh hβ' j₂ j₃ hμ h0
      have h2 := (w745417 (j₃ + w108474 (1 / 20) h₀) (by omega) le_rfl).2
      linarith
  · refine le_trans (w244900 g (φ := w794390) (ψ := w682067) (w641152 _ _ _ _ _ _) hx
      w208364 hP₁ hP₂ w740920 w501043 u v iA hI w075072 hU w095346 ?_) ?_
    · intro μ hμ
      have hμ0 : 0 < μ := by linarith
      by_cases hR : μ < β' * Real.exp (((j₃ - w108474 (1 / 20) h₀ : ℤ) : ℝ) * h₀)
      · left
        refine ⟨w180533 he hh hh' hβ' w815159 hj₂₃ hμ0 ?_ hR, fun α hα => lt_of_lt_of_le hR (w361038 α hα)⟩
        have e1 : Real.exp (((w108474 (1 / 20) h₀ : ℤ) : ℝ) * h₀) ≤ 10 / 9 :=
          w338944 (by push_cast; linarith)
        have := mul_le_mul_of_nonneg_left e1 hβ'.le
        linarith
      · right
        push Not at hR
        refine ⟨w597717 he hh hβ' j₂ hμ0 (le_trans (w924888 _ _ (by omega)) hR), fun α hα => ?_⟩
        have h1 := (hU α hα).2
        have h2 := mul_le_mul (hu1 α hα).2 w535232 (Real.exp_pos _).le (by positivity)
        have h3 := (w745417 (j₃ - w108474 (1 / 20) h₀) le_rfl (by omega)).1
        linarith
    · linarith [w826143 j₂, w826143 j₃]
  · intro μ hμ
    refine w996893 he hh hβ' j₂ ?_
    have e1 : 9 / 10 ≤ Real.exp (((-(w108474 (1 / 20) h₀ : ℤ) : ℤ) : ℝ) * h₀) :=
      w622904 (by push_cast; linarith)
    have := mul_le_mul_of_nonneg_left e1 hβ'.le
    linarith

end w883580
