module
public import P.M82179

@[expose] public section

namespace w439130.v447140.v804606

private theorem w150120 {s : ℕ} (H E : ℕ) (q : Fin s → ℕ) (c : Fin s → ℤ) (β : ℤ)
    (n : Fin s → ℕ) (hq : ∀ i, q i ≤ H) (hc : ∀ i, |c i| ≤ H) (hβ : |β| ≤ H)
    (hn : ∀ i, n i ≤ E) :
    |β - ∑ i, c i * (q i : ℤ) ^ n i| ≤ (H : ℤ) + 1 + s * ((H : ℤ) + 1) * ((H : ℤ) + 1) ^ E := by
  have w220495 : ∀ i, |c i * (q i : ℤ) ^ n i| ≤ ((H : ℤ) + 1) * ((H : ℤ) + 1) ^ E := by
    intro i
    rw [abs_mul, abs_pow, Nat.abs_cast]
    have w751579 : (q i : ℤ) ≤ (H : ℤ) + 1 := by exact_mod_cast (hq i).trans (Nat.le_succ H)
    have h1 : |c i| ≤ (H : ℤ) + 1 := by linarith [hc i]
    have h2 : (q i : ℤ) ^ n i ≤ ((H : ℤ) + 1) ^ E :=
      (pow_le_pow_left₀ (by positivity) w751579 _).trans
        (pow_le_pow_right₀ (by linarith [Int.natCast_nonneg H]) (hn i))
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  calc |β - ∑ i, c i * (q i : ℤ) ^ n i|
      ≤ |β| + |∑ i, c i * (q i : ℤ) ^ n i| := abs_sub _ _
    _ ≤ |β| + ∑ i, |c i * (q i : ℤ) ^ n i| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (H : ℤ) + ∑ _i : Fin s, ((H : ℤ) + 1) * ((H : ℤ) + 1) ^ E := by
        gcongr with i; exact w220495 i
    _ ≤ (H : ℤ) + 1 + s * ((H : ℤ) + 1) * ((H : ℤ) + 1) ^ E := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        linarith

theorem w864023 (A : ℕ → ℕ) : w291862 A := by
  intro w388331 w493687 s L D H q C C' b hq w006533 hC hC' hb n z w050337
  obtain ⟨n', z₁, w417855, hn'⟩ := w388331 s L D H q C C' b hq w006533 hC hC' hb n z w050337
  obtain ⟨-, -, -, -, -, -, hbound⟩ := w493687 L D H C' hC'
  let w : Fin L → ℤ := fun r => b r - ∑ i, C r i * (q i : ℤ) ^ n' i
  have hwz : ∀ r, ∑ d, C' r d * z₁ d = w r := fun r => by
    have := w417855 r
    simp only [w]
    linarith
  have w293587 : ∀ r, |w r| ≤ (w577844 A s L H : ℤ) := fun r => by
    have := w150120 H (w942959 A s L H) q (C r) (b r) n' w006533 (hC r) (hb r) hn'
    simp only [w, w577844]
    push_cast
    exact this
  obtain ⟨z', hz', w876218⟩ := hbound w (w577844 A s L H) w293587 ⟨z₁, hwz⟩
  refine ⟨n', z', fun r => ?_, fun i => (hn' i).trans ?_, fun d => (w876218 d).trans ?_⟩
  · have := hz' r
    simp only [w] at this
    linarith
  · unfold w451601
    omega
  · have hle : w776621 L H + L * w776621 L H * (w577844 A s L H + D * (H + 1) *
        w776621 L H) ≤ w451601 A s L D H := by
      unfold w451601
      rw [add_assoc]
      exact Nat.le_add_left _ _
    exact_mod_cast hle

end w439130.v447140.v804606
