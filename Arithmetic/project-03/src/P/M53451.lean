module
public import P.M53251

@[expose] public section

namespace w439130.v447140.w851393

theorem w580432 (c E T : ℕ) (h : c * T ≤ E) :
    2 * ((∑ j ∈ Finset.range (T + 1), (E - c * j) : ℕ) : ℤ) = (T + 1) * (2 * E - c * T) := by
  induction T with
  | zero => simp
  | succ T ih =>
    have h' : c * T ≤ E := le_trans (Nat.mul_le_mul_left c (Nat.le_succ T)) h
    rw [Finset.sum_range_succ, Nat.cast_add, mul_add, ih h', Nat.cast_sub h]
    push_cast
    ring

theorem w076253 (w575517 : w516981) (w950383 : w157103) (w751400 : w293752) (w920597 : w794096) : w533093 := by
  intro p _ a b E T r h om δ i Q ha hb w539633 hQ w795580 w337249 hiso hs w286148
  have hD := w575517 p b T Q hb w539633 hQ w795580 w337249
  obtain ⟨w, w931826, w500811⟩ := w751400 p a b E T Q hiso
  let S : Fin r → ℕ := fun s => ∑ j ∈ Finset.range (T + 1), (i s - p * j)
  let m : Fin r → ℕ := fun s => S s - T * (T + 1) / 2
  have hdvd : ∀ s, h s ^ m s ∣ (v778588 p b T Q).det := by
    intro s
    by_cases hc : T * (T + 1) / 2 ≤ S s
    · exact w950383 p a b T (i s) (m s) (h s) (om s) Q (hs s).2.1 w795580.le (hs s).2.2 (Nat.sub_add_cancel hc).le
    · have h0 : m s = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hc)
      rw [h0, pow_zero]
      exact one_dvd _
  have hwt := w920597 p a b w r (v778588 p b T Q).det h δ m ha hb hD w931826 (fun s => ⟨(hs s).1, hdvd s⟩) w286148
  have hE : p * (a + b) * T ≤ E := by
    by_contra hlt
    have h0 := (hiso T).2 (not_le.mp hlt)
    rw [← w795580] at h0
    exact hQ (Polynomial.leadingCoeff_eq_zero.mp h0)
  have hper : ∀ s, (δ s : ℤ) * (2 * ∑ j ∈ Finset.range (T + 1), ((i s - p * j : ℕ) : ℤ) - T * (T + 1)) ≤
      2 * ((δ s * m s : ℕ) : ℤ) := by
    intro s
    have w000881 : T * (T + 1) / 2 * 2 = T * (T + 1) := Nat.div_two_mul_two_of_even (Nat.even_mul_succ_self T)
    have h1 : 2 * S s ≤ 2 * m s + T * (T + 1) := by
      show 2 * S s ≤ 2 * (S s - T * (T + 1) / 2) + T * (T + 1)
      generalize T * (T + 1) = K at w000881 ⊢
      omega
    have h2 : 2 * (S s : ℤ) ≤ 2 * (m s : ℤ) + T * (T + 1) := by exact_mod_cast h1
    have hS : ∑ j ∈ Finset.range (T + 1), ((i s - p * j : ℕ) : ℤ) = ((S s : ℕ) : ℤ) := (Nat.cast_sum _ _).symm
    rw [hS]
    push_cast
    have hδ : (0 : ℤ) ≤ δ s := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left (show 2 * (S s : ℤ) - T * (T + 1) ≤ 2 * (m s : ℤ) by linarith) hδ]
  calc ∑ s, (δ s : ℤ) * (2 * ∑ j ∈ Finset.range (T + 1), ((i s - p * j : ℕ) : ℤ) - T * (T + 1))
      ≤ ∑ s, 2 * ((δ s * m s : ℕ) : ℤ) := Finset.sum_le_sum fun s _ => hper s
    _ = 2 * ((∑ s, δ s * m s : ℕ) : ℤ) := by rw [Nat.cast_sum, Finset.mul_sum]
    _ ≤ 2 * (w : ℤ) := by exact_mod_cast Nat.mul_le_mul_left 2 hwt
    _ ≤ 2 * ((∑ j ∈ Finset.range (T + 1), (E - p * (a + b) * j) : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_le_mul_left 2 w500811
    _ = (T + 1) * (2 * E - p * (a + b) * T) := by
      rw [w580432 _ _ _ hE]
      push_cast
      ring

end w439130.v447140.w851393
