module
public import Mathlib

@[expose] public section

open scoped BigOperators
namespace w883580.Field.v690086.w053514

theorem w276996 {k c : ℕ} (hc : 1 ≤ c) (hk : 0 < k) {Ps : Finset Nat.Primes} {sh : Nat.Primes → ℝ}
    {r n E hi : Fin k → ℝ} {s : Fin k → Nat.Primes → ℝ} {f : Nat.Primes → ℝ}
    {w568087 a m ℓ β T η K z lq d ce w809109 w231127 w183586 w900349 X Y : ℝ}
    (hℓ : 2 ≤ ℓ) (w364097 : ℓ ≤ m) (hκ : m / ℓ ^ c ≤ w568087) (ha : 0 < a) (hβ : 0 < β) (w524668 : β ≤ a)
    (w459353 : m ≤ T) (hr : ∀ α, 1 / 2 ≤ r α ∧ r α ≤ 2) (hn : ∀ α, 0 ≤ n α ∧ n α ≤ 2 * m)
    (hnr : ∑ α, r α * n α ≤ 4 * (∑ α, r α) * w568087 + k * ℓ ^ c)
    (hE : ∀ α, 0 ≤ E α ∧ E α ≤ c * a / m) (hhi : ∀ α, 0 ≤ hi α ∧ hi α ≤ c * a / m)
    (hs : ∀ α Q, 0 ≤ s α Q ∧ s α Q ≤ 2 * m * a / ((Q : ℕ) : ℝ)) (w800729 : ∀ Q, 0 ≤ sh Q ∧ sh Q ≤ 1)
    (hη : 0 ≤ η) (w523214 : η * m ≤ 1) (hK : 0 ≤ K) (w491383 : K * η ≤ 2 * ℓ) (w333658 : 0 ≤ z) (w172296 : z ≤ m * ℓ ^ 3)
    (hd : 1 ≤ d) (w881253 : 0 ≤ lq) (hlq : lq ≤ 2 * ℓ) (hce : 0 ≤ ce) (w628739 : 0 ≤ w809109) (w916902 : w809109 ≤ ℓ)
    (w048902 : 0 ≤ w900349) (w160814 : w900349 ≤ m * ℓ ^ 2)
    (hS0 : ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) ≤ 2 * T)
    (hS1 : ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ) ≤ 2 * ℓ + 2)
    (hDA : w231127 ≤ ∑ α, r α * a * (w900349 + (n α + 1) * lq / d + (2 * ce + 3) * ℓ) + k * a * ℓ ^ c)
    (w634891 : w183586 ≤ k * a * ℓ ^ c)
    (w036682 : (∑ α, r α) * w568087 * a * ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * f Q -
        ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * (∑ α, (4 * n α * E α / ((Q : ℕ) : ℝ) +
          β / T * Real.log (r α * a / β) + 4 * η * s α Q * (K * η)) +
          (k : ℝ) * (2 * ℓ ^ c + 100) * a / ((Q : ℕ) : ℝ)) ≤
      w231127 + w183586 - (1 - η) * w900349 * ∑ α, (r α * a - hi α) +
        ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * ∑ α, (3 * β / T +
          10 ^ 4 * w809109 ^ 2 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) * Real.sqrt z + 3 * η * s α Q +
          ce * (2 * m) * ℓ * hi α / ((Q : ℕ) : ℝ)) +
        (k : ℝ) * (10 ^ 4 * w809109 ^ 2 * (m ^ 2)⁻¹ * (2 * a) * Real.sqrt z * w900349 + 2 * a + 10 * β))
    (hX : X ≤ ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * f Q + Y) (hY : Y ≤ 200 * c * ℓ / m) :
    X ≤ 4 * lq / d + 10 ^ 7 * (c + ce + 1) ^ 2 * ℓ ^ (2 * c + 8) / m := by
  have hm : 2 ≤ m := hℓ.trans w364097
  have hm0 : 0 < m := by linarith only [hm]
  have hm' : m ≠ 0 := hm0.ne'
  have w404670 : 0 < T := by linarith only [hm, w459353]
  have hT' : T ≠ 0 := w404670.ne'
  have w122429 : 0 < ℓ := by linarith only [hℓ]
  have w109227 : 0 ≤ ℓ := w122429.le
  have w848464 : (1 : ℝ) ≤ ℓ := by linarith only [hℓ]
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have w306636 : (0 : ℝ) < k := by exact_mod_cast hk
  have hQ : ∀ Q : Nat.Primes, 0 < ((Q : ℕ) : ℝ) := fun Q => by exact_mod_cast Q.2.pos
  have w119461 : ∀ Q : Nat.Primes, 0 ≤ Real.log ((Q : ℕ) : ℝ) := fun Q =>
    Real.log_nonneg (by exact_mod_cast Q.2.one_lt.le)
  have hw : ∀ Q : Nat.Primes, 0 ≤ sh Q * Real.log ((Q : ℕ) : ℝ) := fun Q =>
    mul_nonneg (w800729 Q).1 (w119461 Q)
  have w462571 : ℓ ^ (2 * c + 8) = (ℓ ^ c) ^ 2 * ℓ ^ 8 := by rw [pow_add, pow_mul']
  rw [w462571]
  set u := ℓ ^ c with hu
  have hu2 : ℓ ≤ u := by rw [hu]; exact le_self_pow₀ w848464 (by omega)
  have hu0 : 0 < u := by linarith only [hu2, hℓ]
  have hu1 : 1 ≤ u := by linarith only [hu2, hℓ]
  have hsr : (k : ℝ) / 2 ≤ ∑ α, r α := by
    calc (k : ℝ) / 2 = ∑ _α : Fin k, (1 / 2 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun α _ => (hr α).1
  have w181255 : ∑ α, r α ≤ 2 * k := by
    calc ∑ α, r α ≤ ∑ _α : Fin k, (2 : ℝ) := Finset.sum_le_sum fun α _ => (hr α).2
      _ = 2 * k := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have w094699 : 0 ≤ ∑ α, hi α := Finset.sum_nonneg fun α _ => (hhi α).1
  have w076323 : ∑ α, hi α ≤ k * (c * a / m) := by
    calc ∑ α, hi α ≤ ∑ _α : Fin k, (c * a / m : ℝ) := Finset.sum_le_sum fun α _ => (hhi α).2
      _ = k * (c * a / m) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have w772957 : ∑ α, r α * a * (w900349 + (n α + 1) * lq / d + (2 * ce + 3) * ℓ) =
      a * w900349 * ∑ α, r α + a * (lq / d) * ∑ α, r α * n α + a * (lq / d) * ∑ α, r α +
        a * (2 * ce + 3) * ℓ * ∑ α, r α := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => by ring
  have w802295 : ∑ α, (r α * a - hi α) = (∑ α, r α) * a - ∑ α, hi α := by
    rw [Finset.sum_sub_distrib, Finset.sum_mul]
  set w413510 := ∑ α, r α with w612204
  set w197750 := ∑ α, r α * n α with w047235
  set w842538 := ∑ α, hi α with w199915
  set Sf := ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * f Q with w815666
  have w984207 : 0 < w413510 := by linarith only [hsr, w306636]
  have w336326 : 0 < w568087 := lt_of_lt_of_le (div_pos hm0 hu0) hκ
  have w671926 : 0 < w413510 * w568087 * a := mul_pos (mul_pos w984207 w336326) ha
  have hka : (k : ℝ) * a * m ≤ 2 * u * (w413510 * w568087 * a) := by
    have h1 : m ≤ u * w568087 := by rw [div_le_iff₀ hu0] at hκ; linarith only [hκ]
    have e1 := mul_le_mul_of_nonneg_left h1 w306636.le
    have e2 := mul_le_mul_of_nonneg_right (by linarith only [hsr] : (k : ℝ) ≤ 2 * w413510)
      (mul_pos hu0 w336326).le
    have w694113 : (k : ℝ) * m ≤ 2 * w413510 * (u * w568087) := by linarith only [e1, e2]
    have w033666 := mul_le_mul_of_nonneg_right w694113 ha.le
    linarith only [w033666]
  have hα : ∀ α (Q : Nat.Primes), 4 * n α * E α / ((Q : ℕ) : ℝ) + β / T * Real.log (r α * a / β) +
      4 * η * s α Q * (K * η) ≤ a * (8 * c + 16 * ℓ) / ((Q : ℕ) : ℝ) + 2 * a / T := by
    intro α Q
    have hq := hQ Q
    have hq' := hq.ne'
    obtain ⟨w143865, hn1⟩ := hn α
    obtain ⟨w076856, w400209⟩ := hE α
    obtain ⟨hs0, hs1⟩ := hs α Q
    obtain ⟨hr1, w367731⟩ := hr α
    have t1 : 4 * n α * E α ≤ 8 * c * a := by
      have h := mul_le_mul hn1 w400209 w076856 (by linarith only [hm0])
      have e : 2 * m * (c * a / m) = 2 * c * a := by field_simp
      linarith only [h, e]
    have w368369 : 4 * n α * E α / ((Q : ℕ) : ℝ) ≤ 8 * c * a / ((Q : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right t1 hq.le
    have t2 : β / T * Real.log (r α * a / β) ≤ 2 * a / T := by
      have hr0 : 0 < r α := by linarith only [hr1]
      have hx : 0 < r α * a / β := div_pos (mul_pos hr0 ha) hβ
      have hl : Real.log (r α * a / β) ≤ r α * a / β := by
        have := Real.log_le_sub_one_of_pos hx; linarith only [this]
      have h := mul_le_mul_of_nonneg_left hl (div_nonneg hβ.le w404670.le)
      have e : β / T * (r α * a / β) = r α * a / T := by field_simp
      have e2 : r α * a / T ≤ 2 * a / T :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right w367731 ha.le) w404670.le
      linarith only [h, e, e2]
    have w823203 : 4 * η * s α Q * (K * η) ≤ 16 * ℓ * a / ((Q : ℕ) : ℝ) := by
      have w710031 : 0 ≤ 4 * η := by linarith only [hη]
      have hb : 0 ≤ 4 * η * (2 * m * a / ((Q : ℕ) : ℝ)) :=
        mul_nonneg w710031 (div_nonneg (by have := mul_pos hm0 ha; linarith only [this]) hq.le)
      have h1 : 4 * η * s α Q * (K * η) ≤ 4 * η * (2 * m * a / ((Q : ℕ) : ℝ)) * (2 * ℓ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hs1 w710031) w491383 (mul_nonneg hK hη) hb
      have e : 4 * η * (2 * m * a / ((Q : ℕ) : ℝ)) * (2 * ℓ) = 16 * ℓ * a / ((Q : ℕ) : ℝ) * (η * m) := by
        field_simp; ring
      have h2 : 16 * ℓ * a / ((Q : ℕ) : ℝ) * (η * m) ≤ 16 * ℓ * a / ((Q : ℕ) : ℝ) :=
        mul_le_of_le_one_right (div_nonneg (by have := mul_pos w122429 ha; linarith only [this]) hq.le) w523214
      linarith only [h1, e, h2]
    have w694113 : a * (8 * c + 16 * ℓ) / ((Q : ℕ) : ℝ) = 8 * c * a / ((Q : ℕ) : ℝ) + 16 * ℓ * a / ((Q : ℕ) : ℝ) := by
      ring
    linarith only [w368369, t2, w823203, w694113]
  have w189319 : ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * (∑ α, (4 * n α * E α / ((Q : ℕ) : ℝ) +
          β / T * Real.log (r α * a / β) + 4 * η * s α Q * (K * η)) +
          (k : ℝ) * (2 * u + 100) * a / ((Q : ℕ) : ℝ)) ≤
      k * a * (8 * c + 16 * ℓ + 2 * u + 100) * (2 * ℓ + 2) + 4 * k * a := by
    have hper : ∀ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * (∑ α, (4 * n α * E α / ((Q : ℕ) : ℝ) +
          β / T * Real.log (r α * a / β) + 4 * η * s α Q * (K * η)) +
          (k : ℝ) * (2 * u + 100) * a / ((Q : ℕ) : ℝ)) ≤
        k * a * (8 * c + 16 * ℓ + 2 * u + 100) * (sh Q * Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ)) +
          2 * k * a / T * (sh Q * Real.log ((Q : ℕ) : ℝ)) := by
      intro Q _
      have hsum := Finset.sum_le_sum (fun α (_ : α ∈ Finset.univ) => hα α Q)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      refine le_trans (mul_le_mul_of_nonneg_left (c := (k : ℝ) * (a * (8 * c + 16 * ℓ) / ((Q : ℕ) : ℝ) +
        2 * a / T) + (k : ℝ) * (2 * u + 100) * a / ((Q : ℕ) : ℝ)) ?_ (hw Q)) (le_of_eq ?_)
      · linarith only [hsum]
      · ring
    calc _ ≤ ∑ Q ∈ Ps, (k * a * (8 * c + 16 * ℓ + 2 * u + 100) *
            (sh Q * Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ)) +
          2 * k * a / T * (sh Q * Real.log ((Q : ℕ) : ℝ))) := Finset.sum_le_sum hper
      _ = k * a * (8 * c + 16 * ℓ + 2 * u + 100) *
            ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ) +
          2 * k * a / T * ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ k * a * (8 * c + 16 * ℓ + 2 * u + 100) * (2 * ℓ + 2) + 2 * k * a / T * (2 * T) := by
        have w827738 : 0 ≤ (k : ℝ) * a := (mul_pos w306636 ha).le
        have hC : 0 ≤ (k : ℝ) * a * (8 * c + 16 * ℓ + 2 * u + 100) :=
          mul_nonneg w827738 (by linarith only [hc0, w122429, hu0])
        exact add_le_add (mul_le_mul_of_nonneg_left hS1 hC)
          (mul_le_mul_of_nonneg_left hS0 (div_nonneg (by linarith only [w827738]) w404670.le))
      _ = _ := by field_simp <;> ring
  have hsq : Real.sqrt z ≤ m * ℓ ^ 2 := by
    have h4 : 4 ≤ m * ℓ := by nlinarith only [hm, hℓ]
    have e : 0 ≤ m * ℓ ^ 3 * (m * ℓ - 1) :=
      mul_nonneg (mul_nonneg hm0.le (pow_nonneg w109227 3)) (by linarith only [h4])
    have h : z ≤ (m * ℓ ^ 2) ^ 2 := by nlinarith only [w172296, e]
    calc Real.sqrt z ≤ Real.sqrt ((m * ℓ ^ 2) ^ 2) := Real.sqrt_le_sqrt h
      _ = m * ℓ ^ 2 := Real.sqrt_sq (mul_pos hm0 (pow_pos w122429 2)).le
  have w147230 : w809109 ^ 2 ≤ ℓ ^ 2 := pow_le_pow_left₀ w628739 w916902 2
  have hB0 : 0 ≤ 2 * 10 ^ 4 * ℓ ^ 4 + 6 + 2 * c * ce * ℓ := by
    have h1 := mul_nonneg (mul_nonneg hc0 hce) w109227
    have h2 := pow_nonneg w109227 4
    linarith only [h1, h2]
  have hβ' : ∀ α (Q : Nat.Primes), 3 * β / T +
      10 ^ 4 * w809109 ^ 2 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) * Real.sqrt z + 3 * η * s α Q +
      ce * (2 * m) * ℓ * hi α / ((Q : ℕ) : ℝ) ≤
      3 * β / T + a * (2 * 10 ^ 4 * ℓ ^ 4 + 6 + 2 * c * ce * ℓ) / ((Q : ℕ) : ℝ) := by
    intro α Q
    have hq := hQ Q
    have hq' := hq.ne'
    obtain ⟨hs0, hs1⟩ := hs α Q
    obtain ⟨w186826, w008492⟩ := hhi α
    have w597482 : 0 ≤ (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) :=
      mul_nonneg (inv_nonneg.2 (sq_nonneg m))
        (div_nonneg (by have := mul_pos hm0 ha; linarith only [this]) hq.le)
    have t1 : 10 ^ 4 * w809109 ^ 2 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) * Real.sqrt z ≤
        2 * 10 ^ 4 * ℓ ^ 4 * a / ((Q : ℕ) : ℝ) := by
      have h1 : 10 ^ 4 * w809109 ^ 2 * ((m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ))) * Real.sqrt z ≤
          10 ^ 4 * ℓ ^ 2 * ((m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ))) * (m * ℓ ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [w147230]) w597482) hsq (Real.sqrt_nonneg z)
          (mul_nonneg (by positivity) w597482)
      have e : 10 ^ 4 * ℓ ^ 2 * ((m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ))) * (m * ℓ ^ 2) =
          2 * 10 ^ 4 * ℓ ^ 4 * a / ((Q : ℕ) : ℝ) := by field_simp <;> ring
      calc _ = 10 ^ 4 * w809109 ^ 2 * ((m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ))) * Real.sqrt z := by ring
        _ ≤ _ := h1
        _ = _ := e
    have t2 : 3 * η * s α Q ≤ 6 * a / ((Q : ℕ) : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hs1 (by linarith only [hη] : (0 : ℝ) ≤ 3 * η)
      have e : 3 * η * (2 * m * a / ((Q : ℕ) : ℝ)) = 6 * a / ((Q : ℕ) : ℝ) * (η * m) := by ring
      have h2 : 6 * a / ((Q : ℕ) : ℝ) * (η * m) ≤ 6 * a / ((Q : ℕ) : ℝ) :=
        mul_le_of_le_one_right (div_nonneg (by linarith only [ha]) hq.le) w523214
      linarith only [h, e, h2]
    have w823203 : ce * (2 * m) * ℓ * hi α / ((Q : ℕ) : ℝ) ≤ 2 * c * ce * ℓ * a / ((Q : ℕ) : ℝ) := by
      have h0 : 0 ≤ ce * (2 * m) * ℓ := mul_nonneg (mul_nonneg hce (by linarith only [hm0])) w109227
      have h := mul_le_mul_of_nonneg_left w008492 h0
      have e : ce * (2 * m) * ℓ * (c * a / m) = 2 * c * ce * ℓ * a := by field_simp <;> ring
      exact div_le_div_of_nonneg_right (by linarith only [h, e]) hq.le
    have w694113 : a * (2 * 10 ^ 4 * ℓ ^ 4 + 6 + 2 * c * ce * ℓ) / ((Q : ℕ) : ℝ) =
        2 * 10 ^ 4 * ℓ ^ 4 * a / ((Q : ℕ) : ℝ) + 6 * a / ((Q : ℕ) : ℝ) +
          2 * c * ce * ℓ * a / ((Q : ℕ) : ℝ) := by ring
    linarith only [t1, t2, w823203, w694113]
  have w686054 : ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * ∑ α, (3 * β / T +
          10 ^ 4 * w809109 ^ 2 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) * Real.sqrt z + 3 * η * s α Q +
          ce * (2 * m) * ℓ * hi α / ((Q : ℕ) : ℝ)) ≤
      6 * k * β + k * a * (2 * 10 ^ 4 * ℓ ^ 4 + 6 + 2 * c * ce * ℓ) * (2 * ℓ + 2) := by
    have hper : ∀ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * ∑ α, (3 * β / T +
          10 ^ 4 * w809109 ^ 2 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) * Real.sqrt z + 3 * η * s α Q +
          ce * (2 * m) * ℓ * hi α / ((Q : ℕ) : ℝ)) ≤
        3 * k * β / T * (sh Q * Real.log ((Q : ℕ) : ℝ)) +
          k * a * (2 * 10 ^ 4 * ℓ ^ 4 + 6 + 2 * c * ce * ℓ) *
            (sh Q * Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ)) := by
      intro Q _
      have hsum := Finset.sum_le_sum (fun α (_ : α ∈ Finset.univ) => hβ' α Q)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      refine le_trans (mul_le_mul_of_nonneg_left hsum (hw Q)) (le_of_eq ?_)
      ring
    calc _ ≤ ∑ Q ∈ Ps, (3 * k * β / T * (sh Q * Real.log ((Q : ℕ) : ℝ)) +
          k * a * (2 * 10 ^ 4 * ℓ ^ 4 + 6 + 2 * c * ce * ℓ) *
            (sh Q * Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ))) := Finset.sum_le_sum hper
      _ = 3 * k * β / T * ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) +
          k * a * (2 * 10 ^ 4 * ℓ ^ 4 + 6 + 2 * c * ce * ℓ) *
            ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 3 * k * β / T * (2 * T) + k * a * (2 * 10 ^ 4 * ℓ ^ 4 + 6 + 2 * c * ce * ℓ) * (2 * ℓ + 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hS0
            (div_nonneg (by have := mul_pos w306636 hβ; linarith only [this]) w404670.le))
          (mul_le_mul_of_nonneg_left hS1 (mul_nonneg (mul_pos w306636 ha).le hB0))
      _ = _ := by field_simp <;> ring
  have w340959 : (k : ℝ) * (10 ^ 4 * w809109 ^ 2 * (m ^ 2)⁻¹ * (2 * a) * Real.sqrt z * w900349 + 2 * a + 10 * β) ≤
      k * a * (2 * 10 ^ 4 * ℓ ^ 6 + 12) := by
    have w019127 : 0 ≤ (m ^ 2)⁻¹ * (2 * a) := mul_nonneg (inv_nonneg.2 (sq_nonneg m)) (by linarith only [ha])
    have h1 : 10 ^ 4 * w809109 ^ 2 * ((m ^ 2)⁻¹ * (2 * a)) * Real.sqrt z ≤
        10 ^ 4 * ℓ ^ 2 * ((m ^ 2)⁻¹ * (2 * a)) * (m * ℓ ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [w147230]) w019127) hsq (Real.sqrt_nonneg z)
        (mul_nonneg (by positivity) w019127)
    have h2 := mul_le_mul h1 w160814 w048902
      (mul_nonneg (mul_nonneg (by positivity) w019127) (mul_nonneg hm0.le (sq_nonneg ℓ)))
    have e : 10 ^ 4 * ℓ ^ 2 * ((m ^ 2)⁻¹ * (2 * a)) * (m * ℓ ^ 2) * (m * ℓ ^ 2) = 2 * 10 ^ 4 * a * ℓ ^ 6 := by
      field_simp <;> ring
    have e2 : 10 ^ 4 * w809109 ^ 2 * (m ^ 2)⁻¹ * (2 * a) * Real.sqrt z * w900349 =
        10 ^ 4 * w809109 ^ 2 * ((m ^ 2)⁻¹ * (2 * a)) * Real.sqrt z * w900349 := by ring
    have h3 : 10 ^ 4 * w809109 ^ 2 * (m ^ 2)⁻¹ * (2 * a) * Real.sqrt z * w900349 + 2 * a + 10 * β ≤
        a * (2 * 10 ^ 4 * ℓ ^ 6 + 12) := by linarith only [h2, e, e2, w524668]
    have := mul_le_mul_of_nonneg_left h3 w306636.le
    linarith only [this]
  have w668771 : w231127 + w183586 - (1 - η) * w900349 * ∑ α, (r α * a - hi α) ≤
      4 * (w413510 * w568087 * a) * (lq / d) +
        k * a * (2 * ℓ ^ 2 + c * ℓ ^ 2 + 2 * ℓ * (u + 2) + 2 * (2 * ce + 3) * ℓ + 2 * u) := by
    rw [w802295]
    have w670165 : η * w900349 ≤ ℓ ^ 2 := by
      have h := mul_le_mul_of_nonneg_left w160814 hη
      have h2 := mul_le_mul_of_nonneg_right w523214 (sq_nonneg ℓ)
      linarith only [h, h2]
    have w880789 : a * w413510 ≤ 2 * k * a := by
      have := mul_le_mul_of_nonneg_left w181255 ha.le; linarith only [this]
    have w674330 : η * w900349 * (a * w413510) ≤ ℓ ^ 2 * (2 * k * a) :=
      mul_le_mul w670165 w880789 (mul_nonneg ha.le w984207.le) (sq_nonneg ℓ)
    have w399631 : (1 - η) * w900349 * w842538 ≤ k * c * a * ℓ ^ 2 := by
      have h := mul_le_mul w160814 w076323 w094699 (mul_nonneg hm0.le (sq_nonneg ℓ))
      have e : m * ℓ ^ 2 * (k * (c * a / m)) = k * c * a * ℓ ^ 2 := by field_simp <;> ring
      have h3 : 0 ≤ η * (w900349 * w842538) := mul_nonneg hη (mul_nonneg w048902 w094699)
      linarith only [h, e, h3]
    have hqd0 : 0 ≤ lq / d := div_nonneg w881253 (by linarith only [hd])
    have w146431 : lq / d ≤ 2 * ℓ := (div_le_self w881253 hd).trans hlq
    have w514551 : a * (lq / d) * w197750 + a * (lq / d) * w413510 ≤
        4 * (w413510 * w568087 * a) * (lq / d) + 2 * ℓ * (k * a * (u + 2)) := by
      have h0 : 0 ≤ a * (lq / d) := mul_nonneg ha.le hqd0
      have hs' : w197750 + w413510 ≤ 4 * w413510 * w568087 + k * u + 2 * k := by linarith only [hnr, w181255]
      have h := mul_le_mul_of_nonneg_left hs' h0
      have h2 : lq / d * (k * a * (u + 2)) ≤ 2 * ℓ * (k * a * (u + 2)) :=
        mul_le_mul_of_nonneg_right w146431 (mul_nonneg (mul_pos w306636 ha).le (by linarith only [hu0]))
      linarith only [h, h2]
    have w532452 : a * (2 * ce + 3) * ℓ * w413510 ≤ a * (2 * ce + 3) * ℓ * (2 * k) :=
      mul_le_mul_of_nonneg_left w181255 (mul_nonneg (mul_nonneg ha.le (by linarith only [hce])) w109227)
    linarith only [hDA, w772957, w634891, w674330, w399631, w514551, w532452]
  have w821773 : 1 ≤ (c : ℝ) + ce + 1 := by linarith only [hc0, hce]
  obtain ⟨w171972, w221389⟩ : ∃ w171972 : ℝ, w171972 = ((c : ℝ) + ce + 1) ^ 2 := ⟨_, rfl⟩
  rw [← w221389]
  have w491196 : (c : ℝ) + ce + 1 ≤ w171972 := by rw [w221389]; nlinarith only [w821773]
  have w743422 : (c : ℝ) ≤ w171972 := by linarith only [w491196, hce]
  have w195387 : ce ≤ w171972 := by linarith only [w491196, hc0]
  have w055202 : (1 : ℝ) ≤ w171972 := by linarith only [w491196, hc0, hce]
  have w740227 : (c : ℝ) * ce ≤ w171972 := by
    rw [w221389, sq]
    exact mul_le_mul (by linarith only [hce]) (by linarith only [hc0]) hce (by linarith only [w821773])
  have p1 : ℓ ≤ ℓ ^ 6 := le_self_pow₀ w848464 (by norm_num)
  have p2 : ℓ ^ 2 ≤ ℓ ^ 6 := pow_le_pow_right₀ w848464 (by norm_num)
  have w182631 : ℓ ^ 4 ≤ ℓ ^ 6 := pow_le_pow_right₀ w848464 (by norm_num)
  have w682313 : ℓ ^ 5 ≤ ℓ ^ 6 := pow_le_pow_right₀ w848464 (by norm_num)
  have p0 : 1 ≤ ℓ ^ 6 := one_le_pow₀ w848464
  have key : ∀ x y w : ℝ, 0 ≤ x → x ≤ w171972 → 0 ≤ y → y ≤ u → 0 ≤ w → w ≤ ℓ ^ 6 →
      0 ≤ x * y * w ∧ x * y * w ≤ w171972 * u * ℓ ^ 6 := fun x y w hx hX hy hY hw' hW =>
    ⟨mul_nonneg (mul_nonneg hx hy) hw',
      mul_le_mul (mul_le_mul hX hY hy (by linarith only [w055202])) hW hw'
        (mul_nonneg (by linarith only [w055202]) hu0.le)⟩
  have w079641 := pow_nonneg w109227 2
  obtain ⟨w453613, w900813⟩ := key 1 1 1 zero_le_one w055202 zero_le_one hu1 zero_le_one p0
  obtain ⟨w519659, w076829⟩ := key c 1 1 hc0 w743422 zero_le_one hu1 zero_le_one p0
  obtain ⟨w834136, w500168⟩ := key ce 1 ℓ hce w195387 zero_le_one hu1 w109227 p1
  obtain ⟨w374088, w468014⟩ := key c 1 ℓ hc0 w743422 zero_le_one hu1 w109227 p1
  obtain ⟨w730889, w305025⟩ := key 1 1 ℓ zero_le_one w055202 zero_le_one hu1 w109227 p1
  obtain ⟨w496955, w992389⟩ := key 1 1 (ℓ ^ 2) zero_le_one w055202 zero_le_one hu1 w079641 p2
  obtain ⟨w685400, w507687⟩ := key 1 u ℓ zero_le_one w055202 hu0.le le_rfl w109227 p1
  obtain ⟨w707364, w554156⟩ := key 1 u 1 zero_le_one w055202 hu0.le le_rfl zero_le_one p0
  obtain ⟨w675901, w700805⟩ := key 1 1 (ℓ ^ 4) zero_le_one w055202 zero_le_one hu1 (pow_nonneg w109227 4) w182631
  obtain ⟨w528903, w042534⟩ := key 1 1 (ℓ ^ 5) zero_le_one w055202 zero_le_one hu1 (pow_nonneg w109227 5) w682313
  obtain ⟨w916575, w984582⟩ := key 1 1 (ℓ ^ 6) zero_le_one w055202 zero_le_one hu1 (pow_nonneg w109227 6) le_rfl
  obtain ⟨w173650, w236914⟩ := key (c * ce) 1 (ℓ ^ 2) (mul_nonneg hc0 hce) w740227 zero_le_one hu1 w079641 p2
  obtain ⟨w464162, w296519⟩ := key (c * ce) 1 ℓ (mul_nonneg hc0 hce) w740227 zero_le_one hu1 w109227 p1
  obtain ⟨w870427, w163322⟩ := key c 1 (ℓ ^ 2) hc0 w743422 zero_le_one hu1 w079641 p2
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (8 * c + 16 * ℓ + 2 * u + 100) * (2 * ℓ + 2) + 4 +
      (6 + (2 * 10 ^ 4 * ℓ ^ 4 + 6 + 2 * c * ce * ℓ) * (2 * ℓ + 2)) + (2 * 10 ^ 4 * ℓ ^ 6 + 12) +
      (2 * ℓ ^ 2 + c * ℓ ^ 2 + 2 * ℓ * (u + 2) + 2 * (2 * ce + 3) * ℓ + 2 * u) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by
    rw [hP]
    linarith only [w453613, w519659, w834136, w374088, w730889, w496955, w685400, w707364, w675901, w528903, w916575, w173650, w464162, w870427]
  have w755951 : P ≤ 2 * 10 ^ 5 * (w171972 * u * ℓ ^ 6) := by
    rw [hP]
    linarith only [w453613, w519659, w834136, w374088, w730889, w496955, w685400, w707364, w675901, w528903, w916575, w173650, w464162, w870427,
      w900813, w076829, w500168, w468014, w305025, w992389, w507687, w554156, w700805, w042534, w984582, w236914, w296519, w163322]
  have w430589 : w413510 * w568087 * a * Sf ≤ 4 * (w413510 * w568087 * a) * (lq / d) + k * a * P := by
    have w777486 : (k : ℝ) * β ≤ k * a := mul_le_mul_of_nonneg_left w524668 w306636.le
    rw [hP]
    linarith only [w036682, w189319, w686054, w340959, w668771, w777486]
  have w524348 : Sf ≤ 4 * (lq / d) + 2 * u * P / m := by
    have h1 : (k : ℝ) * a * P ≤ w413510 * w568087 * a * (2 * u * P / m) := by
      rw [show w413510 * w568087 * a * (2 * u * P / m) = 2 * u * (w413510 * w568087 * a) * P / m by ring, le_div_iff₀ hm0]
      have := mul_le_mul_of_nonneg_right hka hP0
      linarith only [this]
    have h2 : w413510 * w568087 * a * Sf ≤ w413510 * w568087 * a * (4 * (lq / d) + 2 * u * P / m) := by
      linarith only [w430589, h1]
    exact le_of_mul_le_mul_left h2 w671926
  have hnum : 2 * u * P + 200 * c * ℓ ≤ 10 ^ 7 * w171972 * (u ^ 2 * ℓ ^ 8) := by
    have w547309 : 0 ≤ w171972 * u * ℓ ^ 6 := mul_nonneg (mul_nonneg (by linarith only [w055202]) hu0.le) (pow_nonneg w109227 6)
    have w527015 : w171972 * u * ℓ ^ 6 ≤ w171972 * u * ℓ ^ 6 * u := le_mul_of_one_le_right w547309 hu1
    have w470346 : w171972 * u * ℓ ^ 6 * u ≤ w171972 * u * ℓ ^ 6 * u * ℓ ^ 2 :=
      le_mul_of_one_le_right (mul_nonneg w547309 hu0.le) (one_le_pow₀ w848464)
    have w974735 : 2 * u * P ≤ 2 * u * (2 * 10 ^ 5 * (w171972 * u * ℓ ^ 6)) :=
      mul_le_mul_of_nonneg_left w755951 (by linarith only [hu0])
    linarith only [w974735, w527015, w470346, w468014, w547309]
  have e1 : 4 * lq / d = 4 * (lq / d) := by ring
  have e2 : 2 * u * P / m + 200 * c * ℓ / m = (2 * u * P + 200 * c * ℓ) / m := by ring
  have h3 : (2 * u * P + 200 * c * ℓ) / m ≤ 10 ^ 7 * w171972 * (u ^ 2 * ℓ ^ 8) / m :=
    div_le_div_of_nonneg_right hnum hm0.le
  linarith only [hX, hY, w524348, e1, e2, h3]

end w883580.Field.v690086.w053514
