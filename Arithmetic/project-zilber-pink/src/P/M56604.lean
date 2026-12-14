module
public import Mathlib

@[expose] public section

open scoped BigOperators
namespace w883580.w074066

theorem w573690 {k c : ℕ} (hc : 1 ≤ c) (hk : 0 < k) {Ps : Finset Nat.Primes}
    {r n E : Fin k → ℝ} {s : Fin k → Nat.Primes → ℝ} {f : Nat.Primes → ℝ}
    {w568087 a m ℓ β T η K z w670658 w231127 w183586 X Y : ℝ}
    (hℓ : 2 ≤ ℓ) (w364097 : ℓ ≤ m) (hκ : m / ℓ ^ c ≤ w568087) (ha : 0 < a) (hβ : 0 < β) (w524668 : β ≤ a)
    (w459353 : m ≤ T) (hr : ∀ α, 1 / 2 ≤ r α ∧ r α ≤ 2) (hn : ∀ α, 0 ≤ n α ∧ n α ≤ 2 * m)
    (hE : ∀ α, 0 ≤ E α ∧ E α ≤ c * a / m) (hs : ∀ α Q, 0 ≤ s α Q ∧ s α Q ≤ 2 * m * a / ((Q : ℕ) : ℝ))
    (hη : 0 ≤ η) (w523214 : η * m ≤ 1) (hK : 0 ≤ K) (w491383 : K * η ≤ 2 * ℓ) (w172296 : z ≤ m * ℓ ^ 2)
    (hS0 : ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) ≤ 2 * T)
    (hS1 : ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ) ≤ 2 * ℓ + 2)
    (hDA : w231127 ≤ 4 * ((∑ α, r α) * w568087 * a) * (w670658 + 3 / m) + k * a * (4 * ℓ ^ (c + 2)))
    (w634891 : w183586 ≤ k * a * ℓ ^ c)
    (w036682 : (∑ α, r α) * w568087 * a * ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) * f Q -
        ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) * (∑ α, (4 * n α * E α / ((Q : ℕ) : ℝ) +
          β / T * Real.log (r α * a / β) + 4 * η * s α Q * (K * η)) +
          (k : ℝ) * (2 * ℓ ^ c + 100) * a / ((Q : ℕ) : ℝ)) ≤
      w231127 + w183586 + (k : ℝ) * ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) *
          (β / T + 300 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) * Real.sqrt z +
            2 * m * a / ((Q : ℕ) : ℝ) / T) +
        (k : ℝ) * β)
    (hX : X ≤ ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) * f Q + Y) (hY : Y ≤ 48 * c * ℓ / m) :
    X ≤ 4 * w670658 + (5000 + 100 * c) * ℓ ^ (2 * c + 4) / m := by
  have hm : 2 ≤ m := hℓ.trans w364097
  have hm0 : 0 < m := by linarith only [hm]
  have w404670 : 0 < T := by linarith only [hm, w459353]
  have w122429 : 0 < ℓ := by linarith only [hℓ]
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have w306636 : (0 : ℝ) < k := by exact_mod_cast hk
  have hQ : ∀ Q : Nat.Primes, 0 < ((Q : ℕ) : ℝ) := fun Q => by exact_mod_cast Q.2.pos
  have w119461 : ∀ Q : Nat.Primes, 0 ≤ Real.log ((Q : ℕ) : ℝ) := fun Q =>
    Real.log_nonneg (by exact_mod_cast Q.2.one_lt.le)
  have w462571 : ℓ ^ (c + 2) = ℓ ^ c * ℓ ^ 2 := pow_add _ _ _
  have hpow2 : ℓ ^ (2 * c + 4) = (ℓ ^ c * ℓ ^ 2) ^ 2 := by
    rw [show 2 * c + 4 = (c + 2) + (c + 2) by ring, pow_add, w462571]; ring
  rw [w462571] at hDA
  rw [hpow2]
  set u := ℓ ^ c with hu
  have hu2 : ℓ ≤ u := by rw [hu]; exact le_self_pow₀ (by linarith only [hℓ]) (by omega)
  have hu0 : 0 < u := by linarith only [hu2, hℓ]
  have hsr : (k : ℝ) / 2 ≤ ∑ α, r α := by
    calc (k : ℝ) / 2 = ∑ _α : Fin k, (1 / 2 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun α _ => (hr α).1
  have w984207 : 0 < ∑ α, r α := by linarith only [hsr, w306636]
  have w336326 : 0 < w568087 := lt_of_lt_of_le (div_pos hm0 hu0) hκ
  set A := (∑ α, r α) * w568087 * a with hA
  have w671926 : 0 < A := mul_pos (mul_pos w984207 w336326) ha
  have hka : (k : ℝ) * a ≤ 2 * u * A / m := by
    rw [le_div_iff₀ hm0]
    have h1 : m ≤ u * w568087 := by rw [div_le_iff₀ hu0] at hκ; linarith only [hκ]
    have e1 := mul_le_mul_of_nonneg_left h1 w306636.le
    have e2 := mul_le_mul_of_nonneg_right (by linarith only [hsr] : (k : ℝ) ≤ 2 * ∑ α, r α)
      (mul_pos hu0 w336326).le
    have w694113 : (k : ℝ) * m ≤ 2 * (∑ α, r α) * (u * w568087) := by linarith only [e1, e2]
    have w033666 := mul_le_mul_of_nonneg_right w694113 ha.le
    rw [hA]; linarith only [w033666]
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
  have w189319 : ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) * (∑ α, (4 * n α * E α / ((Q : ℕ) : ℝ) +
          β / T * Real.log (r α * a / β) + 4 * η * s α Q * (K * η)) +
          (k : ℝ) * (2 * u + 100) * a / ((Q : ℕ) : ℝ)) ≤
      k * a * (8 * c + 16 * ℓ + 2 * u + 100) * (2 * ℓ + 2) + 4 * k * a := by
    have hper : ∀ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) * (∑ α, (4 * n α * E α / ((Q : ℕ) : ℝ) +
          β / T * Real.log (r α * a / β) + 4 * η * s α Q * (K * η)) +
          (k : ℝ) * (2 * u + 100) * a / ((Q : ℕ) : ℝ)) ≤
        k * a * (8 * c + 16 * ℓ + 2 * u + 100) * (Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ)) +
          2 * k * a / T * Real.log ((Q : ℕ) : ℝ) := by
      intro Q _
      have hsum := Finset.sum_le_sum (fun α (_ : α ∈ Finset.univ) => hα α Q)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      refine le_trans (mul_le_mul_of_nonneg_left (c := (k : ℝ) * (a * (8 * c + 16 * ℓ) / ((Q : ℕ) : ℝ) +
        2 * a / T) + (k : ℝ) * (2 * u + 100) * a / ((Q : ℕ) : ℝ)) ?_ (w119461 Q)) (le_of_eq ?_)
      · linarith only [hsum]
      · ring
    calc _ ≤ ∑ Q ∈ Ps, (k * a * (8 * c + 16 * ℓ + 2 * u + 100) * (Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ)) +
          2 * k * a / T * Real.log ((Q : ℕ) : ℝ)) := Finset.sum_le_sum hper
      _ = k * a * (8 * c + 16 * ℓ + 2 * u + 100) * ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ) +
          2 * k * a / T * ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ k * a * (8 * c + 16 * ℓ + 2 * u + 100) * (2 * ℓ + 2) + 2 * k * a / T * (2 * T) := by
        have w827738 : 0 ≤ (k : ℝ) * a := (mul_pos w306636 ha).le
        have hC : 0 ≤ (k : ℝ) * a * (8 * c + 16 * ℓ + 2 * u + 100) :=
          mul_nonneg w827738 (by linarith only [hc0, w122429, hu0])
        exact add_le_add (mul_le_mul_of_nonneg_left hS1 hC)
          (mul_le_mul_of_nonneg_left hS0 (div_nonneg (by linarith only [w827738]) w404670.le))
      _ = _ := by field_simp; ring
  have hsq : Real.sqrt z ≤ m * ℓ := by
    have h : z ≤ (m * ℓ) ^ 2 := by
      have e : 0 ≤ m * ℓ ^ 2 * (m - 1) :=
        mul_nonneg (mul_nonneg hm0.le (sq_nonneg ℓ)) (by linarith only [hm])
      nlinarith only [w172296, e]
    calc Real.sqrt z ≤ Real.sqrt ((m * ℓ) ^ 2) := Real.sqrt_le_sqrt h
      _ = m * ℓ := Real.sqrt_sq (mul_pos hm0 w122429).le
  have w686054 : ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) *
        (β / T + 300 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) * Real.sqrt z + 2 * m * a / ((Q : ℕ) : ℝ) / T) ≤
      2 * β + (600 * ℓ + 2) * a * (2 * ℓ + 2) := by
    have hper : ∀ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) *
        (β / T + 300 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) * Real.sqrt z + 2 * m * a / ((Q : ℕ) : ℝ) / T) ≤
        β / T * Real.log ((Q : ℕ) : ℝ) + (600 * ℓ + 2) * a * (Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ)) := by
      intro Q _
      have hq := hQ Q
      have hq' := hq.ne'
      have hm' := hm0.ne'
      have t1 : 300 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) * Real.sqrt z ≤ 600 * ℓ * a / ((Q : ℕ) : ℝ) := by
        have h0 : (0 : ℝ) ≤ 300 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) :=
          mul_nonneg (by positivity) (div_nonneg (by have := mul_pos hm0 ha; linarith only [this]) hq.le)
        have h := mul_le_mul_of_nonneg_left hsq h0
        have e : 300 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) * (m * ℓ) = 600 * ℓ * a / ((Q : ℕ) : ℝ) := by
          field_simp; ring
        linarith only [h, e]
      have t2 : 2 * m * a / ((Q : ℕ) : ℝ) / T ≤ 2 * a / ((Q : ℕ) : ℝ) := by
        have e : 2 * m * a / ((Q : ℕ) : ℝ) / T = 2 * a / ((Q : ℕ) : ℝ) * (m / T) := by
          field_simp
        rw [e]
        exact mul_le_of_le_one_right (div_nonneg (by linarith only [ha]) hq.le) (div_le_one_of_le₀ w459353 w404670.le)
      refine le_trans (mul_le_mul_of_nonneg_left (c := β / T + 600 * ℓ * a / ((Q : ℕ) : ℝ) +
        2 * a / ((Q : ℕ) : ℝ)) ?_ (w119461 Q)) (le_of_eq ?_)
      · linarith only [t1, t2]
      · ring
    calc _ ≤ ∑ Q ∈ Ps, (β / T * Real.log ((Q : ℕ) : ℝ) +
          (600 * ℓ + 2) * a * (Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ))) := Finset.sum_le_sum hper
      _ = β / T * ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) +
          (600 * ℓ + 2) * a * ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ β / T * (2 * T) + (600 * ℓ + 2) * a * (2 * ℓ + 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hS0 (div_nonneg hβ.le w404670.le))
          (mul_le_mul_of_nonneg_left hS1 (mul_nonneg (by linarith only [w122429]) ha.le))
      _ = _ := by field_simp
  have w029414 := mul_le_mul_of_nonneg_left w686054 w306636.le
  have w982945 : (k : ℝ) * β ≤ k * a := mul_le_mul_of_nonneg_left w524668 w306636.le
  set w305071 := ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) * f Q with w825365
  have w137697 : A * w305071 ≤ 4 * A * (w670658 + 3 / m) + k * a * ((8 * c + 16 * ℓ + 2 * u + 100) * (2 * ℓ + 2) + 4 +
      4 * (u * ℓ ^ 2) + u + 2 + (600 * ℓ + 2) * (2 * ℓ + 2) + 1) := by
    linarith only [w036682, w189319, hDA, w634891, w029414, w982945]
  have f1 : 2 * ℓ ^ 2 ≤ u * ℓ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith only [hu2, hℓ]) (sq_nonneg ℓ)
  have w085608 : 2 * ℓ ≤ ℓ ^ 2 := by nlinarith only [hℓ]
  have f2 : 4 * ℓ ≤ u * ℓ ^ 2 := by linarith only [f1, w085608]
  have w207706 : 8 ≤ u * ℓ ^ 2 := by linarith only [f2, hℓ]
  have w816711 : u * 4 ≤ u * ℓ ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith only [hℓ]) hu0.le
  have w337210 : u * ℓ * 2 ≤ u * ℓ * ℓ := mul_le_mul_of_nonneg_left hℓ (mul_pos hu0 w122429).le
  have w182488 : (c : ℝ) * (4 * ℓ) ≤ c * (u * ℓ ^ 2) := mul_le_mul_of_nonneg_left f2 hc0
  have w544219 : (c : ℝ) * 8 ≤ c * (u * ℓ ^ 2) := mul_le_mul_of_nonneg_left w207706 hc0
  have w293485 : (8 * c + 16 * ℓ + 2 * u + 100) * (2 * ℓ + 2) + 4 + 4 * (u * ℓ ^ 2) + u + 2 +
      (600 * ℓ + 2) * (2 * ℓ + 2) + 1 ≤ (1011 + 6 * c) * (u * ℓ ^ 2) := by
    linarith only [f1, f2, w207706, w816711, w337210, w182488, w544219]
  have w827738 : 0 ≤ (k : ℝ) * a := (mul_pos w306636 ha).le
  have hB0 : 0 ≤ (1011 + 6 * (c : ℝ)) * (u * ℓ ^ 2) := by positivity
  have h1 := mul_le_mul_of_nonneg_left w293485 w827738
  have h2 := mul_le_mul_of_nonneg_right hka hB0
  have hfin : A * w305071 ≤ A * (4 * w670658 + 12 / m + 2 * u * ((1011 + 6 * c) * (u * ℓ ^ 2)) / m) := by
    have e : 2 * u * A / m * ((1011 + 6 * c) * (u * ℓ ^ 2)) =
        A * (2 * u * ((1011 + 6 * c) * (u * ℓ ^ 2)) / m) := by ring
    have e2 : 4 * A * (w670658 + 3 / m) = A * (4 * w670658 + 12 / m) := by ring
    linarith only [w137697, h1, h2, e, e2]
  have w555793 := le_of_mul_le_mul_left hfin w671926
  have g1 : 4 * (u * (u * ℓ ^ 2)) ≤ (u * ℓ ^ 2) ^ 2 := by
    have h := mul_le_mul_of_nonneg_right (by nlinarith only [hℓ] : (4 : ℝ) ≤ ℓ ^ 2)
      (mul_pos hu0 (mul_pos hu0 (by positivity : (0 : ℝ) < ℓ ^ 2))).le
    have e : ℓ ^ 2 * (u * (u * ℓ ^ 2)) = (u * ℓ ^ 2) ^ 2 := by ring
    linarith only [h, e]
  have g2 := mul_le_mul_of_nonneg_left g1 hc0
  have w731638 : 12 ≤ (u * ℓ ^ 2) ^ 2 := by nlinarith only [w207706]
  have w969539 : ℓ ≤ (u * ℓ ^ 2) ^ 2 := by nlinarith only [f2, w207706, hℓ]
  have w120277 := mul_le_mul_of_nonneg_left w969539 hc0
  have w393090 : 0 ≤ (c : ℝ) * (u * ℓ ^ 2) ^ 2 := by positivity
  have hnum : 12 + 2 * u * ((1011 + 6 * c) * (u * ℓ ^ 2)) + 48 * c * ℓ ≤
      (5000 + 100 * c) * (u * ℓ ^ 2) ^ 2 := by
    linarith only [g1, g2, w731638, w120277, w393090]
  have w157548 := div_le_div_of_nonneg_right hnum hm0.le
  have e : (12 + 2 * u * ((1011 + 6 * c) * (u * ℓ ^ 2)) + 48 * c * ℓ) / m =
      12 / m + 2 * u * ((1011 + 6 * c) * (u * ℓ ^ 2)) / m + 48 * c * ℓ / m := by ring
  linarith only [hX, w555793, hY, w157548, e]


theorem w780370 {k c : ℕ} {r nn : Fin k → ℝ} {a w568087 ℓ lq w670658 m nb : ℝ} (ha : 0 ≤ a)
    (hr : ∀ α, 0 ≤ r α ∧ r α ≤ 2) (hℓ : 2 ≤ ℓ) (w881253 : 0 ≤ lq) (hlq : lq ≤ w670658 + 3 / m) (w634292 : lq ≤ 2 * ℓ)
    (hnb : nb * lq ≤ ℓ ^ (c + 2)) (hn : ∑ α, r α * nn α ≤ (4 * ∑ α, r α) * w568087 + k * ℓ ^ c) (hκ : 0 ≤ w568087) :
    ∑ α, r α * a * ((nn α + nb) * lq) + k * a * ℓ ^ c ≤
      4 * ((∑ α, r α) * w568087 * a) * (w670658 + 3 / m) + k * a * (4 * ℓ ^ (c + 2)) := by
  have e : ∑ α, r α * a * ((nn α + nb) * lq) = a * lq * ∑ α, r α * nn α + a * (nb * lq) * ∑ α, r α := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => by ring
  have w221876 : 0 ≤ ∑ α, r α := Finset.sum_nonneg fun α _ => (hr α).1
  have w043364 : ∑ α, r α ≤ 2 * k := by
    calc ∑ α, r α ≤ ∑ _α : Fin k, (2 : ℝ) := Finset.sum_le_sum fun α _ => (hr α).2
      _ = 2 * k := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have w848464 : 1 ≤ ℓ := by linarith only [hℓ]
  have hp1 : 2 * (ℓ ^ c * ℓ) ≤ ℓ ^ (c + 2) := by
    rw [pow_add, sq]
    have := mul_le_mul_of_nonneg_left (by nlinarith only [hℓ] : 2 * ℓ ≤ ℓ * ℓ) (by positivity : (0 : ℝ) ≤ ℓ ^ c)
    linarith only [this]
  have hp2 : ℓ ^ c ≤ ℓ ^ (c + 2) := pow_le_pow_right₀ w848464 (by omega)
  have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have w789970 : 0 ≤ a * lq := mul_nonneg ha w881253
  have t1 := mul_le_mul_of_nonneg_left hn w789970
  have t2 : a * lq * (k * ℓ ^ c) ≤ k * a * ℓ ^ (c + 2) := by
    have := mul_le_mul_of_nonneg_left w634292 (by positivity : (0 : ℝ) ≤ k * a * ℓ ^ c)
    have h2 := mul_le_mul_of_nonneg_left hp1 (by positivity : (0 : ℝ) ≤ k * a)
    nlinarith only [this, h2]
  have w823203 : a * (nb * lq) * ∑ α, r α ≤ k * a * (2 * ℓ ^ (c + 2)) := by
    have h1 := mul_le_mul_of_nonneg_left hnb ha
    have h2 := mul_le_mul h1 w043364 w221876 (by positivity)
    nlinarith only [h2]
  have w748634 : a * lq * ((4 * ∑ α, r α) * w568087) ≤ 4 * ((∑ α, r α) * w568087 * a) * (w670658 + 3 / m) := by
    have := mul_le_mul_of_nonneg_left hlq (by positivity : (0 : ℝ) ≤ 4 * ((∑ α, r α) * w568087 * a))
    nlinarith only [this]
  have w874698 := mul_le_mul_of_nonneg_left hp2 (by positivity : (0 : ℝ) ≤ k * a)
  rw [e]
  nlinarith only [t1, t2, w823203, w748634, w874698]

end w883580.w074066
