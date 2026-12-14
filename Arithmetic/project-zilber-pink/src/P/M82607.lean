import P.M03766
import P.M34946

set_option autoImplicit false
noncomputable section
namespace w299695.P
open w810138 Matrix Complex w810138.w994896
open w810138.w468798 (w541248 sym w624951)
variable {g : ℕ}

theorem w545822 {Λ : ℕ} (hΛ : 0 < Λ) {m : ℤ} (h : ¬ (Λ : ℤ) ∣ m) : ∑ b : Fin Λ, ex (m * ((b : ℕ) / Λ)) = 0 := by
  have w763331 : (Λ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hΛ.ne'
  have w857491 : ∀ b : ℕ, ex (m * (b / Λ)) = ex (m / Λ) ^ b := fun b => by
    rw [ex, ex, ← exp_nat_mul]; congr 1; ring
  have ne : ex (m / Λ) ≠ 1 := fun e => by
    obtain ⟨n, hn⟩ := w126440 e
    rw [div_eq_iff w763331] at hn
    exact h ⟨n, by rw [mul_comm]; exact_mod_cast hn⟩
  simp only [w857491]
  rw [Fin.sum_univ_eq_sum_range (fun b => ex (m / Λ) ^ b), geom_sum_eq ne, ← w857491, div_self w763331, mul_one, w158689, sub_self, zero_div]

theorem w075181 (w664351 : w878967) : w230998 := by
  rintro g _ k c hM ⟨Λ, rfl⟩
  have hΛ : 0 < Λ := by omega
  have w763331 : (Λ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hΛ.ne'
  let D : (Fin g → Fin Λ) → w529675 g (2 * Λ) := fun β => Sum.elim
    (fun j => ⟨c (.inl j) % 2 + 2 * β j, by have := (β j).2; omega⟩) fun j => ⟨c (.inr j) % 2, by omega⟩
  let a : Fin g → ℝ := fun j => -((c (.inr j) % 2 : ℕ) : ℝ) / (2 * Λ : ℕ)
  let b : Fin g → ℝ := fun j => ((c (.inl j) % 2 : ℕ) : ℝ) / (2 * Λ : ℕ)
  let w : (Fin g → Fin Λ) → w217210 g := fun β j => 2 * Real.pi * I * ((β j : ℕ) / Λ)
  let y : (Fin g → Fin Λ) → ℂ := fun β => w337609 (w β) (fun j => -(a j + k j)) / Λ ^ g
  have hT : ∀ β, ∃ p, ∀ F v, w268332 (2 * Λ) (D β) F v = ex p * w942729 1 a b (fun u => F u * w337609 (w β) u) v := fun β =>
    ⟨_, fun F v => congrArg _ (tsum_congr fun n => by
      change F (fun j => a j + (1 : ℕ) * n j) * ex ((fun j => (a j : ℂ) + (1 : ℕ) * n j) ⬝ᵥ sym v *ᵥ (fun j => a j + (1 : ℕ) * n j) / 2 +
        (fun j => (a j : ℂ) + (1 : ℕ) * n j) ⬝ᵥ fun j => ((((c (.inl j) % 2 + 2 * β j : ℕ) : ℝ) / (2 * Λ : ℕ) : ℝ) : ℂ)) = _
      dsimp only
      generalize (fun j => (a j : ℂ) + (1 : ℕ) * n j) = u
      rw [mul_assoc, w337609, ex, ex, ← exp_add]
      congr 2
      generalize u ⬝ᵥ sym v *ᵥ u = q
      simp only [dotProduct, mul_add, Finset.mul_sum]
      rw [add_left_comm, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [w, b]
      generalize c (.inl j) % 2 = δ
      push_cast; field_simp; ring)⟩
  choose p hp using hT
  obtain ⟨z, z₁, z₂⟩ := v498345 D fun β => y β * ex (-p β)
  refine ⟨z, fun d hd => ?_, fun F hF v w573381 => ?_⟩
  · obtain ⟨β, rfl⟩ := z₁ d hd
    rintro (j | j) <;> simp [D]
  rw [z₂, Finset.sum_congr rfl fun β _ => by rw [hp, mul_assoc, ← mul_assoc (ex _), ← w958366, neg_add_cancel, w287139, one_mul],
    ← w075604.v078602 w664351 ((w664351 g).2.2.2.2.2.2.1 1 a b one_pos) w573381 Finset.univ y fun β => w689460 w664351 hF (w587922 w664351 _)]
  have ch : ∀ (n : Fin g → ℤ) (f : ℂ), ∑ β, y β * (f * w337609 (w β) fun j => a j + (1 : ℕ) * n j) =
      f * ((∏ j, ∑ β : Fin Λ, ex ((n j - k j : ℤ) * ((β : ℕ) / Λ))) / Λ ^ g) := fun n f => by
    rw [Fintype.prod_sum, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [y, w337609, ex, ← exp_sum]
    rw [mul_left_comm, div_mul_eq_mul_div, ← exp_add, ← add_dotProduct]
    congr 3
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [w, Pi.add_apply]
    push_cast; ring
  have inj : Function.Injective fun (n : Fin g → ℤ) j => k j + Λ * n j := fun n n' h => funext fun j =>
    mul_left_cancel₀ (Nat.cast_ne_zero.2 hΛ.ne') (add_left_cancel (congrFun h j))
  simp only [w385834, w942729, ch]
  refine Eq.trans ?_ (inj.tsum_eq fun n hn => ?_)
  · refine tsum_congr fun n => ?_
    beta_reduce
    have e : (fun j => ((k j - (c (.inr j) % 2 : ℕ) / (2 * Λ : ℕ) : ℝ) : ℂ) + (2 * Λ / 2 : ℕ) * n j) =
        fun j => (a j : ℂ) + (1 : ℕ) * (k j + Λ * n j : ℤ) := funext fun j => by
      rw [Nat.mul_div_cancel_left _ two_pos]
      simp only [a]
      generalize c (.inr j) % 2 = δ
      push_cast; ring
    have one : ∀ j (β : Fin Λ), ex ((k j + Λ * n j - k j : ℤ) * ((β : ℕ) / Λ)) = 1 := fun j β =>
      (w001669 (b := 0) (n j * (β : ℕ)) (by push_cast; field_simp; ring)).trans w287139
    simp only [e, one, Finset.sum_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      div_self (pow_ne_zero g w763331), b]
  · by_contra h
    obtain ⟨j, hj⟩ : ∃ j, ¬ (Λ : ℤ) ∣ n j - k j := by
      by_contra! H
      choose m hm using H
      exact h ⟨m, funext fun j => by have := hm j; simp only; omega⟩
    refine hn (mul_eq_zero_of_left (mul_eq_zero_of_right _ (div_eq_zero_iff.2 (Or.inl ?_))) _)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (w545822 hΛ hj)

end w299695.P
