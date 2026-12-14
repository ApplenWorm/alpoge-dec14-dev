module
public import P.M28044

@[expose] public section

noncomputable section
namespace w387988.w875162
open Matrix

namespace w415455

variable {p : ℕ} {Λ : PeriodPair} {A : AddSubgroup (Matrix (Fin 2) (Fin 2) (ZMod p))}

theorem w175360 {x : Fin 2 → ℂ} (hx : ∀ i, x i ∈ Λ.lattice) : x ∈ v610481 Λ A :=
  ⟨0, A.zero_mem, fun i => by simpa [w030968] using hx i⟩

theorem w515338 {P₀ P₁ D : ℤ} (hD : D ≠ 0)
    (h : ((P₀ : ℂ) * Λ.ω₁ + P₁ * Λ.ω₂) / D ∈ Λ.lattice) : D ∣ P₀ ∧ D ∣ P₁ := by
  have hD' : (D : ℂ) ≠ 0 := by exact_mod_cast hD
  have := (PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice (L := Λ) (α := (P₀ : ℚ) / D) (β := (P₁ : ℚ) / D)).1
    (by convert h using 1; push_cast; field_simp)
  exact ⟨(Rat.den_div_intCast_eq_one_iff _ _ hD).1 this.1, (Rat.den_div_intCast_eq_one_iff _ _ hD).1 this.2⟩

theorem w453811 {n T : ℕ} (hT : 1 ≤ T) (hΛ : w823716 Λ) {ℓ : Fin 2 → ℂ} {i : Fin 2}
    (hF : ∀ (Γ : Type) [Fintype Γ] (x : Γ → Fin 2 → ℂ), (∀ γ, x γ ∈ v610481 Λ A) →
      (∀ γ γ', ℓ ⬝ᵥ (x γ - x γ') / ℓ i ∈ Λ.lattice → γ = γ') → Fintype.card Γ * T ≤ n) (j : Fin 2) :
    ∃ c : ℤ, (n.factorial : ℂ) * ℓ j / ℓ i = c := by
  refine hΛ _ fun ω hω => ?_
  have hmem : ∀ k : Fin (n + 1), Pi.single j ((k : ℕ) * ω) ∈ v610481 Λ A := fun k =>
    w175360 fun i' => by
      rcases eq_or_ne i' j with rfl | h
      · simpa [nsmul_eq_mul] using Λ.lattice.toAddSubgroup.nsmul_mem hω (k : ℕ)
      · simp [h]
  have hnot : ¬ ∀ k k' : Fin (n + 1), ℓ ⬝ᵥ (Pi.single j ((k : ℕ) * ω) - Pi.single j ((k' : ℕ) * ω)) / ℓ i ∈
      Λ.lattice → k = k' := fun hinj => by
    have := hF _ _ hmem hinj
    simp only [Fintype.card_fin] at this
    nlinarith
  push Not at hnot
  obtain ⟨k, k', hk, w058584⟩ := hnot
  set d : ℤ := (k : ℕ) - (k' : ℕ)
  have hd : d ≠ 0 := fun h => w058584 (Fin.ext (by omega))
  have hdn : d ∣ (n.factorial : ℤ) :=
    Int.dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 hd) (by omega))
  obtain ⟨e, he⟩ := hdn
  have hcast : (n.factorial : ℂ) = d * e := by exact_mod_cast he
  have w107972 : ℓ ⬝ᵥ (Pi.single j ((k : ℕ) * ω) - Pi.single j ((k' : ℕ) * ω)) / ℓ i = d * (ℓ j * ω / ℓ i) := by
    rw [← Pi.single_sub, dotProduct_single]
    simp only [d]
    push_cast
    ring
  rw [w107972] at hk
  have := Λ.lattice.smul_mem e hk
  rw [zsmul_eq_mul] at this
  convert this using 1
  rw [hcast]
  ring

theorem v856028 {ℓ : Fin 2 → ℂ} {i : Fin 2} (hi : ℓ i ≠ 0) {N : ℕ} (hN : N ≠ 0) {c : Fin 2 → ℤ}
    (hc : ∀ j, (N : ℂ) * ℓ j / ℓ i = c j) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∃ ν : Fin 2 → ℤ, IsCoprime (ν 0) (ν 1) ∧ ∀ j, ℓ j = κ * ν j := by
  have hci : c i = N := by
    have := hc i
    rw [mul_div_assoc, div_self hi, mul_one] at this
    exact_mod_cast this.symm
  have hg : 0 < Int.gcd (c 0) (c 1) := by
    rw [Int.gcd_pos_iff]
    fin_cases i
    · exact Or.inl (by simp_all)
    · exact Or.inr (by simp_all)
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  have hg' : (Int.gcd (c 0) (c 1) : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  refine ⟨ℓ i * Int.gcd (c 0) (c 1) / N, div_ne_zero (mul_ne_zero hi hg') hN',
    fun j => c j / Int.gcd (c 0) (c 1), Int.isCoprime_iff_gcd_eq_one.2 (Int.gcd_div_gcd_div_gcd hg), fun j => ?_⟩
  have hdvd : (Int.gcd (c 0) (c 1) : ℤ) ∣ c j := by
    fin_cases j
    exacts [Int.gcd_dvd_left _ _, Int.gcd_dvd_right _ _]
  have hmul : ((c j / Int.gcd (c 0) (c 1) : ℤ) : ℂ) * Int.gcd (c 0) (c 1) = c j := by
    exact_mod_cast Int.ediv_mul_cancel hdvd
  rw [← hc j] at hmul
  field_simp at hmul
  rw [eq_comm, div_mul_eq_mul_div, div_eq_iff hN']
  linear_combination hmul

def w189407 (ν : Fin 2 → ℤ) (a : Matrix (Fin 2) (Fin 2) (ZMod p)) (e : Fin 2) : ℤ :=
  ∑ j, ν j * ((a j e).val : ℤ)

theorem w810463 [NeZero p] (ν : Fin 2 → ℤ) (a : Matrix (Fin 2) (Fin 2) (ZMod p)) (e : Fin 2) :
    (w189407 ν a e : ZMod p) = vecMul (fun i => (ν i : ZMod p)) a e := by
  simp [w189407, vecMul, dotProduct]

theorem v655071 [Fact p.Prime] {n T : ℕ} {ℓ : Fin 2 → ℂ} {k : Fin 2} {κ : ℂ} (hκ : κ ≠ 0) {ν : Fin 2 → ℤ}
    (hν : IsCoprime (ν 0) (ν 1)) (hℓ : ∀ j, ℓ j = κ * ν j) (hk : ν k ≠ 0)
    (hF : ∀ (Γ : Type) [Fintype Γ] (x : Γ → Fin 2 → ℂ), (∀ γ, x γ ∈ v610481 Λ A) →
      (∀ γ γ', ℓ ⬝ᵥ (x γ - x γ') / ℓ k ∈ Λ.lattice → γ = γ') → Fintype.card Γ * T ≤ n) :
    (ν k).natAbs ^ 2 * {v | ∃ a ∈ A, v = vecMul (fun i => (ν i : ZMod p)) a}.ncard * T ≤ n := by
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  set W := {v | ∃ a ∈ A, v = vecMul (fun i => (ν i : ZMod p)) a}
  choose a ha haw using fun w : W => w.2
  obtain ⟨u₀, u₁, hu⟩ := hν
  set m := (ν k).natAbs
  let u : Fin 2 → ℤ := ![u₀, u₁]
  let x : W × Fin m × Fin m → Fin 2 → ℂ := fun γ j =>
    w030968 Λ (a γ.1 j) + (u j : ℂ) * (((γ.2.1 : ℕ) : ℂ) * Λ.ω₁ + ((γ.2.2 : ℕ) : ℂ) * Λ.ω₂)
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have w039498 : (ν k : ℂ) ≠ 0 := by exact_mod_cast hk
  have hu' : (u₀ : ℂ) * ν 0 + u₁ * ν 1 = 1 := by exact_mod_cast hu
  have hx : ∀ γ, ℓ ⬝ᵥ x γ = κ * (((w189407 ν (a γ.1) 0 + p * (γ.2.1 : ℕ) : ℤ) : ℂ) * Λ.ω₁ +
      ((w189407 ν (a γ.1) 1 + p * (γ.2.2 : ℕ) : ℤ) : ℂ) * Λ.ω₂) / p := by
    intro γ
    simp only [x, u, dotProduct, Fin.sum_univ_two, hℓ, w030968, w189407]
    push_cast
    field_simp
    linear_combination ((p : ℂ) * (((γ.2.1 : ℕ) : ℂ) * Λ.ω₁ + ((γ.2.2 : ℕ) : ℂ) * Λ.ω₂)) * hu'
  have hmem : ∀ γ, x γ ∈ v610481 Λ A := fun γ => ⟨a γ.1, ha γ.1, fun j =>
    PeriodPair.mem_lattice.2 ⟨u j * (γ.2.1 : ℕ), u j * (γ.2.2 : ℕ), by simp only [x]; push_cast; ring⟩⟩
  have hinj : ∀ γ γ', ℓ ⬝ᵥ (x γ - x γ') / ℓ k ∈ Λ.lattice → γ = γ' := by
    rintro ⟨w, s, t⟩ ⟨w', s', t'⟩ h
    rw [dotProduct_sub, hx, hx, hℓ k] at h
    have h2 : ((((w189407 ν (a w) 0 + p * (s : ℕ)) - (w189407 ν (a w') 0 + p * (s' : ℕ)) : ℤ) : ℂ) * Λ.ω₁ +
        (((w189407 ν (a w) 1 + p * (t : ℕ)) - (w189407 ν (a w') 1 + p * (t' : ℕ)) : ℤ) : ℂ) * Λ.ω₂) /
        ((p * ν k : ℤ) : ℂ) ∈ Λ.lattice := by
      convert h using 1
      push_cast
      field_simp
      ring
    obtain ⟨d₀, d₁⟩ := w515338 (mul_ne_zero (by exact_mod_cast (Fact.out : p.Prime).ne_zero) hk) h2
    have hp₀ : (p : ℤ) ∣ w189407 ν (a w) 0 - w189407 ν (a w') 0 := by
      have := dvd_trans (dvd_mul_right _ _) d₀
      rw [show w189407 ν (a w) 0 - w189407 ν (a w') 0 = ((w189407 ν (a w) 0 + p * (s : ℕ)) -
        (w189407 ν (a w') 0 + p * (s' : ℕ))) - p * ((s : ℕ) - (s' : ℕ)) by ring]
      exact dvd_sub this (dvd_mul_right _ _)
    have hp₁ : (p : ℤ) ∣ w189407 ν (a w) 1 - w189407 ν (a w') 1 := by
      have := dvd_trans (dvd_mul_right _ _) d₁
      rw [show w189407 ν (a w) 1 - w189407 ν (a w') 1 = ((w189407 ν (a w) 1 + p * (t : ℕ)) -
        (w189407 ν (a w') 1 + p * (t' : ℕ))) - p * ((t : ℕ) - (t' : ℕ)) by ring]
      exact dvd_sub this (dvd_mul_right _ _)
    have hw : w = w' := by
      apply Subtype.ext
      rw [haw w, haw w']
      funext e
      rw [← w810463, ← w810463, ZMod.intCast_eq_intCast_iff_dvd_sub]
      fin_cases e
      exacts [(dvd_neg).1 (by rwa [neg_sub]), (dvd_neg).1 (by rwa [neg_sub])]
    subst hw
    have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have e₀ : ν k ∣ (s : ℕ) - (s' : ℕ) := Int.dvd_of_mul_dvd_mul_left hpz (by
      convert d₀ using 1; ring)
    have e₁ : ν k ∣ (t : ℕ) - (t' : ℕ) := Int.dvd_of_mul_dvd_mul_left hpz (by
      convert d₁ using 1; ring)
    have z₀ := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs e₀ (by omega)
    have z₁ := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs e₁ (by omega)
    simp only [Prod.mk.injEq, true_and]
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  have := hF _ x hmem hinj
  simp only [← Nat.card_eq_fintype_card, Nat.card_prod, Nat.card_fin, Nat.card_coe_set_eq] at this
  calc m ^ 2 * W.ncard * T = W.ncard * (m * m) * T := by ring
    _ ≤ n := this

end w415455

theorem w390313 : w415455 := by
  intro p _ Λ A T n hΛ hT ⟨ℓ, w122429, hF⟩
  obtain ⟨i, hi⟩ : ∃ i, ℓ i ≠ 0 := by
    by_contra h
    push Not at h
    exact w122429 (funext h)
  choose c hc using w415455.w453811 hT hΛ (hF i hi)
  obtain ⟨κ, hκ, ν, hν, hℓ⟩ := w415455.v856028 hi (Nat.factorial_ne_zero n) hc
  refine ⟨ν, hν, ?_⟩
  have key : ∀ k, ν k ≠ 0 → (ν k).natAbs ^ 2 *
      {v | ∃ a ∈ A, v = vecMul (fun i => (ν i : ZMod p)) a}.ncard * T ≤ n := fun k hk =>
    w415455.v655071 hκ hν hℓ hk (hF k (by rw [hℓ]; exact mul_ne_zero hκ (by exact_mod_cast hk)))
  have w254759 : ν 0 ≠ 0 ∨ ν 1 ≠ 0 := by
    by_contra h
    push Not at h
    rw [h.1, h.2] at hν
    exact not_isCoprime_zero_zero hν
  rcases le_total (ν 0).natAbs (ν 1).natAbs with h | h
  · rw [max_eq_right h]
    exact key 1 fun h1 => w254759.elim (fun h0 => h0 (by simp_all)) fun w860464 => w860464 h1
  · rw [max_eq_left h]
    exact key 0 fun h0 => w254759.elim (fun w918091 => w918091 h0) fun h1 => h1 (by simp_all)

end w387988.w875162
