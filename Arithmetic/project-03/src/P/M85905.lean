module
public import P.M62944
public import P.M11308

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

private theorem w221914 {a M s : ℕ} (ha : a < M) (hs : s < 2) : a + M * s < 2 * M := by
  interval_cases s <;> omega

private def w531137 (M : ℕ) (a b : Fin g → ℕ) (ha : ∀ j, a j < M)
    (hb : ∀ j, b j < M) (c : w935068 g 2) : w935068 g (2 * M) :=
  (fun j => ⟨a j + M * (c.1 j : ℕ), w221914 (ha j) (c.1 j).isLt⟩,
    fun j => ⟨b j + M * (c.2 j : ℕ), w221914 (hb j) (c.2 j).isLt⟩)

private theorem w173299 (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : τ.IsSymm)
    (u α z γ : Fin g → ℂ) :
    Real.pi * I * ((u + α) ⬝ᵥ τ *ᵥ (u + α)) + 2 * Real.pi * I * ((u + α) ⬝ᵥ (z + γ)) =
      (Real.pi * I * (α ⬝ᵥ τ *ᵥ α) + 2 * Real.pi * I * (α ⬝ᵥ (z + γ))) +
      (Real.pi * I * (u ⬝ᵥ τ *ᵥ u) + 2 * Real.pi * I * (u ⬝ᵥ (z + τ *ᵥ α + γ))) := by
  have h1 : α ᵥ* τ = τ *ᵥ α := by rw [← vecMul_transpose, hτ.eq]
  have hsym : α ⬝ᵥ τ *ᵥ u = u ⬝ᵥ τ *ᵥ α := by
    rw [dotProduct_mulVec, h1, dotProduct_comm]
  simp only [mulVec_add, dotProduct_add, add_dotProduct]
  rw [hsym]
  ring

private theorem w346204 (M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ)
    (hτ : τ.IsSymm) (z : Fin g → ℂ) (a b : Fin g → ℕ) (ha : ∀ j, a j < M) (hb : ∀ j, b j < M)
    (c : w935068 g 2) :
    w304546 (2 * M) τ z (w531137 M a b ha hb c) =
      exp (Real.pi * I * ((fun j => (a j : ℂ) / (2 * M)) ⬝ᵥ τ *ᵥ fun j => (a j : ℂ) / (2 * M)) +
          2 * Real.pi * I * ((fun j => (a j : ℂ) / (2 * M)) ⬝ᵥ
            (z + ((fun j => (b j : ℂ) / (2 * M)) + fun j => ((c.2 j : ℕ) : ℂ) / 2)))) *
        w304546 2 τ (z + τ *ᵥ (fun j => (a j : ℂ) / (2 * M)) +
          fun j => (b j : ℂ) / (2 * M)) c := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  unfold w304546
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [← Complex.exp_add]
  have w573381 : (fun j => (n j : ℂ) + (((w531137 M a b ha hb c).1 j : ℕ) : ℂ) /
      ((2 * M : ℕ) : ℂ)) = (fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / ((2 : ℕ) : ℂ)) +
        fun j => (a j : ℂ) / (2 * M) := by
    funext j
    simp only [w531137, Pi.add_apply]
    push_cast
    field_simp
    ring
  have hw : (fun j => z j + (((w531137 M a b ha hb c).2 j : ℕ) : ℂ) /
      ((2 * M : ℕ) : ℂ)) = z + ((fun j => (b j : ℂ) / (2 * M)) +
        fun j => ((c.2 j : ℕ) : ℂ) / 2) := by
    funext j
    simp only [w531137, Pi.add_apply]
    push_cast
    field_simp
  have w503105 : (fun j => (z + τ *ᵥ (fun j => (a j : ℂ) / (2 * M)) +
      fun j => (b j : ℂ) / (2 * M)) j + ((c.2 j : ℕ) : ℂ) / ((2 : ℕ) : ℂ)) =
        z + τ *ᵥ (fun j => (a j : ℂ) / (2 * M)) +
          ((fun j => (b j : ℂ) / (2 * M)) + fun j => ((c.2 j : ℕ) : ℂ) / 2) := by
    funext j
    simp only [Pi.add_apply]
    push_cast
    ring
  simp only []
  rw [w573381, hw, w503105, w173299 τ hτ]

private theorem w572477 (τ : Matrix (Fin g) (Fin g) ℂ) (k : ℤ) (p q : Fin g → ℤ) :
    w778996 τ (fun j => k * p j) (fun j => k * q j) = (k : ℂ) • w778996 τ p q := by
  ext i
  simp only [w778996, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
    Int.cast_mul, mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

private def w381756 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (p q : Fin g → ℤ)
    (a b : Fin g → ℕ) : ℂ :=
  -(Real.pi * I * ((fun j => ((2 * p j : ℤ) : ℂ)) ⬝ᵥ τ *ᵥ fun j => ((2 * p j : ℤ) : ℂ))) -
    2 * Real.pi * I * ((fun j => ((2 * p j : ℤ) : ℂ)) ⬝ᵥ z) +
    2 * Real.pi * I * (((fun j => (a j : ℂ) / (2 * M)) ⬝ᵥ fun j => ((2 * q j : ℤ) : ℂ)) -
      (fun j => ((2 * p j : ℤ) : ℂ)) ⬝ᵥ fun j => (b j : ℂ) / (2 * M))

private theorem w994033 (p : Fin g → ℤ) (t : Fin g → Fin 2) :
    ((fun j => ((2 * p j : ℤ) : ℂ)) ⬝ᵥ fun j => ((t j : ℕ) : ℂ) / 2) =
      ((∑ j, p j * ((t j : ℕ) : ℤ) : ℤ) : ℂ) := by
  simp only [dotProduct]
  push_cast
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem w460616 (M : ℕ) (hM : 0 < M)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : τ.IsSymm) (z : Fin g → ℂ) (p q : Fin g → ℤ)
    (a b : Fin g → ℕ) (ha : ∀ j, a j < M) (hb : ∀ j, b j < M) (c : w935068 g 2) :
    w304546 (2 * M) τ (z + w778996 τ (fun j => 2 * p j) (fun j => 2 * q j))
        (w531137 M a b ha hb c) =
      exp (w381756 M τ z p q a b) *
        w304546 (2 * M) τ z (w531137 M a b ha hb c) := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [w925158 g (2 * M) τ z _ _ _ hτ]
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨∑ j, ((c.1 j : ℕ) : ℤ) * q j - ∑ j, p j * ((c.2 j : ℕ) : ℤ), ?_⟩
  have h1 : (fun j => z j + (((w531137 M a b ha hb c).2 j : ℕ) : ℂ) /
      ((2 * M : ℕ) : ℂ)) = z + ((fun j => (b j : ℂ) / (2 * M)) +
        fun j => ((c.2 j : ℕ) : ℂ) / 2) := by
    funext j
    simp only [w531137, Pi.add_apply]
    push_cast
    field_simp
  have h2 : (fun j => (((w531137 M a b ha hb c).1 j : ℕ) : ℂ) / ((2 * M : ℕ) : ℂ)) =
      (fun j => (a j : ℂ) / (2 * M)) + fun j => ((c.1 j : ℕ) : ℂ) / 2 := by
    funext j
    simp only [w531137, Pi.add_apply]
    push_cast
    field_simp
  have h3 : ((fun j => ((c.1 j : ℕ) : ℂ) / 2) ⬝ᵥ fun j => ((2 * q j : ℤ) : ℂ)) =
      ((∑ j, ((c.1 j : ℕ) : ℤ) * q j : ℤ) : ℂ) := by
    rw [dotProduct_comm, w994033]
    push_cast
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h1, h2]
  simp only [dotProduct_add, add_dotProduct, w994033, h3, w381756]
  push_cast
  ring

public theorem w321363 : w014552 := by
  intro w210011 w449987 g N τ z z' hN hN2 hτ w031074
  obtain ⟨M, rfl⟩ := hN2
  have hM : 0 < M := by omega
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  obtain ⟨κ, w336326, hκ⟩ := w031074
  have w827205 : ∀ c, w304546 (2 * M) τ z' c = κ * w304546 (2 * M) τ z c :=
    fun c => congrFun hκ c
  have h0 : ∀ (w : Fin g → ℂ) (c : w935068 g 2),
      w304546 (2 * M) τ w (w531137 M 0 0 (fun _ => hM) (fun _ => hM) c) =
        w304546 2 τ w c := by
    intro w c
    rw [w346204 M hM τ hτ.1 w 0 0 _ _ c]
    simp only [Pi.zero_apply, Nat.cast_zero, zero_div]
    rw [show (fun _ : Fin g => (0 : ℂ)) = 0 from rfl]
    simp
  obtain ⟨p, q, hz'⟩ := w210011 g τ z z' hτ ⟨κ, w336326, funext fun c => by
    simp only [w352600, Pi.smul_apply, smul_eq_mul]
    rw [← h0, ← h0, w827205]⟩
  have w119982 : z' = z + w778996 τ (fun j => 2 * p j) (fun j => 2 * q j) := by
    rw [hz', w572477]
    norm_num
  have w138843 : ∀ (a b : Fin g → ℕ) (ha : ∀ j, a j < M) (hb : ∀ j, b j < M),
      exp (w381756 M τ z p q a b) = κ := by
    intro a b ha hb
    obtain ⟨c, hc⟩ := Function.ne_iff.1 (w449987 g 2 τ
      (z + τ *ᵥ (fun j => (a j : ℂ) / (2 * M)) + fun j => (b j : ℂ) / (2 * M))
      two_pos dvd_rfl hτ)
    have w713276 : w304546 (2 * M) τ z (w531137 M a b ha hb c) ≠ 0 := by
      rw [w346204 M hM τ hτ.1 z a b ha hb c]
      exact mul_ne_zero (Complex.exp_ne_zero _) hc
    have := w827205 (w531137 M a b ha hb c)
    rw [w119982, w460616 M hM τ hτ.1 z p q a b ha hb c] at this
    exact mul_right_cancel₀ w713276 this
  have w157548 : ∀ j, (∃ m : ℤ, q j = M * m) ∧ ∃ m : ℤ, p j = M * m := by
    intro j
    rcases Nat.lt_or_ge 1 M with h1 | h1
    · have ha : ∀ i, (Pi.single j 1 : Fin g → ℕ) i < M := fun i => by
        rcases eq_or_ne i j with rfl | hij
        · simpa using h1
        · simpa [hij] using hM
      have e0 := w138843 0 0 (fun _ => hM) (fun _ => hM)
      have e1 := w138843 _ 0 ha (fun _ => hM)
      have e2 := w138843 0 _ (fun _ => hM) ha
      rw [← e0, Complex.exp_eq_exp_iff_exists_int] at e1 e2
      obtain ⟨m1, hm1⟩ := e1
      obtain ⟨w066881, w304552⟩ := e2
      simp only [w381756] at hm1 w304552
      have w094685 : ((fun i => ((Pi.single j 1 : Fin g → ℕ) i : ℂ) / (2 * M)) ⬝ᵥ
          fun i => ((2 * q i : ℤ) : ℂ)) = q j / M := by
        simp only [dotProduct]
        rw [Finset.sum_eq_single j (fun i _ hij => by simp [hij]) (by simp)]
        simp only [Pi.single_eq_same]
        push_cast
        field_simp
      have hp1 : ((fun i => ((2 * p i : ℤ) : ℂ)) ⬝ᵥ
          fun i => ((Pi.single j 1 : Fin g → ℕ) i : ℂ) / (2 * M)) = p j / M := by
        simp only [dotProduct]
        rw [Finset.sum_eq_single j (fun i _ hij => by simp [hij]) (by simp)]
        simp only [Pi.single_eq_same]
        push_cast
        field_simp
      have w333658 : ((fun i => ((0 : Fin g → ℕ) i : ℂ) / (2 * M)) ⬝ᵥ
          fun i => ((2 * q i : ℤ) : ℂ)) = 0 := by
        simp [dotProduct]
      have w922698 : ((fun i => ((2 * p i : ℤ) : ℂ)) ⬝ᵥ
          fun i => ((0 : Fin g → ℕ) i : ℂ) / (2 * M)) = 0 := by
        simp [dotProduct]
      rw [w094685, w333658, w922698] at hm1
      rw [hp1, w333658, w922698] at w304552
      have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
      have w456038 : (q j : ℂ) / M = m1 := mul_left_cancel₀ hpi (by linear_combination hm1)
      have w475049 : (p j : ℂ) / M = -w066881 := mul_left_cancel₀ hpi (by linear_combination -w304552)
      rw [div_eq_iff hM'] at w456038 w475049
      refine ⟨⟨m1, ?_⟩, ⟨-w066881, ?_⟩⟩
      · exact_mod_cast (by rw [w456038]; ring : (q j : ℂ) = M * m1)
      · exact_mod_cast (by rw [w475049]; push_cast; ring : (p j : ℂ) = M * (-w066881 : ℤ))
    · obtain rfl : M = 1 := by omega
      exact ⟨⟨q j, by simp⟩, ⟨p j, by simp⟩⟩
  choose q' hq' using fun j => (w157548 j).1
  choose p' hp' using fun j => (w157548 j).2
  refine ⟨p', q', ?_⟩
  rw [hz', show p = fun j => (M : ℤ) * p' j from funext hp',
    show q = fun j => (M : ℤ) * q' j from funext hq', w572477, smul_smul,
    show ((2 * M : ℕ) : ℂ) = 2 * ((M : ℤ) : ℂ) by push_cast; ring]

end w439130.w611278
