module
public import P.M71440
public import P.M92805
public import P.M06661
public import P.M55327
public import P.M04769
public import P.M86618


@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w977403

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498 w920300.Filter w920300.w047857

open Classical

theorem w542240 (hH : w416668) (hT : w920300.v193216.w103517) : ∃ w269188 : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∃ C₀ : ℝ,
    ∀ C : ℝ, C₀ ≤ C → ∀ A : ℝ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : w178017) (sc : w816080) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (w007812 : ℕ) (D R o ε U δ : ℝ),
    w665743.w864537 ce c B x sc h → v274379 c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → w211475 η m g → 0 < η → η ≤ 1 / 10000 → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q' →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ w007812 →
    (w007812 : ℝ) ≤ 2 / 5 * h * Θ ^ C →
    0 ≤ ε → ε ≤ 1 → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    w648824.w841544 sc →
    ∀ S : w908784 w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
    ∀ (Q₀ Q₁ : ℕ) [NeZero Q₀] [NeZero Q₁], (q' : ℝ) * sc.T ^ 10 ≤ Q₀ → (q : ℝ) * sc.T ^ 10 ≤ Q₁ →
      (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q₁ → 3 * sc.n * Real.log sc.Y ≤ Real.log Q₁ → Real.log Q₁ ≤ U →
      Real.log Q₁ + Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ J : ∀ a : σ₀, w.w514595 sc Q₁ ((w189047.w225257 (g a)).w321324 h η),
    ∀ R' : ℕ, 2 / 5 * h * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
      3 * (100 / ((Real.toNNReal (2 / 5 * h)) : ℝ)) ≤ 2 / 5 * (Θ ^ (-A) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) := by
  refine ⟨0, fun ce _ => ⟨0, fun C _ A => ⟨max 1 (⌈A⌉₊ + 2), ?_⟩⟩⟩
  intro c hc Θ B x w sc h η m r σ₀ _ _ g q q' _ _ w007812 D R o ε U δ hE hS
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ w713276
  intros
  haveI := w713276
  have hΘ : (100 : ℝ) ≤ Θ := hS.ge
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w511562 : 0 < Θ := by linarith
  have hc1 : 1 ≤ c := le_trans (le_max_left _ _) hc
  have w970366 : ⌈A⌉₊ + 2 ≤ c := le_trans (le_max_right _ _) hc
  have w017821 : Θ ^ c ≤ sc.T := hS.pow_le
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ w650868) w017821
  have w236722 : sc.T ≤ sc.T ^ c := le_self_pow₀ w857782 (by omega)
  have hh : Θ ^ c ≤ h := w017821.trans (w236722.trans hE.w712866)
  have w539986 : A + 2 ≤ (c : ℝ) := by
    have h1 : A ≤ (⌈A⌉₊ : ℝ) := Nat.le_ceil A
    have h2 : ((⌈A⌉₊ + 2 : ℕ) : ℝ) ≤ c := by exact_mod_cast w970366
    push_cast at h2
    linarith
  have w462571 : Θ ^ (A + 2) ≤ h := by
    calc Θ ^ (A + 2) ≤ Θ ^ (c : ℝ) := Real.rpow_le_rpow_of_exponent_le w650868 w539986
      _ = Θ ^ c := Real.rpow_natCast Θ c
      _ ≤ h := hh
  have ha0 : 0 < Θ ^ A := Real.rpow_pos_of_pos w511562 A
  have w155282 : (10000 : ℝ) ≤ Θ ^ 2 := by
    calc (10000 : ℝ) = 100 ^ 2 := by norm_num
      _ ≤ Θ ^ 2 := by gcongr
  have hh' : Θ ^ A * 10000 ≤ h := by
    rw [Real.rpow_add w511562, Real.rpow_two] at w462571
    exact (mul_le_mul_of_nonneg_left w155282 ha0.le).trans w462571
  have w133326 : 0 < h := lt_of_lt_of_le (by positivity) hh'
  have hs : (1 : ℝ) ≤ Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by exact_mod_cast Fintype.card_pos)
  rw [Real.coe_toNNReal _ (by linarith), Real.rpow_neg w511562.le]
  have hinv : 10000 ≤ (Θ ^ A)⁻¹ * h := by
    rw [le_inv_mul_iff₀ ha0]
    exact hh'
  have w582015 : 0 < (Θ ^ A)⁻¹ := inv_pos.2 ha0
  have key : 3 * (100 / (2 / 5 * h)) ≤ 2 / 5 * (Θ ^ A)⁻¹ := by
    rw [show 3 * (100 / (2 / 5 * h)) = 750 / h by field_simp; ring, div_le_iff₀ w133326]
    calc (750 : ℝ) ≤ 2 / 5 * 10000 := by norm_num
      _ ≤ 2 / 5 * ((Θ ^ A)⁻¹ * h) := by gcongr
      _ = 2 / 5 * (Θ ^ A)⁻¹ * h := by ring
  calc 3 * (100 / (2 / 5 * h)) ≤ 2 / 5 * (Θ ^ A)⁻¹ := key
    _ = 2 / 5 * ((Θ ^ A)⁻¹ * 1) := by ring
    _ ≤ 2 / 5 * ((Θ ^ A)⁻¹ * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) := by gcongr

end w920300.v599355.w977403
