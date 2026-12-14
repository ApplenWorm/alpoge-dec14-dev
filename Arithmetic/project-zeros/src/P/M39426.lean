module

public import P.M15724

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w052011

open w883580 w357961 w357961.w080701 w903466 w920300.w502244 w920300.v307400

theorem w964162 (hS : w416668) (c₁ : ℕ) :
    ∃ c₀ : ℕ, c₁ + 200 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g →
    (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ] [DecidableEq σ] (e : w561867 Pl w776805 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      w780015 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo →
    ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.w514595 sc (Q α) (st α)) (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo →
    ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R →
    ∀ (B' : w131897 → Box Q) (Z : w131897 → Box N), w369767 (v908891 B' Z) →
      (∀ u : ℤ, (|u| : ℝ) ≤ H →
        dist ((w479061 e (fun α => (J α).tow223076.tow889322) u).Y (fun o => w961946 (B' o) (Z o)) ⊞₂
            w851296 w.A.tow058570 B')
          ((w828377 e (fun α => (J α).tow223076.tow889322) u N).Y Z ⊞₂ w851296 w.A.tow058570 B') ≤
            (sc.T ^ (c₁ + 3))⁻¹ ∧
        w225675 ((w828377 e (fun α => (J α).tow223076.tow889322) u N).Y Z) ≤ sc.T ∧
        w225675 ((w828377 e (fun α => (J α).tow223076.tow889322) u N).Y Z) ≤ 2 * (√(Fintype.card σ : ℝ) * Θ) ∧
        dist (w904492.w381057 R (σ' • (w153456.w884070 e (fun α => (J α).tow223076.tow889322) u N).Y (v908891 B' Z)))
          (σ' • (w828377 e (fun α => (J α).tow223076.tow889322) u N).Y Z ⊞₂ σ' • w851296 w.A.tow058570 B') ≤
            1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹) ∧
      √(Fintype.card σ : ℝ) * Θ ≤ Fintype.card σ * Θ ^ 2 ∧
      √(Fintype.card σ : ℝ) * Θ ≤ √(Fintype.card σ : ℝ) * Θ ^ 2 ∧
      0 ≤ (Fintype.card σ : ℝ) * Θ ^ 2 ∧ 0 ≤ √(Fintype.card σ : ℝ) * Θ ^ 2 ∧
      w225675 (w851296 w.A.tow058570 B') ≤ sc.T ∧
      (∀ {Γ : Type} (f : Box N → Γ), w225675 (w851296 w.A.tow058570 fun o => f (Z o)) ≤ sc.T) ∧
      (∀ {Γ : Type} (f : Box Q → Γ), w225675 (w851296 w.A.tow058570 fun o => f (B' o)) ≤ sc.T) ∧
      3 * sc.T ^ 2 * (sc.T ^ (c₁ + 3))⁻¹ ≤ (sc.T ^ c₁)⁻¹ ∧
      2 * (20 * sc.T * (1 + Real.log (sc.T / (sc.T ^ (c₁ + 3))⁻¹))) ≤ sc.G ∧
      (200 : ℝ) ≤ c ∧ (100 : ℝ) ≤ sc.T ∧ 0 < (sc.T ^ (c₁ + 3))⁻¹ ∧ (sc.T ^ (c₁ + 3))⁻¹ ≤ 1 := by
  obtain ⟨w032096, hca⟩ := w614479 hS (c₁ + 3)
  obtain ⟨w246440, hcb⟩ := w101321.w655334 hS (c₁ + 3)
  refine ⟨w032096 + w246440 + c₁ + 200, by omega, ?_⟩
  intro c hc w sc g w907243 hG Pl w776805 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hst hhi Θ w394628 w870383 J σ' hσ1 w733617
    R hR B' Z w182151
  have w466561 : w032096 ≤ c := by omega
  have w787745 : w246440 ≤ c := by omega
  have hc1 : 1 ≤ c := by omega
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w259957 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have w206306 : (1 : ℝ) ≤ lo := w259957.trans w733617
  set ε : ℝ := (sc.T ^ (c₁ + 3))⁻¹ with w262948
  have hε0 : 0 < ε := by positivity
  have w316566 : ε ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hB : w369767 B' := w369767.comp w182151 (v477383.w668252 (Γ := Box Q) (Φ := Box N))
  have w512847 : w369767 Z := w369767.comp w182151 (v477383.w650351 (Φ := Box Q) (Γ := Box N))
  obtain ⟨hsq, -, -, w119461⟩ := w816737.w303534 hc1 hC hst w206306 hhi
  have w463283 : (Fintype.card σ : ℝ) ≤ sc.T := by
    have h1 := hC.card_le
    have h2 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.rpow_one] at h2
    linarith
  have w587115 : ∀ α, Real.log (N α) ≤ sc.T / 100 := fun α => by
    have w595136 : (0 : ℝ) < N α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (N α))
    have w706041 : 1 ≤ sc.T ^ c := one_le_pow₀ (by linarith)
    have h1 := hC.w118401 α
    exact (Real.log_le_log w595136 ((le_mul_of_one_le_right w595136.le w706041).trans h1)).trans (hC.w328857 α)
  have w804405 : ∀ {Γ : Type} (f : Box N → Γ), w225675 (w851296 w.A.tow058570 fun o => f (Z o)) ≤ sc.T := fun f =>
    w477961.w598608 w w512847 f w404670.le (w388231 w404670.le w463283 w587115)
  have w133356 : ∀ {Γ : Type} (f : Box Q → Γ), w225675 (w851296 w.A.tow058570 fun o => f (B' o)) ≤ sc.T := fun f =>
    w477961.w598608 w hB f w404670.le (w388231 w404670.le w463283 hC.w328857)
  have hF : w225675 (w851296 w.A.tow058570 B') ≤ sc.T := w133356 (fun x => x)
  have w646646 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have w631381 : 0 ≤ √(Fintype.card σ : ℝ) := Real.sqrt_nonneg _
  have w886000 : √(Fintype.card σ : ℝ) ^ 2 = Fintype.card σ := Real.sq_sqrt w646646
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have w423507 : 0 ≤ Θ := hm0.trans w394628
  have w869464 : Fintype.card σ = 0 ∨ (1 ≤ Θ ∧ (m : ℝ) ≤ sc.T / 2 ∧ (1 : ℝ) ≤ Fintype.card σ) := by
    rcases Nat.eq_zero_or_pos (Fintype.card σ) with h0 | hpos
    · exact Or.inl h0
    · right
      obtain ⟨α⟩ : Nonempty σ := Fintype.card_pos_iff.1 hpos
      have h1 := w119461 α
      have h2 := w870383 α
      have h3 := hC.w328857 α
      have w667311 := Real.log_two_gt_d9
      have h4 : 0 ≤ (m : ℝ) * Real.log 2 := mul_nonneg hm0 (Real.log_nonneg one_le_two)
      have h5 : (m : ℝ) * 0.6931471803 ≤ m * Real.log 2 := mul_le_mul_of_nonneg_left w667311.le hm0
      refine ⟨by linarith, by linarith, by exact_mod_cast hpos⟩
  have hA : √(Fintype.card σ : ℝ) * Θ ≤ Fintype.card σ * Θ ^ 2 ∧
      √(Fintype.card σ : ℝ) * Θ ≤ √(Fintype.card σ : ℝ) * Θ ^ 2 := by
    rcases w869464 with h0 | ⟨w650868, -, hM1⟩
    · simp [h0]
    · have w497691 : 1 ≤ √(Fintype.card σ : ℝ) := Real.one_le_sqrt.2 hM1
      have hs1 : √(Fintype.card σ : ℝ) ≤ Fintype.card σ :=
        (le_mul_of_one_le_right w631381 w497691).trans (Real.mul_self_sqrt w646646).le
      have w155282 : Θ ≤ Θ ^ 2 := (le_mul_of_one_le_right w423507 w650868).trans (pow_two Θ).symm.le
      exact ⟨mul_le_mul hs1 w155282 w423507 w646646, mul_le_mul_of_nonneg_left w155282 w631381⟩
  have hcell : ∀ u : ℤ, (|u| : ℝ) ≤ H →
      w225675 ((w828377 e (fun α => (J α).tow223076.tow889322) u N).Y Z) ≤ sc.T ∧
      w225675 ((w828377 e (fun α => (J α).tow223076.tow889322) u N).Y Z) ≤ 2 * (√(Fintype.card σ : ℝ) * Θ) := by
    intro u hu
    rcases w869464 with h0 | ⟨w650868, w459353, hM1⟩
    · haveI : IsEmpty σ := Fintype.card_eq_zero_iff.1 h0
      rw [w477961.w522507 e (fun α => (J α).tow223076.tow889322) u Z]
      simp [w225675, h0]
      linarith
    · have h2 := (hca c w466561 w sc g w907243 hG e st m l L q₀ N Q H hC J u hu).2.1 Z w512847
      have h3 := (abs_le.mp h2).2
      have w426712 : (Fintype.card σ : ℝ) * m ≤ Fintype.card σ * Θ := mul_le_mul_of_nonneg_left w394628 w646646
      have hn2 : w225675 ((w828377 e (fun α => (J α).tow223076.tow889322) u N).Y Z) ^ 2 ≤
          (Fintype.card σ : ℝ) * m + 1 := by linarith
      refine ⟨(pow_le_pow_iff_left₀ (w603083 _) w404670.le two_ne_zero).1 ?_,
        (pow_le_pow_iff_left₀ (w603083 _) (by positivity) two_ne_zero).1 ?_⟩
      · have w158095 : (Fintype.card σ : ℝ) * m ≤ sc.T * (sc.T / 2) := mul_le_mul w463283 w459353 hm0 w404670.le
        have hTs : 100 * sc.T ≤ sc.T ^ 2 := (mul_le_mul_of_nonneg_right hT w404670.le).trans (pow_two sc.T).symm.le
        linarith
      · have e1 : (2 * (√(Fintype.card σ : ℝ) * Θ)) ^ 2 = 4 * ((Fintype.card σ : ℝ) * Θ ^ 2) := by
          rw [mul_pow, mul_pow, w886000]; ring
        rw [e1]
        have w155282 : Θ ≤ Θ ^ 2 := (le_mul_of_one_le_right w423507 w650868).trans (pow_two Θ).symm.le
        have e2 : (Fintype.card σ : ℝ) * Θ ≤ Fintype.card σ * Θ ^ 2 := mul_le_mul_of_nonneg_left w155282 w646646
        have w694113 : (1 : ℝ) ≤ Fintype.card σ * Θ ^ 2 := one_le_mul_of_one_le_of_one_le hM1 (one_le_pow₀ w650868)
        linarith
  have w168476 : 3 * sc.T ^ 2 * ε ≤ (sc.T ^ c₁)⁻¹ := by
    have w236722 : 0 < sc.T ^ c₁ := by positivity
    calc 3 * sc.T ^ 2 * ε = (3 / sc.T) * (sc.T ^ c₁)⁻¹ := by
          rw [w262948]; field_simp; ring
      _ ≤ 1 * (sc.T ^ c₁)⁻¹ := by
          gcongr
          rw [div_le_one w404670]; linarith
      _ = (sc.T ^ c₁)⁻¹ := one_mul _
  have w405464 : 2 * (20 * sc.T * (1 + Real.log (sc.T / ε))) ≤ sc.G := by
    have e1 : sc.T / ε = sc.T ^ (c₁ + 4) := by rw [w262948, div_inv_eq_mul]; ring
    have e2 : Real.log (sc.T / ε) ≤ (c₁ + 4) * sc.T := by
      rw [e1, Real.log_pow]
      push_cast
      have := Real.log_le_sub_one_of_pos w404670
      have h0 : (0 : ℝ) ≤ c₁ + 4 := by positivity
      exact mul_le_mul_of_nonneg_left (by linarith) h0
    have w694113 : ((c₁ : ℝ) + 5) ≤ sc.T ^ (c₁ + 5) := by
      have h1 : ((c₁ + 5 : ℕ) : ℝ) < 2 ^ (c₁ + 5) := by exact_mod_cast Nat.lt_two_pow_self
      have h2 : (2 : ℝ) ^ (c₁ + 5) ≤ sc.T ^ (c₁ + 5) := pow_le_pow_left₀ (by norm_num) (by linarith) _
      push_cast at h1
      linarith
    have w033666 : sc.T ^ (c₁ + 9) = sc.T ^ 2 * sc.T ^ 2 * sc.T ^ (c₁ + 5) := by ring
    have w574061 : sc.T ^ (c₁ + 9) ≤ sc.T ^ c := pow_le_pow_right₀ (by linarith) (by omega)
    have hβ : sc.T ^ c ≤ g.β := w907243.2.2.2.1
    have w195375 : 1 ≤ g.β := (one_le_pow₀ (by linarith)).trans hβ
    have w727708 : sc.T ^ c ≤ (g.β * sc.T) ^ c := pow_le_pow_left₀ w404670.le (le_mul_of_one_le_left w404670.le w195375) _
    have hTs : 100 * sc.T ≤ sc.T ^ 2 := (mul_le_mul_of_nonneg_right hT w404670.le).trans (pow_two sc.T).symm.le
    have w560937 : (40 : ℝ) ≤ sc.T ^ 2 := by linarith
    have w944431 : 0 ≤ sc.T ^ 2 := by positivity
    have w586233 : 40 * ((c₁ : ℝ) + 5) * sc.T ^ 2 ≤ sc.T ^ (c₁ + 9) := by
      have h1 : 40 * ((c₁ : ℝ) + 5) ≤ sc.T ^ 2 * sc.T ^ (c₁ + 5) := mul_le_mul w560937 w694113 (by positivity) w944431
      rw [w033666]
      calc 40 * ((c₁ : ℝ) + 5) * sc.T ^ 2 ≤ sc.T ^ 2 * sc.T ^ (c₁ + 5) * sc.T ^ 2 :=
            mul_le_mul_of_nonneg_right h1 w944431
        _ = sc.T ^ 2 * sc.T ^ 2 * sc.T ^ (c₁ + 5) := by ring
    have w734877 : 40 * sc.T * (1 + Real.log (sc.T / ε)) ≤ 40 * sc.T * (1 + (c₁ + 4) * sc.T) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have w414016 : sc.T ≤ sc.T ^ 2 := by linarith
    have w089285 : 40 * sc.T * (1 + (c₁ + 4) * sc.T) ≤ 40 * ((c₁ : ℝ) + 5) * sc.T ^ 2 := by linarith
    linarith
  refine ⟨fun u hu => ?_, hA.1, hA.2, mul_nonneg w646646 (sq_nonneg Θ), mul_nonneg w631381 (sq_nonneg Θ), hF, w804405, w133356,
    w168476, w405464, by exact_mod_cast (show 200 ≤ c by omega), hT, hε0, w316566⟩
  have hd := (hca c w466561 w sc g w907243 hG e st m l L q₀ N Q H hC J u hu).1 B' Z w182151
  refine ⟨hd, (hcell u hu).1, (hcell u hu).2, ?_⟩
  have w732630 : (0 : ℝ) < σ' := by linarith
  have hρ : sc.G ^ 5 ≤ (R : ℝ) / σ' := by
    rw [le_div_iff₀ w732630]; linarith
  have hIn := hcb c w787745 w sc g w907243 hG e st m l L q₀ N Q H hC J u hu _ hρ
  have h1 := w893925 _ hσ1 hIn (v908891 B' Z) w182151
  have h2 : dist (σ' • (w153456.w884070 e (fun α => (J α).tow223076.tow889322) u N).Y (v908891 B' Z))
      (σ' • (w828377 e (fun α => (J α).tow223076.tow889322) u N).Y Z ⊞₂ σ' • w851296 w.A.tow058570 B') ≤ σ' * ε := by
    rw [w703644.w209994, ← w903466.w658576, w903466.v039638]
    exact mul_le_mul_of_nonneg_left hd σ'.2
  rw [dist_comm] at h1
  linarith [dist_triangle (w904492.w381057 R (σ' • (w153456.w884070 e (fun α => (J α).tow223076.tow889322) u N).Y (v908891 B' Z)))
    (σ' • (w153456.w884070 e (fun α => (J α).tow223076.tow889322) u N).Y (v908891 B' Z))
    (σ' • (w828377 e (fun α => (J α).tow223076.tow889322) u N).Y Z ⊞₂ σ' • w851296 w.A.tow058570 B')]

end w920300.v307400.w052011
