module

public import P.M53687
public import P.M24607
public import P.M47371

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w153456

open w883580 w357961 w357961.w080701 w903466 w920300.w502244 w920300.v307400 w920300.w477961

theorem w766324 (hS : w416668) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ] [DecidableEq σ] (e : w561867 Pl w776805 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      w780015 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (w716763 : ℝ), 2 ≤ w716763 → w152899 e N 1 w716763 → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.w514595 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k → (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ → sc.G ^ 3 < ((σ' : ℝ) + hi) * sc.G + 3 →
    ∀ (Z : w131897 → Box N), w369767 Z → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D : w904492.v999155 w.A.M k, (∀ u, D.g u = w320320 (ν u)) →
      (∀ u, dist (D.z u) (σ' • (w828377 e (fun α => (J α).tow223076.tow889322) (ν u) N).Y Z) ≤ e₀) →
      k * σ' * w249205 sc.n st - w216725 e sc.n st - (c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log w716763 / w716763) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) +
          k * σ' * (sc.T ^ c₁)⁻¹) ≤
        w530770 (D.v565840.v892529 ((s : ℚ), 1)) ((w828377 e (fun α => (J α).tow223076.tow889322) s N).Y Z) := by
  obtain ⟨c₀, -, w359813⟩ := w400899 hS c₁
  refine ⟨c₀, ?_⟩
  intro c hc w sc g w907243 hG Pl w776805 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hs hhi hlh w716763 w605446 w328243 Θ w394628 w870383 J k ν hν hk
    w602379 w198784 σ' hσ1 w733617 w253264 hΛ w619423 Z w336062 e₀ he₀ s w944985 w109850 D w105040 hDz
  obtain ⟨w579418, hε, hb, -⟩ := w359813 c hc w sc g w907243 hG e st m l L q₀ N Q H hC lo hi hs hhi Θ w870383 J σ' w733617 w619423 Z w336062
  obtain ⟨hsq, w375690, -, -⟩ := w084174 e sc.n w579418
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w259957 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have w094699 : 0 ≤ hi := by linarith
  have w316566 : (sc.T ^ (c₁ + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hS : ∑ u, w225675 (D.z u) ≤ k * (e₀ + σ' * (sc.T ^ (c₁ + 1))⁻¹) + (e₀ + hi * sc.T) := by
    have h1 : ∑ u, w225675 (D.z u) ≤ ∑ _u : Fin k, (e₀ + σ' * (sc.T ^ (c₁ + 1))⁻¹) :=
      Finset.sum_le_sum fun u _ => w850166 (hDz u) (hε _ (w198784 u))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    nlinarith [mul_nonneg w094699 (by linarith : (0 : ℝ) ≤ sc.T)]
  have key := w508885 D s _ (Nat.cast_nonneg k) he₀ σ'.2 hT (w354021 (by linarith) c₁) w316566 (hε s w944985)
    (hb s w944985) w094699 w253264 hS
  rw [hsq, w375690]
  have hX : 0 ≤ (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log w716763 / w716763) + k)) :=
    mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg w094699 (Real.sqrt_nonneg _))
      (Nat.cast_nonneg _)))
  have hE : (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      ((k : ℝ) + 1) * e₀ * ((c : ℝ) * Θ ^ 2 * √(Fintype.card σ : ℝ)) := by ring
  have hD : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log w716763 / w716763) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log w716763 / w716763) + k)) +
        (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  rw [hD, hE]
  refine le_trans ?_ key
  simp only [mul_zero, sub_zero, zero_sub]
  rw [add_assoc]
  exact neg_le_neg (le_add_of_nonneg_left hX)

theorem w167998 (hS : w416668) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ] [DecidableEq σ] (e : w561867 Pl w776805 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      w780015 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (w716763 : ℝ), 2 ≤ w716763 → w152899 e N 1 w716763 → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.w514595 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ → sc.G ^ 3 < ((σ' : ℝ) + hi) * sc.G + 3 →
    ∀ (Z : w131897 → Box N), w369767 Z → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ v : ℤ, (v = 0 ∨ v = 1) → (∀ u, ν u ≠ v) → s ≠ v →
    ∀ D : w904492.v999155 w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = w320320 (ν u)) →
      (∀ u : Fin k, dist (D.z u.castSucc) (σ' • (w828377 e (fun α => (J α).tow223076.tow889322) (ν u) N).Y Z) ≤ e₀) →
      D.g (Fin.last k) = w320320 v →
      dist (D.z (Fin.last k)) (lo.toNNReal • w851296 w.A.tow058570 (w938815 e v Z)) ≤ e₀ →
      k * σ' * w249205 sc.n st - w216725 e sc.n st + lo * w750798 e sc.n st - (c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log w716763 / w716763) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) +
          k * σ' * (sc.T ^ c₁)⁻¹) ≤
        w530770 (D.v565840.v892529 ((s : ℚ), 1)) ((w828377 e (fun α => (J α).tow223076.tow889322) s N).Y Z) := by
  obtain ⟨c₀, -, w359813⟩ := w400899 hS c₁
  refine ⟨c₀, ?_⟩
  intro c hc w sc g w907243 hG Pl w776805 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hs hhi hlh w716763 w605446 w328243 Θ w394628 w870383 J k ν hν hk
    w198784 σ' hσ1 w733617 w253264 hΛ w619423 Z w336062 e₀ he₀ s w944985 w109850 v w573381 w275676 w401429 D w105040 hDz w279917 w530513
  obtain ⟨w579418, hε, hb, w707145⟩ := w359813 c hc w sc g w907243 hG e st m l L q₀ N Q H hC lo hi hs hhi Θ w870383 J σ' w733617 w619423 Z w336062
  obtain ⟨hsq, w375690, w974735, w815067⟩ := w084174 e sc.n w579418
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w259957 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have w971163 : 0 ≤ lo := by linarith
  have w094699 : 0 ≤ hi := by linarith
  have w316566 : (sc.T ^ (c₁ + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hS : ∑ u, w225675 (D.z u) ≤ k * (e₀ + σ' * (sc.T ^ (c₁ + 1))⁻¹) + (e₀ + hi * sc.T) := by
    rw [Fin.sum_univ_castSucc]
    have h1 : ∑ u : Fin k, w225675 (D.z u.castSucc) ≤ ∑ _u : Fin k, (e₀ + σ' * (sc.T ^ (c₁ + 1))⁻¹) :=
      Finset.sum_le_sum fun u _ => w850166 (hDz u) (hε _ (w198784 u))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have h2 := w850166 w530513 (w707145 (fun z π => e.w381272 v z (e.up π)))
    rw [Real.coe_toNNReal _ w971163] at h2
    have h3 : lo * sc.T ≤ hi * sc.T := mul_le_mul_of_nonneg_right hlh (by linarith)
    linarith
  have key := w508885 D s _ (Nat.cast_nonneg k) he₀ σ'.2 hT (w354021 (by linarith) c₁) w316566 (hε s w944985)
    (hb s w944985) w094699 w253264 hS
  rw [hsq, w375690, w974735]
  have hX : 0 ≤ (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log w716763 / w716763) + k)) :=
    mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg w094699 (Real.sqrt_nonneg _))
      (Nat.cast_nonneg _)))
  have hE : (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      ((k : ℝ) + 1) * e₀ * ((c : ℝ) * Θ ^ 2 * √(Fintype.card σ : ℝ)) := by ring
  have hD : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log w716763 / w716763) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log w716763 / w716763) + k)) +
        (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  rw [hD, hE]
  refine le_trans ?_ key
  simp only [mul_zero, sub_zero, add_zero, zero_sub]
  rw [add_assoc]
  exact neg_le_neg (le_add_of_nonneg_left hX)

theorem w396328 (hS : w416668) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ] [DecidableEq σ] (e : w561867 Pl w776805 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      w780015 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (w716763 : ℝ), 2 ≤ w716763 → w152899 e N 1 w716763 → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.w514595 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ → sc.G ^ 3 < ((σ' : ℝ) + hi) * sc.G + 3 →
    ∀ (Z : w131897 → Box N), w369767 Z → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D : w904492.v999155 w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = w320320 (ν u)) →
      (∀ u : Fin k, dist (D.z u.castSucc) (σ' • (w828377 e (fun α => (J α).tow223076.tow889322) (ν u) N).Y Z) ≤ e₀) →
      D.g (Fin.last k) = w904492.w004295 OnePoint.infty →
      dist (D.z (Fin.last k)) (hi.toNNReal • w851296 w.A.tow058570 (w201639 e Z)) ≤ e₀ →
      k * σ' * w249205 sc.n st + hi * w849750 e sc.n st - (c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log w716763 / w716763) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) +
          k * σ' * (sc.T ^ c₁)⁻¹) ≤
        w530770 (D.v565840.v892529 ((s : ℚ), 1)) ((w828377 e (fun α => (J α).tow223076.tow889322) s N).Y Z) := by
  obtain ⟨c₀, -, w359813⟩ := w400899 hS c₁
  refine ⟨c₀, ?_⟩
  intro c hc w sc g w907243 hG Pl w776805 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hs hhi hlh w716763 w605446 w328243 Θ w394628 w870383 J k ν hν hk
    w198784 σ' hσ1 w733617 w253264 hΛ w619423 Z w336062 e₀ he₀ s w944985 w109850 D w105040 hDz w279917 w530513
  obtain ⟨w579418, hε, hb, w707145⟩ := w359813 c hc w sc g w907243 hG e st m l L q₀ N Q H hC lo hi hs hhi Θ w870383 J σ' w733617 w619423 Z w336062
  obtain ⟨hsq, w375690, w974735, w815067⟩ := w084174 e sc.n w579418
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w259957 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have w971163 : 0 ≤ lo := by linarith
  have w094699 : 0 ≤ hi := by linarith
  have w316566 : (sc.T ^ (c₁ + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hS : ∑ u, w225675 (D.z u) ≤ k * (e₀ + σ' * (sc.T ^ (c₁ + 1))⁻¹) + (e₀ + hi * sc.T) := by
    rw [Fin.sum_univ_castSucc]
    have h1 : ∑ u : Fin k, w225675 (D.z u.castSucc) ≤ ∑ _u : Fin k, (e₀ + σ' * (sc.T ^ (c₁ + 1))⁻¹) :=
      Finset.sum_le_sum fun u _ => w850166 (hDz u) (hε _ (w198784 u))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have h2 := w850166 w530513 (w707145 (fun z x => z (w716979 e x)))
    rw [Real.coe_toNNReal _ w094699] at h2
    have h3 : hi * sc.T ≤ hi * sc.T := mul_le_mul_of_nonneg_right le_rfl (by linarith)
    linarith
  have key := w508885 D s _ (Nat.cast_nonneg k) he₀ σ'.2 hT (w354021 (by linarith) c₁) w316566 (hε s w944985)
    (hb s w944985) w094699 w253264 hS
  rw [hsq, w815067]
  have hX : 0 ≤ (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log w716763 / w716763) + k)) :=
    mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg w094699 (Real.sqrt_nonneg _))
      (Nat.cast_nonneg _)))
  have hE : (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      ((k : ℝ) + 1) * e₀ * ((c : ℝ) * Θ ^ 2 * √(Fintype.card σ : ℝ)) := by ring
  have hD : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log w716763 / w716763) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log w716763 / w716763) + k)) +
        (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  rw [hD, hE]
  refine le_trans ?_ key
  simp only [mul_zero, add_zero, zero_sub]
  rw [add_assoc]
  exact neg_le_neg (le_add_of_nonneg_left hX)

end w920300.v307400.w153456
