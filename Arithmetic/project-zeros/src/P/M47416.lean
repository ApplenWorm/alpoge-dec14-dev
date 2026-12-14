module

public import P.M94808
public import P.M08898
public import P.M92190
public import P.M38214
public import P.M54038
public import P.M72055
public import P.M02033
public import P.M48199

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w829765

open w883580 w357961 w357961.w080701 w903466 w904492 w920300.w502244 w920300.v307400 w920300.v307400.w153456 w883580.w642899

set_option maxHeartbeats 800000 in
open Classical in
theorem w615190 (hS : w416668) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ] [DecidableEq σ] (e : w561867 Pl w776805 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      w780015 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (J : ∀ α, w.w514595 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) → (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' →
      ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ (B' : w131897 → Box Q) (Z : w131897 → Box N), w369767 (v908891 B' Z) → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ (D : w904492.v999155 w.A.M k) (δ : ℝ), 0 ≤ δ →
      (∀ u, dist (D.z u) (σ' • (w884070 e (fun α => (J α).tow223076.tow889322) (ν u) N).Y (v908891 B' Z)) ≤ δ) →
      sc.ω.w953472 ((sc.T ^ c₁)⁻¹ + ((k : ℝ) + 1) ^ 2 * Real.log (2 * H) / sc.ω.Λ) fun P =>
        Function.Injective (fun v => (ν v : ZMod P)) ∧ (∀ v, (ν v : ZMod P) ≠ (s : ZMod P)) ∧
        ∀ z : OnePoint (w637941 P) → (w.A.res P).M.F, (∀ v, z (w332670 P ν v) = w.A.w420401 P (D.z v)) →
          k * σ' * w249205 sc.n st - w216725 e sc.n st - 2 * Fintype.card Pl -
              (k * (δ + σ' * (sc.T ^ c₁)⁻¹) * √(w249205 sc.n st + Fintype.card σ) +
                (sc.T ^ c₁)⁻¹ * (k * (σ' * (√(2 * w249205 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) +
                  (sc.T ^ c₁)⁻¹)))) ≤
            w530770 (w926984 (P : ℕ) (Finset.univ.image (w332670 P ν)) z ((s : w637941 P) : OnePoint (w637941 P)))
              (w.A.w420401 P ((w479061 e (fun α => (J α).tow223076.tow889322) s).Y (fun o => w961946 (B' o) (Z o)))) := by
  obtain ⟨w809109, hL⟩ := w658711.w924603 hS c₁
  obtain ⟨cN, hN⟩ := w018246.w829654 hS c₁
  refine ⟨w809109 + cN + 20, ?_⟩
  intro c hc w sc g w106278 hG Pl w776805 σ _ _ _ _ e st m l L q₀ N Q _ _ H w181343 lo hi hsupp hhi hlh
    J k ν w544014 w602379 w198784 σ' hσ1 w733617 w293437 w757845 B' Z w182151 s w944985 w109850 D δ hδ hD
  have hT := sc.w487912
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w743664 := sc.w935568
  have hε0 : (0 : ℝ) ≤ (sc.T ^ c₁)⁻¹ := inv_nonneg.2 (pow_nonneg w404670.le _)
  have w316566 : (sc.T ^ c₁)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ w857782)
  have hR' := w106278
  unfold w111917 w386538 at hR'
  obtain ⟨⟨-, -⟩, -, -, w874779, -, -, -, -, w594193⟩ := hR'
  have w814361 := g.w751549
  have w236722 : sc.T ≤ sc.T ^ c := le_self_pow₀ w857782 (by omega)
  have w195375 : 1 < g.β := by linarith
  have w879478 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T := by
    have := Real.rpow_le_rpow_of_exponent_le w857782 (show (1 : ℝ) / 100 ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have w752295 : (k : ℝ) ≤ sc.T := w602379.trans w879478
  have w220706 : (Fintype.card σ : ℝ) ≤ sc.T := w181343.card_le.trans w879478
  have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have w732630 : (0 : ℝ) ≤ σ' := σ'.2
  have w259957 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have w206306 : (1 : ℝ) ≤ lo := le_trans w259957 w733617
  have w094699 : (0 : ℝ) ≤ hi := by linarith
  set X : ℝ := (σ' : ℝ) * sc.G * sc.T with w836095
  have w966046 : 0 ≤ X := mul_nonneg (mul_nonneg w732630 (by linarith)) w404670.le
  have w029736 : sc.T ^ 2 ≤ X := by
    have : sc.T * sc.T ≤ X := by
      rw [w836095]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [w259957, w743664, w404670]) w404670.le
    linarith only [this]
  have w068256 : (σ' : ℝ) * sc.T ≤ X := by
    have : (σ' : ℝ) * 1 ≤ σ' * sc.G := mul_le_mul_of_nonneg_left (by linarith) w732630
    rw [w836095]
    exact mul_le_mul_of_nonneg_right (by linarith only [this]) w404670.le
  have hX1 : (1 : ℝ) ≤ X := by nlinarith only [w029736, w857782]
  have w555566 : (σ' : ℝ) * sc.T * sc.T ^ 4 ≤ X ^ 3 := by
    have h1 : sc.T ^ 4 ≤ X ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) w029736 2
      rwa [← pow_mul] at this
    calc (σ' : ℝ) * sc.T * sc.T ^ 4 ≤ X * X ^ 2 := mul_le_mul w068256 h1 (by positivity) w966046
      _ = X ^ 3 := by ring
  have w119855 := w181343.w587268
  have w823810 : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hΛ := sc.ω.w077387
  have w057116 : 0 ≤ Real.log (2 * H) / sc.ω.Λ := div_nonneg w823810 hΛ.le
  have hdiff : ∀ a b : ℤ, (|a| : ℝ) ≤ H → (|b| : ℝ) ≤ H → a ≠ b →
      sc.ω.w953472 (Real.log (2 * H) / sc.ω.Λ) fun P => ¬ ((P : ℕ) : ℤ) ∣ (a - b) := by
    intro a b ha hb hab
    have w713276 : a - b ≠ 0 := sub_ne_zero.mpr hab
    refine v052466.w953472.mono sc.ω (w883580.w368653.w197660 sc.ω w713276) ?_ (fun P _ h => h)
    have h1 : (0 : ℝ) < |((a - b : ℤ) : ℝ)| := abs_pos.mpr (by exact_mod_cast w713276)
    have h2 : |((a - b : ℤ) : ℝ)| ≤ 2 * H := by
      push_cast
      calc |(a : ℝ) - b| ≤ |(a : ℝ)| + |(b : ℝ)| := abs_sub _ _
        _ ≤ 2 * H := by linarith
    exact div_le_div_of_nonneg_right (Real.log_le_log h1 h2) hΛ.le
  have hM2 := v052466.w600634 sc.ω (Finset.univ.filter fun i : Fin k × Fin k => i.1 ≠ i.2)
    (fun _ => Real.log (2 * H) / sc.ω.Λ) (fun i P => ¬ ((P : ℕ) : ℤ) ∣ (ν i.1 - ν i.2))
    fun i hi => hdiff _ _ (w198784 _) (w198784 _) fun h => (Finset.mem_filter.1 hi).2 (w544014 h)
  have hM3 := v052466.w600634 sc.ω (Finset.univ : Finset (Fin k))
    (fun _ => Real.log (2 * H) / sc.ω.Λ) (fun u P => ¬ ((P : ℕ) : ℤ) ∣ (s - ν u))
    fun u _ => hdiff _ _ w944985 (w198784 u) (w109850 u)
  have hM1 := hL c (by omega) w sc g w106278 hG e st m l L q₀ N Q H w181343 J ν w602379 w198784 s w944985 B' Z w182151
  refine v052466.w953472.mono sc.ω (v052466.w953472.v873474 sc.ω (v052466.w953472.v873474 sc.ω hM1 hM2) hM3) ?_ ?_
  · rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
    have hcard : ((Finset.univ.filter fun i : Fin k × Fin k => i.1 ≠ i.2).card : ℝ) ≤ (k : ℝ) * k := by
      have := Finset.card_filter_le (Finset.univ : Finset (Fin k × Fin k)) (fun i => i.1 ≠ i.2)
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at this
      exact_mod_cast this
    have e1 : ((k : ℝ) + 1) ^ 2 * Real.log (2 * H) / sc.ω.Λ =
        ((k : ℝ) + 1) ^ 2 * (Real.log (2 * H) / sc.ω.Λ) := by ring
    rw [e1]
    nlinarith only [mul_le_mul_of_nonneg_right hcard w057116, mul_nonneg (by linarith : (0 : ℝ) ≤ k + 1) w057116]
  rintro P w572634 ⟨⟨w833458, hs1⟩, w344415⟩
  haveI : Fact (P : ℕ).Prime := ⟨P.prop⟩
  have w134757 : 7 ≤ (P : ℕ) := sc.ω.w899016 P w572634
  have hP0 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) := Nat.cast_nonneg _
  have hinj : Function.Injective fun u => ((ν u : ℤ) : ZMod (P : ℕ)) := by
    intro u v huv
    by_contra w713276
    exact hs1 (v, u) (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => w713276 h.symm⟩)
      ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 huv)
  refine ⟨hinj, fun v h => w344415 v (Finset.mem_univ v) ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h), ?_⟩
  intro z hz
  have w498202 : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.w694196 P w572634).2
  have w006016 : sc.lo ≤ ((P : ℕ) : ℝ) := (sc.w694196 P w572634).1
  have w740289 : ∀ A : ℝ, 0 ≤ A → 2 * A ≤ X ^ 3 → A ≤ ((P : ℕ) : ℝ) := by
    intro A hA h
    have h1 : (2 * A) ^ 2 ≤ (X ^ 3) ^ 2 := pow_le_pow_left₀ (by linarith) h 2
    have h2 : (X ^ 3) ^ 2 ≤ X ^ c := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hX1 (by omega)
    have h3 : sc.Y ^ 2 ≤ (2 * ((P : ℕ) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h4 := sc.w470370
    nlinarith only [h1, h2, h3, h4, w757845, hA, hP0]
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
  have hUX : w369767 fun o => w961946 (B' o) (Z o) := w369767.comp w182151 w876560
  have w551961 := sc.w282656
  have hτ1 : sc.τ ≤ 1 := by
    have he := sc.w126749
    have h0 : 0 ≤ sc.e / sc.T := div_nonneg he.le w404670.le
    have w860464 : 1 / sc.T ≤ 1 := by rw [div_le_one w404670]; linarith
    have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one w404670]; linarith [sc.w174030]
    exact sc.w840497.trans (pow_le_one₀ h0 h1)
  have hle : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.τ * Q α := fun α => by
    have w754179 := (J α).hat
    have h2 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0 w498202 _
    have w597482 : 0 ≤ sc.Y ^ sc.n := le_trans (pow_nonneg hP0 _) h2
    push_cast
    linarith
  have hm : ∀ α, (P : ℕ) ^ sc.n ≤ Q α := fun α => by
    have h1 := hle α
    have w190203 : (0 : ℝ) ≤ Q α := Nat.cast_nonneg _
    have h2 : sc.τ * Q α ≤ Q α := mul_le_of_le_one_left w190203 hτ1
    exact_mod_cast h1.trans h2
  obtain ⟨E, w904687, w748464⟩ := w177933 (X := fun α o => w961946 (B' o) (Z o) α) hUX hm
  have w515585 : w098394 sc.τ E (fun α => w136914 fun o => w961946 (B' o) (Z o) α) := by
    refine ⟨w904687, fun α => (w748464 α).trans ?_⟩
    have w190203 : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
    rw [div_le_iff₀ w190203]
    exact hle α
  obtain ⟨hx, -, hy⟩ := w833458 w134757 E w515585
  have hst : ∀ α, w849085 sc.n (st α) := fun α => by
    obtain ⟨h1, h2, h3, h4⟩ := w181343.w321324 α
    exact ⟨h1, h2, h3, fun j hj => h4 j (le_trans w181343.depth hj)⟩
  have w497691 : ∀ α j μ, st α j μ ≠ 0 → 1 < μ ∧ μ < hi + 1 := by
    intro α j μ w713276
    obtain ⟨i, -, hi'⟩ := w181343.supp α j μ w713276
    simp only [w566519.w158275, Set.mem_Ioc] at hi'
    have w354342 : 1 ≤ Real.exp (i * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.w890138.le)
    have h1 : g.β * 1 ≤ g.β * Real.exp (i * g.η) := mul_le_mul_of_nonneg_left w354342 w814361.le
    exact ⟨by linarith [hi'.1], by linarith [(hsupp α j μ w713276).2]⟩
  have w143865 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.w098468
  have w722820 : 1 ≤ Real.log sc.Y := by
    have h3 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
    have w169846 : (3 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ (P : ℕ) by omega)
    have := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ sc.Y by linarith)
    rwa [Real.log_exp] at this
  have w517172 : (sc.n : ℝ) ≤ sc.T := by nlinarith only [sc.w746105, w722820, w143865]
  have w785646 : hi ≤ σ' * sc.T / 4 := by
    have := mul_le_mul_of_nonneg_right w752295 w732630
    linarith only [this, w293437]
  have hp : 16 * (sc.n : ℝ) ^ 2 * (k + 2) * hi ≤ (P : ℕ) := by
    refine w740289 _ (mul_nonneg (by positivity) w094699) ?_
    have a1 : 16 * (sc.n : ℝ) ^ 2 ≤ 16 * sc.T ^ 2 := by nlinarith only [w517172, w143865]
    have a2 : 16 * (sc.n : ℝ) ^ 2 * (k + 2) ≤ 16 * sc.T ^ 2 * (3 * sc.T) :=
      mul_le_mul a1 (by linarith) (by linarith) (by positivity)
    have a3 := mul_le_mul a2 w785646 w094699 (mul_nonneg (by positivity) (by linarith))
    have w694113 : 16 * sc.T ^ 2 * (3 * sc.T) * (σ' * sc.T / 4) = 12 * (σ' * sc.T ^ 4) := by ring
    have w033666 : (σ' : ℝ) * sc.T * sc.T ^ 4 = sc.T * (σ' * sc.T ^ 4) := by ring
    have h5 : 0 ≤ (σ' : ℝ) * sc.T ^ 4 := by positivity
    nlinarith only [a3, w694113, w033666, h5, w555566, hT]
  have w053266 : hi + 1 ≤ ((P : ℕ) : ℝ) := by
    have h1 : (32 : ℝ) ≤ 16 * (sc.n : ℝ) ^ 2 * (k + 2) := by
      nlinarith only [hn1, w532320, mul_nonneg (sq_nonneg (sc.n : ℝ)) w532320]
    have h2 := mul_le_mul_of_nonneg_right h1 w094699
    linarith
  have hsq : w249205 sc.n st ≤ Fintype.card σ * m :=
    w018246.w131142 w181343.w321324 w181343.le_one (by linarith : (0 : ℝ) < lo) hsupp hhi
  have w459353 : (m : ℝ) ≤ sc.T := le_trans (by exact_mod_cast w181343.depth) w517172
  have w707094 : w249205 sc.n st ≤ sc.T ^ 2 := by
    have := mul_le_mul w220706 w459353 (Nat.cast_nonneg _) w404670.le
    nlinarith only [this, hsq]
  have w119461 : ∑ α, Real.log (Q α) ≤ sc.T ^ 2 := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => w181343.w328857 α
      _ = Fintype.card σ * (sc.T / 100) := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T ^ 2 := by nlinarith only [w220706, w404670, hT]
  have haN : √(2 * w249205 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) ≤ 3 * sc.T := by
    calc √(2 * w249205 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) ≤ √((3 * sc.T) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith only [w707094, w119461, w220706, w857782])
      _ = 3 * sc.T := Real.sqrt_sq (by linarith)
  have hnx : ∀ u, w225675 (w.A.w420401 P ((w884070 e (fun α => (J α).tow223076.tow889322) (ν u) N).Y (v908891 B' Z))) ≤
      √(2 * w249205 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) := by
    intro u
    rw [v746865.w466093]
    rcases isEmpty_or_nonempty σ with w789497 | w789497
    · have hQs : Subsingleton (Box Q) := ⟨fun a b => funext fun α => isEmptyElim α⟩
      have h1 : (fun o => (v908891 B' Z o).1) = fun _ => (fun α => isEmptyElim α : Box Q) := by
        funext o
        exact Subsingleton.elim _ _
      have h0 : (w884070 e (fun α => (J α).tow223076.tow889322) (ν u) N).Y (v908891 B' Z) = 0 := by
        show (v477383.v663963 (fun V : Box Q × Box N => w961946 V.1 V.2) w876560
            (w479061 e (fun α => (J α).tow223076.tow889322) (ν u))).Y (v908891 B' Z) ⊞₂
            (1 : ℝ≥0) • w851296 w.A.tow058570 (fun o => (v908891 B' Z o).1) = 0
        rw [h1, w246748, w903466.v171606, w360789]
        show w889322.w467756 _ _ = 0
        simp [w889322.w467756, w381257, Finset.univ_eq_empty]
      rw [h0]
      simp [w225675]
    · have h := (hN c (by omega) w sc g w106278 hG e st m l L q₀ N Q H w181343 J (ν u) (w198784 u) B' Z w182151).2.1
      have hc1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
      exact (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))
  have w286368 : w225675 (w.A.w420401 P ((w479061 e (fun α => (J α).tow223076.tow889322) s).Y (fun o => w961946 (B' o) (Z o)))) ≤
      √(w249205 sc.n st + Fintype.card σ) := by
    rw [v746865.w466093]
    rcases isEmpty_or_nonempty σ with w789497 | w789497
    · have h0 : (w479061 e (fun α => (J α).tow223076.tow889322) s).Y (fun o => w961946 (B' o) (Z o)) = 0 := by
        show w889322.w467756 _ _ = 0
        simp [w889322.w467756, w381257, Finset.univ_eq_empty]
      rw [h0]
      simp [w225675]
    · have h := (hN c (by omega) w sc g w106278 hG e st m l L q₀ N Q H w181343 J s w944985 B' Z w182151).1
      have hc1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
      exact (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))
  have hsize : 8 * √(sc.n : ℝ) * (k * (σ' * (√(2 * w249205 sc.n st + 2 * ∑ α, Real.log (Q α) +
      2 * Fintype.card σ) + (sc.T ^ c₁)⁻¹))) ≤ (P : ℕ) := by
    have w595136 : 0 ≤ √(2 * w249205 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) + (sc.T ^ c₁)⁻¹ :=
      add_nonneg (Real.sqrt_nonneg _) hε0
    refine w740289 _ (mul_nonneg (by positivity) (mul_nonneg w532320 (mul_nonneg w732630 w595136))) ?_
    have hsn : √(sc.n : ℝ) ≤ sc.T := by
      calc √(sc.n : ℝ) ≤ √(sc.T ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [w517172, w857782])
        _ = sc.T := Real.sqrt_sq w404670.le
    have w747348 : (σ' : ℝ) * (√(2 * w249205 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) +
        (sc.T ^ c₁)⁻¹) ≤ σ' * (4 * sc.T) := mul_le_mul_of_nonneg_left (by linarith) w732630
    have w583709 := mul_le_mul w752295 w747348 (mul_nonneg w732630 w595136) w404670.le
    have w462446 := mul_le_mul (show 8 * √(sc.n : ℝ) ≤ 8 * sc.T by linarith) w583709
      (mul_nonneg w532320 (mul_nonneg w732630 w595136)) (by linarith)
    have w694113 : 8 * sc.T * (sc.T * (σ' * (4 * sc.T))) = 32 * (σ' * sc.T ^ 3) := by ring
    have w033666 : (σ' : ℝ) * sc.T * sc.T ^ 4 = sc.T ^ 2 * (σ' * sc.T ^ 3) := by ring
    have h5 : 0 ≤ (σ' : ℝ) * sc.T ^ 3 := mul_nonneg w732630 (pow_nonneg w404670.le 3)
    have w911673 : 100 * (σ' * sc.T ^ 3) ≤ sc.T ^ 2 * (σ' * sc.T ^ 3) := mul_le_mul_of_nonneg_right (by nlinarith only [hT]) h5
    nlinarith only [w462446, w694113, w033666, h5, w911673, w555566]
  have hzr : ∀ u, dist (w.A.w420401 P (D.z u))
      (σ' • w.A.w420401 P ((w884070 e (fun α => (J α).tow223076.tow889322) (ν u) N).Y (v908891 B' Z))) ≤ δ := by
    intro u
    rw [← v746865.w817772]
    exact (w.w429674 P _ _).trans (hD u)
  have key := w920300.w442165.w871785 w e st sc.n hst w181343.w284285 w181343.le_one hsupp w206306 hlh hhi w497691 P w134757 w053266
    E w904687 ν hinj σ' w733617
    (fun u => w.A.w420401 P ((w884070 e (fun α => (J α).tow223076.tow889322) (ν u) N).Y (v908891 B' Z)))
    (t := (sc.T ^ c₁)⁻¹) (δ₁ := δ)
    (w237649 := √(2 * w249205 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ)) hε0 hx hnx s
    (w.A.w420401 P ((w479061 e (fun α => (J α).tow223076.tow889322) s).Y (fun o => w961946 (B' o) (Z o)))) hy
    (fun u => w.A.w420401 P (D.z u)) hzr hp hsize z hz
  refine le_trans ?_ key
  have hc0 : (0 : ℝ) ≤ k * (δ + σ' * (sc.T ^ c₁)⁻¹) :=
    mul_nonneg w532320 (add_nonneg hδ (mul_nonneg w732630 hε0))
  have t1 := mul_le_mul_of_nonneg_left w286368 hc0
  linarith

end w920300.v307400.w829765
