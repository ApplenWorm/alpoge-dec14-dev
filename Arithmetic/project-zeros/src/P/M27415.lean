module
public import P.M53687
public import P.M71258
public import P.M82134
public import P.M99637
public import P.M05502
public import P.M58205
public import P.M63565
public import P.M02033
public import P.M17179
public import P.M99286
public import P.M25807

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400

open w883580 w357961 w357961.w080701 w903466 w920300.w502244

namespace w141896

theorem w631992 {M P m Θ T F ε y2 s2 : ℝ} (w646646 : 0 ≤ M) (hP : P ≤ M) (hm0 : 0 ≤ m)
    (hT : 2 ≤ T) (w463283 : M ≤ T) (w316566 : ε ≤ 1) (hF0 : 0 ≤ F) (hsq : s2 ≤ M * m)
    (hy2 : y2 ≤ s2 + P * m + ε) (w701545 : F ^ 2 ≤ M * Θ) (w601808 : F ^ 2 ≤ M * (T / 100))
    (w869464 : M = 0 ∨ (1 ≤ M ∧ m * 0.69 + 1 ≤ Θ ∧ m * 0.69 + 1 ≤ T / 100)) :
    1 ≤ M ^ 2 * Θ + 1 ∧ M * F ≤ M ^ 2 * Θ + 1 ∧ F + 1 ≤ 2 * (M ^ 2 * Θ + 1) ∧ F ≤ T ∧
      y2 ≤ 4 * (M ^ 2 * Θ + 1) ∧ y2 ≤ T ^ 2 := by
  have w404670 : 0 ≤ T := by linarith
  have w216720 : 4 ≤ T ^ 2 := by nlinarith
  have w022361 : P * m ≤ M * m := mul_le_mul_of_nonneg_right hP hm0
  have w137709 : 0 ≤ M * m := mul_nonneg w646646 hm0
  rcases w869464 with hM | ⟨hM1, w378224, hTm⟩
  · subst hM
    have w392273 : F ^ 2 ≤ 0 := by simpa using w701545
    have w164261 : F = 0 := by nlinarith [sq_nonneg F]
    subst w164261
    refine ⟨by simp, by simp, by norm_num, w404670, ?_, ?_⟩
    · simp at hsq w022361; linarith
    · simp at hsq w022361; linarith
  · have w650868 : 1 ≤ Θ := by linarith [mul_nonneg hm0 (by norm_num : (0 : ℝ) ≤ 0.69)]
    have w423507 : 0 ≤ Θ := by linarith
    have w918561 : 1 ≤ M * Θ := one_le_mul_of_one_le_of_one_le hM1 w650868
    have w432643 : M ≤ M * M := le_mul_of_one_le_left w646646 hM1
    have w854880 : M * Θ ≤ M ^  2 * Θ := by
      rw [pow_two]; exact mul_le_mul_of_nonneg_right w432643 w423507
    have w897543 : 0 ≤ M * Θ := by linarith
    have w444788 : F ≤ M * Θ := by
      have h2 : F ^ 2 ≤ (M *    Θ) ^ 2 := by nlinarith
      exact (pow_le_pow_iff_left₀ hF0 w897543 two_ne_zero).1 h2
    have w425988 : F ≤ T := by
      have h2 : F ^ 2 ≤ T ^     2 := by
        have := mul_le_mul_of_nonneg_right w463283 (by linarith : (0 : ℝ) ≤ T / 100)
        nlinarith
      exact (pow_le_pow_iff_left₀ hF0 w404670 two_ne_zero).1 h2
    have w269173 : M * F ≤ M ^ 2 * Θ := by
      calc M * F ≤ M * (M *     Θ) := mul_le_mul_of_nonneg_left w444788 w646646
        _ = M ^ 2 * Θ := by     ring
    have w426712 : M * (m * 0.69) ≤ M * Θ := mul_le_mul_of_nonneg_left (by linarith) w646646
    have w414218 : M * m ≤ T *  m := mul_le_mul_of_nonneg_right w463283 hm0
    have w815396 : T * (m * 0.69) ≤ T * (T / 100) := mul_le_mul_of_nonneg_left (by linarith) w404670
    refine ⟨by linarith, by     linarith, by linarith, w425988, ?_, ?_⟩
    · nlinarith
    · nlinarith

end w141896

private theorem w409104 {c c' : ℕ} (hcc : c ≤ c') {sc : w816080} {g : w566519} (hT : (100 : ℝ) ≤ sc.T)
    (w813904 : 1 ≤ g.β * sc.T) (hY : 0 ≤ sc.Y) {Pl w776805 σ : Type} [Fintype σ] {e : w561867 Pl w776805 σ} {st : σ → ℕ → ℝ → ℝ≥0}
    {m l L q₀ : ℕ} {N Q : σ → ℕ} {H : ℝ} (h : w780015 c' sc g e st m l L q₀ N Q H) :
    w780015 c sc g e st m l L q₀ N Q H := by
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have w236722 : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ w857782 hcc
  have w971392 : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ w813904 hcc
  refine { h with w265841 := fun α => ?_, w118401 := fun α => ?_, w311812 := fun α => ?_, w833329 := fun π => ?_ }
  · have h1 := h.w265841 α
    have h2 : (0 : ℝ) ≤ (q₀ : ℝ) ^ m := by positivity
    nlinarith
  · have h1 := h.w118401 α
    have h2 : (0 : ℝ) ≤ (N α : ℝ) := Nat.cast_nonneg _
    nlinarith
  · have h1 := h.w311812 α
    have h2 : (0 : ℝ) ≤ sc.Y ^ sc.n := pow_nonneg hY _
    nlinarith
  · have h1 := h.w833329 π
    have hH : 0 ≤ H := le_trans zero_le_one h.w587268
    have h2 : (0 : ℝ) ≤ (Q (e.lo π) : ℝ) := Nat.cast_nonneg _
    have h3 : H * (g.β * sc.T) ^ c * 1 * Q (e.lo π) ≤ H * (g.β * sc.T) ^ c' * 1 * Q (e.lo π) := by gcongr
    linarith

set_option maxHeartbeats 800000 in
theorem w712230 (hS : w416668) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ] [DecidableEq σ] (e : w561867 Pl w776805 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      w780015 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (J : ∀ α, w.w514595 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ) (hν : Function.Injective ν), 3 ≤ k → (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ v, (|ν v| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ s : ℤ, v477383.w318935 ν (s, 1) → (|s| : ℝ) ≤ H →
    ∀ Θ : ℝ, (∀ α, Real.log (Q α) ≤ Θ) → ∀ Z : w131897 → Box N, w369767 Z →
      w225675 ((v477383.w482450 hν (s, 1) σ' R fun v => w828377 e (fun α => (J α).tow223076.tow889322) (ν v) N).Y Z) ^ 2 ≤
        w249205 sc.n st - 2 * w216725 e sc.n st / (k * σ') +
          2 * Fintype.card Pl * sc.n * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 +
          c * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) / √(σ' : ℝ) + (sc.T ^ c₁)⁻¹ := by
  obtain ⟨w010438, hB⟩ := w761928.w546903 hS (2 * c₁ + 60)
  obtain ⟨cS, w898539⟩ := w925296 hS (2 * c₁ + 60)
  obtain ⟨cN, hN⟩ := w816737.w492734 hS (2 * c₁ + 60)
  obtain ⟨w229224, hR⟩ := w816737.w061226 hS (2 * c₁ + 60)
  refine ⟨w010438 + cS + cN + w229224 + 4000000 * (cN + 1) + 2 * cN + 160000 + 4000000, ?_⟩
  intro c hc w sc g w106278 hG Pl w776805 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hsupp hhi w475534 J k ν hν hk w602379
    w198784 σ' hσ1 w733617 w293437 hΛ R hR1 w043364 s hs w944985 Θ hΘ Z w512847
  obtain ⟨B', w987637⟩ := w816737.w057984 Q Z w512847
  have w944431 : (2 : ℝ) ≤ sc.T := le_trans (by exact_mod_cast hC.prime.two_le) hC.w775467
  have w038255 : (1 : ℝ) ≤ (σ' : ℝ) := by exact_mod_cast hσ1
  have w846707 : (0 : ℝ≥0) < σ' := lt_of_lt_of_le one_pos hσ1
  have w206306 : (1 : ℝ) ≤ lo := le_trans w038255 w733617
  have hε0 : 0 ≤ (sc.T ^ (2 * c₁ + 60))⁻¹ := inv_nonneg.2 (pow_nonneg (by linarith) _)
  have w316566 : (sc.T ^ (2 * c₁ + 60))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  obtain ⟨hsq, w375690, hPl, w119461⟩ := w816737.w303534 (by omega : 1 ≤ c) hC hsupp w206306 hhi
  have h₀ : ∀ v, dist ((w479061 e (fun α => (J α).tow223076.tow889322) (ν v)).Y (fun o => w961946 (B' o) (Z o)) ⊞₂
      w851296 w.A.tow058570 B') ((w828377 e (fun α => (J α).tow223076.tow889322) (ν v) N).Y Z ⊞₂
      w851296 w.A.tow058570 B') ≤ (sc.T ^ (2 * c₁ + 60))⁻¹ := fun v =>
    hB c (by omega) w sc g w106278 hG e st m l L q₀ N Q H hC J (ν v) (w198784 v) B' Z w987637
  have hρ : sc.G ^ 5 ≤ (R : ℝ) / (σ' : ℝ) := by
    rw [le_div_iff₀ (by linarith)]
    linarith [mul_comm (σ' : ℝ) (sc.G ^ 5)]
  have hrange := fun v => hR c (by omega) w sc g w106278 hG e st m l L q₀ N Q H hC J (ν v) (w198784 v) _ hρ
  have w387345 := w898539 c (by omega) w sc g w106278 hG e st m l L q₀ N Q H hC lo hi hsupp hhi w475534 J ν hν hk w602379 w198784 σ'
    hσ1 w733617 w293437 hΛ R hR1 w043364 s hs w944985 B' Z w987637
  have hK := w648824.w928772 (by omega : 0 < k) hν hs w846707 (R := R)
    (fun v => w479061 e (fun α => (J α).tow223076.tow889322) (ν v))
    (fun v => w828377 e (fun α => (J α).tow223076.tow889322) (ν v) N)
    (fun V : Box Q × Box N => w961946 V.1 V.2) w876560 (e₀ := (sc.T ^ (2 * c₁ + 60))⁻¹)
    (e₁ := (sc.T ^ (2 * c₁ + 60))⁻¹ + 100 * Fintype.card σ * √(∑ α, Real.log (Q α)) / σ')
    (o := (sc.T ^ (2 * c₁ + 60))⁻¹) hε0 hε0
    (fun v => (hrange v).1) (fun v => (hrange v).2) (B := B') (X := Z) w987637 h₀ w387345
  have w010778 := w816737.w924334 w B' Z w987637
  set F : ℝ := √(∑ α, Real.log (Q α)) with w517647
  have hF0 : 0 ≤ F := Real.sqrt_nonneg _
  have w484146 : w225675 (w851296 w.A.tow058570 B') = F := by
    rw [w517647, ← w010778, Real.sqrt_sq (w603083 _)]
  have hK' : dist ((v477383.w482450 hν (s, 1) σ' R fun v => w479061 e (fun α => (J α).tow223076.tow889322) (ν v)).Y
        (fun o => w961946 (B' o) (Z o)) ⊞₂ w851296 w.A.tow058570 B')
      ((v477383.w482450 hν (s, 1) σ' R fun v => w828377 e (fun α => (J α).tow223076.tow889322) (ν v) N).Y Z ⊞₂
        w851296 w.A.tow058570 B') ≤
      100 * ((sc.T ^ (2 * c₁ + 60))⁻¹ + √((sc.T ^ (2 * c₁ + 60))⁻¹ + 100 * Fintype.card σ * F / σ') +
        √(((sc.T ^ (2 * c₁ + 60))⁻¹ + (sc.T ^ (2 * c₁ + 60))⁻¹ + 1 / σ') * (F + 1)) +
        (sc.T ^ (2 * c₁ + 60))⁻¹ + 1 / σ') := by
    have hK2 := hK
    rw [w484146] at hK2
    exact hK2
  have w133564 : cN ≤ c := by omega
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w902941 : (1 : ℝ) ≤ sc.T := by linarith
  have hβ : sc.T ^ c ≤ g.β := w106278.2.2.2.1
  have w320978 : (1 : ℝ) ≤ g.β * sc.T :=
    one_le_mul_of_one_le_of_one_le (le_trans (one_le_pow₀ w902941) hβ) w902941
  have w597482 : (0 : ℝ) ≤ sc.Y := by
    have h1 := w106278.2.2.2.2.1
    have h2 := sc.w498222
    have h3 : (0 : ℝ) ≤ (g.β * sc.T) ^ c := pow_nonneg (by linarith) _
    linarith
  have w495959 : (g.β * sc.T) ^ cN ≤ sc.G := le_trans (pow_le_pow_right₀ w320978 w133564) hG
  have w545927 : ((σ' : ℝ) * sc.G * sc.T) ^ cN ≤ sc.ω.Λ := by
    have w417284 : (1 : ℝ) ≤ sc.G := le_trans (one_le_pow₀ w320978) hG
    have h1 : (1 : ℝ) ≤ (σ' : ℝ) * sc.G * sc.T :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le w038255 w417284) w902941
    exact le_trans (pow_le_pow_right₀ h1 w133564) hΛ
  obtain ⟨hy1, hy2⟩ := hN cN le_rfl w sc g (w883580.w111917.mono w133564 w106278) w495959 e st m l L q₀ N Q H
    (w409104 w133564 w879478 w320978 w597482 hC) lo hi hsupp hhi w475534 J ν hν hk w602379 w198784 σ'
    hσ1 w733617 w293437 w545927 R hR1 w043364 s hs w944985 B' Z w987637
  generalize hX : (v477383.w482450 hν (s, 1) σ' R fun v => w828377 e (fun α => (J α).tow223076.tow889322) (ν v) N).Y Z = w972207
    at hK' ⊢
  generalize hY : (v477383.w482450 hν (s, 1) σ' R fun v => w479061 e (fun α => (J α).tow223076.tow889322) (ν v)).Y
    (fun o => w961946 (B' o) (Z o)) = w281531 at hK' hy1 hy2
  generalize w608906 : w851296 w.A.tow058570 B' = w539019 at hK'
  have w631905 : w225675 w972207 ≤ w225675 w281531 + dist (w281531 ⊞₂ w539019) (w972207 ⊞₂ w539019) := by
    have h1 : w225675 w972207 = dist w539019 (w972207 ⊞₂ w539019) := by rw [w661912, w809199]
    have h2 : w225675 w281531 = dist w539019 (w281531 ⊞₂ w539019) := by rw [w661912, w809199]
    rw [h1, h2]
    exact dist_triangle _ _ _
  have w463283 : (Fintype.card σ : ℝ) ≤ sc.T := hC.card_le.trans (by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have w188529 : ∑ α, Real.log (Q α) ≤ Fintype.card σ * Θ := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, Θ := Finset.sum_le_sum fun α _ => hΘ α
      _ = Fintype.card σ * Θ := by simp
  have w600187 : ∑ α, Real.log (Q α) ≤ Fintype.card σ * (sc.T / 100) := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hC.w328857 α
      _ = Fintype.card σ * (sc.T / 100) := by simp
  have w203211 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have w994204 : F ^ 2 = ∑ α, Real.log (Q α) := by rw [← w484146]; exact w010778
  have w869464 : (Fintype.card σ : ℝ) = 0 ∨ (1 ≤ (Fintype.card σ : ℝ) ∧ (m : ℝ) * 0.69 + 1 ≤ Θ ∧
      (m : ℝ) * 0.69 + 1 ≤ sc.T / 100) := by
    rcases isEmpty_or_nonempty σ with w789497 | ⟨⟨α₀⟩⟩
    · left
      have := w789497
      simp
    · right
      have w673184 : (m : ℝ) * 0.69 ≤ (m : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_left w203211.le hm0
      exact ⟨by exact_mod_cast Fintype.card_pos_iff.2 ⟨α₀⟩, by linarith [(w119461 α₀).trans (hΘ α₀)],
        by linarith [(w119461 α₀).trans (hC.w328857 α₀)]⟩
  obtain ⟨E, w730890⟩ : ∃ E : ℝ, E = (cN : ℝ) * ((Fintype.card σ : ℝ) ^ 2 * ((m : ℝ) + 1) + 1) / (σ' : ℝ) :=
    ⟨_, rfl⟩
  rw [← w730890] at hy1 hy2
  have w076856 : 0 ≤ E := by rw [w730890]; positivity
  have w508644 : 1 ≤ √(σ' : ℝ) := by
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ ≤ √(σ' : ℝ) := Real.sqrt_le_sqrt w038255
  have w300404 : √(σ' : ℝ) ≤ σ' := by
    have h := Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ σ')
    calc √(σ' : ℝ) = √(σ' : ℝ) * 1 := (mul_one _).symm
      _ ≤ √(σ' : ℝ) * √(σ' : ℝ) := mul_le_mul_of_nonneg_left w508644 (Real.sqrt_nonneg _)
      _ = σ' := h
  have hmn : (m : ℝ) ≤ sc.n := by exact_mod_cast hC.depth
  have hP0 : 0 ≤ 2 * (Fintype.card Pl : ℝ) * (hi ^ 2 * Real.log 2) :=
    mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (Real.log_nonneg (by norm_num)))
  have h1 : 2 * (Fintype.card Pl : ℝ) * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 ≤
      2 * Fintype.card Pl * sc.n * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [mul_le_mul_of_nonneg_left hmn hP0]
  have w148024 : ((4000000 * (cN + 1) + 2 * cN + 160000 : ℕ) : ℝ) ≤ c := by
    exact_mod_cast (by omega : 4000000 * (cN + 1) + 2 * cN + 160000 ≤ c)
  push_cast at w148024
  have w199960 : (0 : ℝ) ≤ cN := Nat.cast_nonneg _
  rcases w869464 with w646646 | ⟨hM1, w378224, hTm⟩
  · have w392273 : F ^ 2 ≤ 0 := by rw [w994204]; rw [w646646] at w188529; linarith
    have w164261 : F = 0 := (pow_eq_zero_iff two_ne_zero).1 (le_antisymm w392273 (sq_nonneg F))
    have w989790 : (Fintype.card Pl : ℝ) = 0 := le_antisymm (hPl.trans w646646.le) (Nat.cast_nonneg _)
    have w494859 : w249205 sc.n st ≤ 0 := by rw [w646646] at hsq; linarith
    have w870743 : 0 ≤ 2 * w216725 e sc.n st / (k * σ') := div_nonneg (by linarith) (by positivity)
    have w400209 : E ≤ cN / √(σ' : ℝ) := by
      have h0 : (0 : ℝ) ^ 2 * ((m   : ℝ) + 1) + 1 = 1 := by ring
      rw [w730890, w646646, h0, mul_one]
      exact div_le_div_of_nonneg_left w199960 (by linarith) w300404
    have w141614 : w249205 sc.n st - 2 * w216725 e sc.n st / (k * σ') +
        2 * Fintype.card Pl * m     * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 ≤ 0 := by
      have hz : 2 * (Fintype.card   Pl : ℝ) * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 = 0 := by
        rw [w989790]; ring
      rw [hz, add_zero, sub_nonpos]
      exact w494859.trans w870743
    have hfin := w060823.w997665    (x := w225675 w972207) (y := w225675 w281531) (E := E)
      (P₀ := w249205 sc.n st - 2 *  w216725 e sc.n st / (k * σ') +
        2 * Fintype.card Pl * m     * hi ^ 2 * Real.log 2 / (k * σ') ^ 2)
      (M := Fintype.card σ) (F :=   F) (t := σ') (T := sc.T)
      (ε := (sc.T ^ (2 * c₁ + 60))⁻¹) (c₁ := c₁) (c₂ := 2 * c₁ + 60)
      w944431 le_rfl rfl w038255 (w603083 _) (w603083 _) w646646 w164261 w141614 w076856
      (by linarith [hy1]) (by linarith [w631905, hK'])
    have h2 : (2 * cN + 160000 :    ℝ) / √(σ' : ℝ) ≤ c * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) / √(σ' : ℝ) := by
      have h0 : (0 : ℝ) ^ 2 * Θ     + 1 = 1 := by ring
      rw [w646646, h0, mul_one]
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    have h3 : (2 * cN + 160000 :    ℝ) / √(σ' : ℝ) = 2 * (cN / √(σ' : ℝ)) + 160000 / √(σ' : ℝ) := by ring
    linarith [hfin, h1, w400209, h2, h3]
  · obtain ⟨α₀⟩ : Nonempty σ :=
      Fintype.card_pos_iff.1 (by exact_mod_cast (by linarith : (0 : ℝ) < Fintype.card σ))
    have hN1 : (1 : ℝ) ≤ N α₀ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (N α₀))
    have w404670 : (0 : ℝ) < sc.T := by linarith
    have w886049 : sc.T ^ c ≤ (Q α₀ : ℝ) :=
      le_trans (le_mul_of_one_le_left (pow_nonneg w404670.le _) hN1) (hC.w118401 α₀)
    have w154330 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) w944431
    have w013583 : (c : ℝ) * Real.log sc.T ≤ Real.log (Q α₀) := by
      rw [← Real.log_pow]; exact Real.log_le_log (pow_pos w404670 _) w886049
    have w251034 : (c : ℝ) ≤ sc.T / 69 := by
      have h1 := hC.w328857 α₀
      have h2 : (c : ℝ) * 0.69 ≤ (c : ℝ) * Real.log sc.T :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      linarith
    have w162993 : (cN : ℝ) ≤ sc.T / 69 := le_trans (by exact_mod_cast w133564) w251034
    have w839736 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
    have w605383 : (m : ℝ) + 1 ≤ sc.T := by linarith
    have w423507 : 0 ≤ Θ := by linarith
    have w671926 : 0 ≤ (Fintype.card σ : ℝ) ^ 2 * Θ + 1 := by
      have := mul_nonneg (sq_nonneg (Fintype.card σ : ℝ)) w423507
      linarith
    have w206054 : (Fintype.card σ : ℝ) ^ 2 * ((m : ℝ) + 1) + 1 ≤ 2 * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) := by
      have h1 : (m : ℝ) + 1 ≤ 2 * Θ := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (Fintype.card σ : ℝ))
      linarith
    have w238992 : E ≤ 2 * cN * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) / √(σ' : ℝ) := by
      rw [w730890]
      calc (cN : ℝ) * ((Fintype.card σ : ℝ) ^ 2 * ((m : ℝ) + 1) + 1) / σ'
          ≤ (cN : ℝ) * (2 * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1)) / σ' := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_left w206054 w199960
        _ ≤ (cN : ℝ) * (2 * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1)) / √(σ' : ℝ) :=
            div_le_div_of_nonneg_left (mul_nonneg w199960 (by linarith)) (by linarith) w300404
        _ = 2 * cN * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) / √(σ' : ℝ) := by ring
    have w303042 : E ≤ 2 * cN * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) :=
      w238992.trans (div_le_self (mul_nonneg (mul_nonneg (by norm_num) w199960) w671926) w508644)
    obtain ⟨hA1, w269173, w203289, w601808, hyA, hyT⟩ := w141896.w631992 (y2 := w225675 w281531 ^ 2 - E) w839736 hPl hm0
      w944431 w463283 w316566 hF0 hsq (by linarith [hy2]) (w994204 ▸ w188529) (w994204 ▸ w600187) (Or.inr ⟨hM1, w378224, hTm⟩)
    have w460386 : E ≤ sc.T ^ 4 / 23 := by
      have w432643 : (Fintype.card σ : ℝ) ^ 2 ≤ sc.T ^ 2 := pow_le_pow_left₀ w839736 w463283 2
      have w517172 : (Fintype.card σ : ℝ) ^ 2 * ((m : ℝ) + 1) + 1 ≤ sc.T ^ 2 * sc.T + 1 := by
        have := mul_le_mul w432643 w605383 (by positivity) (by positivity)
        linarith
      have w370334 : E ≤ (cN : ℝ) * ((Fintype.card σ : ℝ) ^ 2 * ((m : ℝ) + 1) + 1) := by
        rw [w730890]; exact div_le_self (by positivity) w038255
      have h5 := mul_le_mul w162993 w517172 (by positivity) (by linarith)
      have w216720 : sc.T ^ 1 ≤ sc.T ^ 4 := pow_le_pow_right₀ w902941 (by norm_num)
      rw [pow_one] at w216720
      linarith [pow_nonneg w404670.le 4]
    have w260470 : w225675 w281531 ≤ sc.T ^ 2 := by
      have w360717 : (4 : ℝ) ≤ sc.T ^ 2 := by
        calc (4 : ℝ) = 2 ^ 2 := by norm_num
          _ ≤ sc.T ^ 2 := pow_le_pow_left₀ (by norm_num) w944431 2
      have w414016 := mul_le_mul_of_nonneg_right w360717 (sq_nonneg sc.T)
      have h4 : w225675 w281531 ^ 2 ≤ (sc.T ^ 2) ^ 2 := by linarith [hyT, w460386]
      exact (pow_le_pow_iff_left₀ (w603083 _) (by positivity) two_ne_zero).1 h4
    have hK1 : (1 : ℝ) ≤ (cN : ℝ) + 1 := by linarith
    have w732227 : (Fintype.card σ : ℝ) ^ 2 * Θ + 1 ≤ ((cN : ℝ) + 1) * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) :=
      le_mul_of_one_le_left w671926 hK1
    have hfin := w060823.w235923 (x := w225675 w972207) (y := w225675 w281531)
      (P₀ := w249205 sc.n st - 2 * w216725 e sc.n st / (k * σ') +
        2 * Fintype.card Pl * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 + E)
      (A := ((cN : ℝ) + 1) * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1)) (F := F) (M := Fintype.card σ)
      (t := σ') (T := sc.T) (ε := (sc.T ^ (2 * c₁ + 60))⁻¹) (c₁ := c₁) (c₂ := 2 * c₁ + 60)
      w944431 le_rfl rfl w038255 w839736 hF0 (w603083 _) (w603083 _) (by linarith) (by linarith) (by linarith) w601808
      (by linarith [hy1]) (by linarith [hyA, w303042, mul_nonneg w199960 w671926]) w260470 (by linarith [w631905, hK'])
    have h2 : (4000000 * (((cN : ℝ) + 1) * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1)) +
        2 * cN * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1)) / √(σ' : ℝ) ≤
        c * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) / √(σ' : ℝ) := by
      apply div_le_div_of_nonneg_right _ (by linarith)
      have := mul_le_mul_of_nonneg_right (show 4000000 * ((cN : ℝ) + 1) + 2 * cN ≤ c by linarith) w671926
      linarith
    have h3 : (4000000 * (((cN : ℝ) + 1) * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1)) +
        2 * cN * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1)) / √(σ' : ℝ) =
        4000000 * (((cN : ℝ) + 1) * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1)) / √(σ' : ℝ) +
        2 * cN * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) / √(σ' : ℝ) := by ring
    linarith [hfin, h1, w238992, h2, h3]

end w920300.v307400
