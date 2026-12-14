module
public import P.M54296
public import P.M53687
public import P.M68962

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w753601

open w883580 w357961 w357961.w080701 w903466 w920300.w502244 w920300.v307400 w920300.v307400.w153456

theorem w291413 {m n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w849085 m a) (h1 : ∀ j μ, a j μ ≤ 1) {lo hi : ℝ}
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hs : ∀ j μ, a j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) :
    w081091 n a a ≤ m * Real.log (hi / lo) := by
  have hL : 0 ≤ Real.log (hi / lo) := Real.log_nonneg (by rw [le_div_iff₀ hlo]; linarith)
  have key : ∀ j, ∫ μ in Set.Ioi (0 : ℝ), (a j μ : ℝ) * a j μ / μ ≤ Real.log (hi / lo) := by
    intro j
    have hg : Integrable ((Set.Icc lo hi).indicator fun μ => μ⁻¹) (volume.restrict (Set.Ioi 0)) := by
      refine (IntegrableOn.integrable_indicator ?_ measurableSet_Icc).restrict
      exact (continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc lo hi) =>
        (ne_of_gt (lt_of_lt_of_le hlo hμ.1))).integrableOn_Icc
    calc ∫ μ in Set.Ioi (0 : ℝ), (a j μ : ℝ) * a j μ / μ
        ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Icc lo hi).indicator (fun μ => μ⁻¹) μ := by
          refine integral_mono_of_nonneg ?_ hg ?_
          · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
            exact div_nonneg (mul_nonneg (a j μ).2 (a j μ).2) (le_of_lt hμ)
          · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
            by_cases h : a j μ = 0
            · simp only [h, NNReal.coe_zero, zero_mul, zero_div]
              exact Set.indicator_nonneg (fun x hx => inv_nonneg.2 (le_trans hlo.le hx.1)) μ
            · dsimp only
              rw [Set.indicator_of_mem (show μ ∈ Set.Icc lo hi from hs j μ h)]
              have hμ0 : (0 : ℝ) < μ := hμ
              have w350689 : (a j μ : ℝ) ≤ 1 := by exact_mod_cast h1 j μ
              rw [div_eq_mul_inv]
              calc (a j μ : ℝ) * a j μ * μ⁻¹ ≤ 1 * 1 * μ⁻¹ := by
                    gcongr
                _ = μ⁻¹ := by ring
      _ = Real.log (hi / lo) := by
          rw [setIntegral_indicator measurableSet_Icc,
            show Set.Ioi (0 : ℝ) ∩ Set.Icc lo hi = Set.Icc lo hi from
              Set.inter_eq_right.mpr fun μ hμ => lt_of_lt_of_le hlo hμ.1, integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le hlh, integral_inv_of_pos hlo (lt_of_lt_of_le hlo hlh)]
  have zero : ∀ j, m ≤ j → ∫ μ in Set.Ioi (0 : ℝ), (a j μ : ℝ) * a j μ / μ = 0 := by
    intro j hj
    simp [ha.2.2.2 j hj]
  unfold w081091
  rcases le_or_gt n m with hnm | hmn
  · calc ∑ j ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (a j μ : ℝ) * a j μ / μ
        ≤ ∑ _j ∈ Finset.range n, Real.log (hi / lo) := Finset.sum_le_sum fun j _ => key j
      _ = n * Real.log (hi / lo) := by simp
      _ ≤ m * Real.log (hi / lo) := mul_le_mul_of_nonneg_right (by exact_mod_cast hnm) hL
  · rw [← Finset.sum_subset (Finset.range_mono hmn.le) fun j _ hj => zero j (by simpa using hj)]
    calc ∑ j ∈ Finset.range m, ∫ μ in Set.Ioi (0 : ℝ), (a j μ : ℝ) * a j μ / μ
        ≤ ∑ _j ∈ Finset.range m, Real.log (hi / lo) := Finset.sum_le_sum fun j _ => key j
      _ = m * Real.log (hi / lo) := by simp

theorem w855639 {w : w883580.w178017} {sc : w816080} {σ : Type} [Fintype σ] [DecidableEq σ] {Q : σ → ℕ}
    [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0} {m : ℕ} {lo hi : ℝ} (J : ∀ α, w.w514595 sc (Q α) (st α))
    (hst : ∀ α, w849085 m (st α)) (h1 : ∀ α j μ, st α j μ ≤ 1)
    (hs : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) (hhi : hi ≤ 19 / 10 * lo) (hlo : 0 < lo) (hlh : lo ≤ hi)
    (he : 100 * sc.e * sc.T ≤ 1) (V : w131897 → Box Q) (hV : w369767 V) :
    w225675 ((w889322.v361912 fun α => (J α).tow223076.tow889322).Y V) ^ 2 ≤ Fintype.card σ * ((m : ℝ) + 1) := by
  have hBc := (w834876 (E := fun α ω => V ω α)).1 hV
  have w359042 : ∀ α, (J α).tow223076.tow889322.Y (fun o => V o α) ∈ w816920 w.A (fun o => V o α) :=
    fun α => ⟨(J α).tow223076.tow889322.fix _ (hBc.1 α), (J α).tow223076.tow889322.mean _ (hBc.1 α)⟩
  have P : w225675 ((w889322.v361912 fun α => (J α).tow223076.tow889322).Y V) ^ 2 =
      ∑ α, w225675 ((J α).tow223076.tow889322.Y fun o => V o α) ^ 2 := by
    rw [← w206583]
    simp only [← w206583]
    exact w648824.w662499.w448256 hBc.2 w359042 w359042
  have w789783 : Real.log (hi / lo) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos (lt_of_lt_of_le hlo hlh) hlo)
    have h2 : hi / lo ≤ 19 / 10 := by rw [div_le_iff₀ hlo]; linarith
    linarith
  have w038678 : ∀ α, w225675 ((J α).tow223076.tow889322.Y fun o => V o α) ^ 2 ≤ (m : ℝ) + 1 := by
    intro α
    have e1 : w225675 ((J α).tow223076.tow889322.Y fun o => V o α) ^ 2 - w081091 sc.n (st α) (st α) ≤
        100 * sc.e * sc.T := (abs_le.1 (w883580.w178017.w514595.w099495 w (J α) (hBc.1 α))).2
    have e2 := w291413 (n := sc.n) (hst α) (h1 α) hlo hlh (hs α)
    have w694113 : (m : ℝ) * Real.log (hi / lo) ≤ m := by
      have := mul_le_mul_of_nonneg_left w789783 (Nat.cast_nonneg (α := ℝ) m)
      linarith
    linarith
  rw [P]
  calc ∑ α, w225675 ((J α).tow223076.tow889322.Y fun o => V o α) ^ 2 ≤ ∑ _α : σ, ((m : ℝ) + 1) :=
        Finset.sum_le_sum fun α _ => w038678 α
    _ = Fintype.card σ * ((m : ℝ) + 1) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem w964564 {X : Type*} [MetricSpace X] [w903466 X] [v767560 X] (x y : X) :
    w225675 (x ⊞₂ y) ^ 2 ≤ 2 * w225675 x ^ 2 + 2 * w225675 y ^ 2 := by
  rw [w909958]
  have h := le_abs_self (w530770 x y)
  have h' := w248048 x y
  nlinarith [sq_nonneg (w225675 x - w225675 y)]

theorem w706978 {σ : Type} [Fintype σ] [DecidableEq σ] {Q : σ → ℕ} [∀ α, NeZero (Q α)] {B : w131897 → Box Q}
    (hB : w369767 B) : H B = ∑ α, Real.log (Q α) := by
  rw [w369767.H hB, Fintype.card_pi]
  simp only [ZMod.card]
  push_cast
  exact Real.log_prod fun α _ => Nat.cast_ne_zero.mpr (NeZero.ne (Q α))

theorem w753587 (hS : w416668) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ] [DecidableEq σ] (e : w561867 Pl w776805 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      w780015 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi → 1 ≤ lo →
    ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.w514595 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
    ∀ (B' : w131897 → Box Q) (Z : w131897 → Box N), w369767 (v908891 B' Z) →
      w225675 ((w479061 e (fun α => (J α).tow223076.tow889322) u).Y (fun o => w961946 (B' o) (Z o))) ^ 2 ≤
              4 * Fintype.card σ * (m + Θ + 1) ∧
        w225675 ((w884070 e (fun α => (J α).tow223076.tow889322) u N).Y (v908891 B' Z)) ^ 2 ≤ 4 * Fintype.card σ * (m + Θ + 1) ∧
        w225675 (w851296 w.A.tow058570 (w201639 e Z) ⊞₂ w851296 w.A.tow058570 (w201639 e B')) ^ 2 ≤
          4 * Fintype.card σ * (m + Θ + 1) := by
  refine ⟨2, fun c hc w sc g hR _ => ?_⟩
  intro Pl w776805 σ _ _ _ _ e st m l L q₀ N Q _ _ H hCS lo hi hsupp hhi hlh w206306 Θ w394628 w870383 J u _ B' Z w182151
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have he : 100 * sc.e * sc.T ≤ 1 := by
    have h1 : sc.e ≤ (sc.T ^ c)⁻¹ := hR.1.1
    have h2 : sc.T ^ 2 ≤ sc.T ^ c := pow_le_pow_right₀ (by linarith) hc
    have h3 : (sc.T ^ c)⁻¹ ≤ (sc.T ^ 2)⁻¹ := inv_anti₀ (by positivity) h2
    have h4 : sc.e * sc.T ≤ sc.T⁻¹ := by
      calc sc.e * sc.T ≤ (sc.T ^ 2)⁻¹ * sc.T := mul_le_mul_of_nonneg_right (h1.trans h3) w404670.le
        _ = sc.T⁻¹ := by field_simp
    have h5 : sc.T⁻¹ ≤ 1 / 100 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hT
    linarith
  have w732630 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have w423507 : 0 ≤ Θ := le_trans (Nat.cast_nonneg _) w394628
  have hlo : (0 : ℝ) < lo := by linarith
  have hX1 : w369767 fun o => w961946 (B' o) (Z o) := w369767.comp w182151 w876560
  have hV : w369767 fun o => e.w381272 u (w961946 (B' o) (Z o)) := w369767.comp hX1 (e.w259327 u)
  have w441161 : w225675 ((w479061 e (fun α => (J α).tow223076.tow889322) u).Y (fun o => w961946 (B' o) (Z o))) ^ 2 ≤
      Fintype.card σ * ((m : ℝ) + 1) :=
    w855639 J hCS.w321324 hCS.le_one hsupp hhi hlo hlh he _ hV
  have hB' : w369767 B' := w357961.w080701.w063112.w812984 w182151
  have w512847 : w369767 Z := w357961.w080701.w063112.w949131 w182151
  have hQs : ∑ α, Real.log (Q α) ≤ Fintype.card σ * Θ := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, Θ := Finset.sum_le_sum fun α _ => w870383 α
      _ = Fintype.card σ * Θ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have w068227 : ∀ α, Real.log (N α) ≤ Real.log (Q α) := by
    intro α
    have w595136 : (0 : ℝ) < N α := Nat.cast_pos.mpr (NeZero.pos _)
    have w236722 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ (by linarith)
    have := hCS.w118401 α
    exact Real.log_le_log w595136 (by nlinarith)
  have w679712 : ∑ α, Real.log (N α) ≤ Fintype.card σ * Θ :=
    (Finset.sum_le_sum fun α _ => w068227 α).trans hQs
  have w883389 : w225675 (w851296 w.A.tow058570 B') ^ 2 ≤ Fintype.card σ * Θ := by
    rw [w761826 hB'.1, w706978 hB']
    exact hQs
  have hp1 := mul_nonneg w732630 (Nat.cast_nonneg (α := ℝ) m)
  have hp2 := mul_nonneg w732630 w423507
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  ·
    have hsum := w964564 ((w479061 e (fun α => (J α).tow223076.tow889322) u).Y (fun o => w961946 (B' o) (Z o)))
      ((1 : ℝ≥0) • w851296 w.A.tow058570 B')
    rw [one_smul] at hsum
    have hY : (w884070 e (fun α => (J α).tow223076.tow889322) u N).Y (v908891 B' Z) =
        (w479061 e (fun α => (J α).tow223076.tow889322) u).Y (fun o => w961946 (B' o) (Z o)) ⊞₂
          (1 : ℝ≥0) • w851296 w.A.tow058570 B' := rfl
    rw [hY, one_smul]
    linarith
  ·
    have w085801 : w704569 (w201639 e Z) Z := fun ω ω' h => by
      funext x
      simp only [w201639, h]
    have hfB : w704569 (w201639 e B') B' := fun ω ω' h => by
      funext x
      simp only [w201639, h]
    have h1 : w225675 (w851296 w.A.tow058570 (w201639 e Z)) ^ 2 ≤ Fintype.card σ * Θ := by
      rw [w761826 (Loc.w966344 w512847.1 w085801)]
      exact (w899499 w512847.1 w085801).trans (by rw [w706978 w512847]; exact w679712)
    have h2 : w225675 (w851296 w.A.tow058570 (w201639 e B')) ^ 2 ≤ Fintype.card σ * Θ := by
      rw [w761826 (Loc.w966344 hB'.1 hfB)]
      exact (w899499 hB'.1 hfB).trans (by rw [w706978 hB']; exact hQs)
    have h3 := w964564 (w851296 w.A.tow058570 (w201639 e Z)) (w851296 w.A.tow058570 (w201639 e B'))
    linarith

end w920300.v307400.w753601
