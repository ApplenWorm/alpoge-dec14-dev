module

public import P.M05019
public import P.M83858
public import P.M48506
public import P.M35504
public import P.M75820
public import P.M67868
public import P.M85076
public import P.M88966
public import P.M71475
public import P.M48199

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w923932

open w883580 w357961 w357961.w080701 w903466 w920300.w047857

theorem w930014 {Y X : Type*} [MetricSpace X] [w903466 X] [v767560 X] [MetricSpace Y] [w903466 Y]
    [v767560 Y] (ι : Y → X) (hι : ∀ u v, w530770 (ι u) (ι v) = w530770 u v) {a b : X} {x g : Y} {ϖ : ℝ≥0}
    (hϖ : 0 < (ϖ : ℝ)) {L δ M : ℝ} (hL : L * ϖ ≤ w530770 x g) (ha : dist a (ι (ϖ⁻¹ • x)) ≤ δ)
    (hb : dist b (ι g) ≤ δ) (hna : w225675 a ≤ M) (hnb : w225675 b ≤ M) :
    L - (δ * M + (M + δ) * δ) ≤ w530770 a b := by
  have w674330 := w366186 a b (ι g)
  have w399631 := w366186 (ι g) a (ι (ϖ⁻¹ • x))
  rw [w044525 (ι g) a, w044525 (ι g) (ι (ϖ⁻¹ • x)), hι, w126598] at w399631
  have hng : w225675 (ι g) ≤ M + δ := by
    have h1 : w225675 (ι g) ≤ dist (ι g) b + w225675 b := by
      show dist (ι g) 0 ≤ dist (ι g) b + dist b 0
      exact dist_triangle _ _ _
    rw [dist_comm] at h1
    linarith
  have w608212 : 0 ≤ w225675 a := dist_nonneg
  have w844703 : 0 ≤ w225675 (ι g) := dist_nonneg
  have w110546 : 0 ≤ dist b (ι g) := dist_nonneg
  have w469865 : 0 ≤ dist a (ι (ϖ⁻¹ • x)) := dist_nonneg
  have w131113 : L ≤ ((ϖ⁻¹ : ℝ≥0) : ℝ) * w530770 x g := by
    rw [NNReal.coe_inv, le_inv_mul_iff₀ hϖ]
    linarith [mul_comm L (ϖ : ℝ)]
  have e1 : w225675 a * dist b (ι g) ≤ M * δ := mul_le_mul hna hb w110546 (w608212.trans hna)
  have e2 : w225675 (ι g) * dist a (ι (ϖ⁻¹ • x)) ≤ (M + δ) * δ := mul_le_mul hng ha w469865 (w844703.trans hng)
  have a1 := (abs_le.mp w674330).1
  have a2 := (abs_le.mp w399631).1
  linarith

theorem w876922 (hH : w416668) : ∃ C c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w579524 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl w202795 : ℕ),
      w991617 C c sc g ε Θ r κ m N ϖ i₀ kl w202795 →
    ∀ R' : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ sc' : w816080, w579524 c sc' g → sc'.ω = sc.ω → sc'.T = sc.T → sc'.G = sc.G → sc'.n = m →
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], w518834 ((g.β * sc.T) ^ c) Q' →
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ K : ∀ i, w.w514595 sc' (Q' i) (Cone.w398937 sc'.n ((w019855 g i₀ kl w202795).indicator fun _ => (1 : ℝ≥0))),
    ∀ J' : ∀ α : w536022 κ m, w.w514595 sc (Q' α.2) (w437361 g i₀ kl w202795 α),
    ∀ B : w131897 → w231710 (κ := κ) Q', w369767 B →
      sc.ω.w953472 (1 / 2) fun P =>
        5 * κ * (w625294 m : ℝ) * (w868153 - ε / 2) - 1 / 2 ≤ w530770 (w.A.w420401 P ((w453656 (κ := κ) ϖ R' K).Y B)) (w.A.w420401 P ((w889322.v361912 fun α => (J' α).tow223076.tow889322).Y B)) := by
  obtain ⟨w757551, w032096, ha⟩ := w959166 hH
  obtain ⟨w391106, hj⟩ := w654942.w829777
  obtain ⟨w779472, cs, hs⟩ := w654942.w017818 hH
  obtain ⟨ce, he⟩ := w022462 (w757551 + 1) (w757551 + 1)
  refine ⟨w757551 + w779472, w032096 + w391106 + cs + ce + 10, ?_⟩
  intro w sc g hE ε Θ r κ m N w595136 ϖ i₀ kl w202795 hS R' w313588 w062886 sc' w745764 hω hT hG hn Q' w970897 w764736 w640174 K J' B hB
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w285456 : (100 : ℝ) ≤ Θ := hS.w076532
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w312751 : ∀ c', c' ≤ w032096 + w391106 + cs + ce + 10 → Θ ^ c' ≤ sc.T :=
    fun c' h => (pow_le_pow_right₀ w650868 h).trans hS.w241964
  have w813904 : sc.T ^ (w032096 + w391106 + cs + ce + 10) ≤ g.β := hE.w654594.2.2.2.1
  have w137334 : (100 : ℝ) ≤ g.β := le_trans w879478 (le_trans (le_self_pow₀ w857782 (by omega)) w813904)
  have w320978 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hlo : (g.β * sc.T) ^ (w032096 + w391106 + cs + ce + 10) ≤ sc.lo := hE.w654594.2.2.2.2.1
  have w741467 : w518834 ((g.β * sc.T) ^ w032096) Q' := w764736.mono (pow_le_pow_right₀ w320978 (by omega))
  have w596599 : w518834 ((g.β * sc.T) ^ cs) Q' := w764736.mono (pow_le_pow_right₀ w320978 (by omega))
  obtain ⟨-, -, hnx, hny⟩ := ha w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl w202795 (hS.mono (by omega) (by omega))
    R' w313588 w062886 sc' (w745764.mono (by omega)) hω hT hG hn Q' w741467 w640174 K J' B hB
  have hmn : m ≤ sc.n := hS.w340158.trans hS.r_le_n
  have w394628 : (m : ℝ) ≤ Θ := (Nat.cast_le.mpr hS.w340158).trans hS.r_le
  have hj' := hj w sc g (hE.mono (by omega)) Θ w285456 (w312751 w391106 (by omega)) κ m w394628 hS.w823281 Q'
    (w654942.w737688 g m i₀ kl w202795) J' B hB
  have hs' := hs w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl w202795 (hS.mono (by omega) (by omega))
    R' w313588 w062886 sc' (w745764.mono (by omega)) hω hT hG hn Q' w596599 w640174 K B hB
  have w080411 := he sc Θ w285456 (w312751 ce (by omega))
  have w004344 : w648824.v670591 sc 4 ≤ w648824.v670591 sc 5 := w345579 sc 4
  have w497119 : 0 ≤ w648824.v670591 sc 4 := by unfold w648824.v670591; positivity
  have w233195 : w648824.v670591 sc 4 ≤ 1 := w909758 sc 4
  have w036682 : w648824.v670591 sc 4 * Θ ^ w757551 + (Θ ^ w757551 + w648824.v670591 sc 4) * w648824.v670591 sc 4 ≤ 1 / 2 := by
    have w462571 : Θ ^ (w757551 + 1) = Θ ^ w757551 * Θ := pow_succ Θ w757551
    have w819175 : 0 ≤ Θ ^ w757551 := by positivity
    have w821773 : 1 ≤ Θ ^ w757551 := one_le_pow₀ w650868
    have h5 : 0 ≤ w648824.v670591 sc 5 := w497119.trans w004344
    have w911673 : w648824.v670591 sc 5 * (Θ ^ w757551 * Θ) ≤ 1 / 3 := by
      have h := w080411
      rw [w462571] at h
      have e : w648824.v670591 sc 5 * (1 + Θ ^ w757551 * Θ + 2 * (Θ ^ w757551 * Θ)) =
          w648824.v670591 sc 5 + 3 * (w648824.v670591 sc 5 * (Θ ^ w757551 * Θ)) := by ring
      rw [e] at h
      linarith
    have h7 : w648824.v670591 sc 5 * Θ ^ w757551 ≤ 1 / 300 := by
      have h1 : w648824.v670591 sc 5 * Θ ^ w757551 * 100 ≤ w648824.v670591 sc 5 * Θ ^ w757551 * Θ :=
        mul_le_mul_of_nonneg_left w285456 (by positivity)
      have e2 : w648824.v670591 sc 5 * (Θ ^ w757551 * Θ) = w648824.v670591 sc 5 * Θ ^ w757551 * Θ := by ring
      linarith
    have w376869 : w648824.v670591 sc 5 ≤ 1 / 300 := by
      have := le_mul_of_one_le_right h5 w821773
      linarith
    have w004267 : w648824.v670591 sc 4 * Θ ^ w757551 ≤ 1 / 300 := le_trans (mul_le_mul_of_nonneg_right w004344 w819175) h7
    have w754179 : w648824.v670591 sc 4 ≤ 1 / 300 := w004344.trans w376869
    have w206190 : w648824.v670591 sc 4 * w648824.v670591 sc 4 ≤ w648824.v670591 sc 4 * 1 := mul_le_mul_of_nonneg_left w233195 w497119
    have w694113 : w648824.v670591 sc 4 * Θ ^ w757551 + (Θ ^ w757551 + w648824.v670591 sc 4) * w648824.v670591 sc 4 =
        2 * (w648824.v670591 sc 4 * Θ ^ w757551) + w648824.v670591 sc 4 * w648824.v670591 sc 4 := by ring
    linarith
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have hτ1 : sc.τ ≤ 1 := by
    have he : sc.e / sc.T ≤ 1 := by
      rw [div_le_one w404670]
      linarith [sc.w174030, (div_le_one w404670).mpr w857782, show 1 / sc.T ≤ 1 from (div_le_one w404670).mpr w857782]
    exact sc.w840497.trans (pow_le_one₀ (div_nonneg sc.w126749.le w404670.le) he)
  have w671688 : Θ ≤ sc.T := by simpa using w312751 1 (by omega)
  have w430414 : 100 * sc.T ≤ g.β * sc.T := mul_le_mul_of_nonneg_right w137334 w404670.le
  have w893992 : 100 ≤ g.β * sc.T := by linarith
  have w231552 : sc.T ≤ g.β * sc.T := by linarith
  have w651980 : g.β * sc.T < sc.lo := by
    have h1 : g.β * sc.T < (g.β * sc.T) ^ 2 := by
      have w860464 : 1 < g.β * sc.T := by linarith
      calc g.β * sc.T = g.β * sc.T * 1 := (mul_one _).symm
        _ < g.β * sc.T * (g.β * sc.T) := mul_lt_mul_of_pos_left w860464 (by linarith)
        _ = (g.β * sc.T) ^ 2 := (sq _).symm
    have h2 : (g.β * sc.T) ^ 2 ≤ (g.β * sc.T) ^ (w032096 + w391106 + cs + ce + 10) := pow_le_pow_right₀ w320978 (by omega)
    linarith
  have w458178 := g.w890138
  have hε0 := hS.ε_pos
  have w055743 := g.w751549
  have w547509 : 0 < Real.exp (i₀ * g.η) := Real.exp_pos _
  have w603626 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by positivity)
  have w845218 : (0 : ℝ) < ϖ := by rw [hS.w631386]; positivity
  have w901152 : ((5 * ϖ : ℝ≥0) : ℝ) = 2 * (g.β * Real.exp (i₀ * g.η)) := by push_cast; rw [hS.w631386]; ring
  have w378092 : (1 : ℝ≥0) ≤ 5 * ϖ := by
    have : (1 : ℝ) ≤ ((5 * ϖ : ℝ≥0) : ℝ) := by
      rw [w901152]
      have := le_mul_of_one_le_right w055743.le w603626
      linarith
    exact_mod_cast this
  have w407437 : 2 ≤ Real.exp (w202795 * g.η) := by
    have h1 : Real.log 2 / g.η ≤ w202795 := by rw [hS.w510850]; exact Nat.le_ceil _
    have h2 : Real.log 2 ≤ w202795 * g.η := by rwa [div_le_iff₀ w458178] at h1
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ _ := Real.exp_le_exp.mpr h2
  have w794563 : Real.exp (-(kl * g.η)) ≤ ε := by
    have h1 : Real.log ε⁻¹ / g.η ≤ kl := by rw [hS.w875444]; exact Nat.le_ceil _
    have h2 : Real.log ε⁻¹ ≤ kl * g.η := by rwa [div_le_iff₀ w458178] at h1
    rw [Real.log_inv] at h2
    calc Real.exp (-(kl * g.η)) ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr (by linarith)
      _ = ε := Real.exp_log hε0
  have w116310 : Real.exp (((i₀ + w202795 : ℕ) : ℝ) * g.η) = Real.exp (i₀ * g.η) * Real.exp (w202795 * g.η) := by
    rw [← Real.exp_add]; push_cast; ring_nf
  have w396548 : Real.exp (((i₀ - kl : ℕ) : ℝ) * g.η) = Real.exp (i₀ * g.η) * Real.exp (-(kl * g.η)) := by
    rw [← Real.exp_add, Nat.cast_sub hS.w585913]; ring_nf
  have w974735 : ((5 * ϖ : ℝ≥0) : ℝ) ≤ g.β * Real.exp (((i₀ + w202795 : ℕ) : ℝ) * g.η) := by
    rw [w901152, w116310]
    have h := mul_le_mul_of_nonneg_left w407437 (by positivity : (0 : ℝ) ≤ g.β * Real.exp (i₀ * g.η))
    calc 2 * (g.β * Real.exp (i₀ * g.η)) = g.β * Real.exp (i₀ * g.η) * 2 := by ring
      _ ≤ g.β * Real.exp (i₀ * g.η) * Real.exp (w202795 * g.η) := h
      _ = g.β * (Real.exp (i₀ * g.η) * Real.exp (w202795 * g.η)) := by ring
  have w127870 : g.β * Real.exp (((i₀ - kl : ℕ) : ℝ) * g.η) ≤ ε / 2 * ((5 * ϖ : ℝ≥0) : ℝ) := by
    rw [w901152, w396548]
    have h := mul_le_mul_of_nonneg_left w794563 (by positivity : (0 : ℝ) ≤ g.β * Real.exp (i₀ * g.η))
    calc g.β * (Real.exp (i₀ * g.η) * Real.exp (-(kl * g.η)))
        = g.β * Real.exp (i₀ * g.η) * Real.exp (-(kl * g.η)) := by ring
      _ ≤ g.β * Real.exp (i₀ * g.η) * ε := h
      _ = ε / 2 * (2 * (g.β * Real.exp (i₀ * g.η))) := by ring
  have hsub : Set.Ioc (ε / 2 * ((5 * ϖ : ℝ≥0) : ℝ)) ((5 * ϖ : ℝ≥0) : ℝ) ⊆ w019855 g i₀ kl w202795 := by
    rintro μ ⟨h1, h2⟩
    exact ⟨lt_of_le_of_lt w127870 h1, h2.trans w974735⟩
  have w789783 : g.β * Real.exp (((i₀ + w202795 : ℕ) : ℝ) * g.η) ≤ g.β * sc.T := by
    have hK : ((i₀ + w202795 : ℕ) : ℝ) * g.η ≤ g.K * g.η :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hS.w242219) w458178.le
    exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hK).trans hE.w654594.2.2.1) w055743.le
  have w889836 : 1 < g.β * Real.exp (((i₀ - kl : ℕ) : ℝ) * g.η) := by
    have h := Real.one_le_exp (by positivity : (0 : ℝ) ≤ ((i₀ - kl : ℕ) : ℝ) * g.η)
    have := le_mul_of_one_le_right w055743.le h
    linarith
  have hmeas : MeasurableSet (w019855 g i₀ kl w202795) := by unfold w019855; exact measurableSet_Ioc
  have hhi : ∀ (i : Fin (m + 1)) (j : ℕ) (μ : ℝ), μ ∈ Set.Ioc (((5 * ϖ : ℝ≥0) : ℝ) / 2) ((5 * ϖ : ℝ≥0) : ℝ) →
      (i : ℕ) + j < m → 1 ≤ w654942.w737688 g m i₀ kl w202795 i j μ := by
    rintro i j μ ⟨h1, h2⟩ hij
    refine w654942.w566904 g ⟨?_, h2.trans w974735⟩ hij
    rw [w901152] at h1
    linarith
  have w888618 : ∀ (i : Fin (m + 1)) (j : ℕ) (μ : ℝ),
      μ ∈ Set.Ioc (ε / 2 * ((5 * ϖ : ℝ≥0) : ℝ)) (((5 * ϖ : ℝ≥0) : ℝ) / 2) →
      j < m → 1 ≤ w654942.w737688 g m i₀ kl w202795 i j μ := by
    rintro i j μ ⟨h1, h2⟩ hj
    refine w654942.w754294 g ⟨lt_of_le_of_lt w127870 h1, ?_⟩ hj
    rw [w901152] at h2
    linarith
  refine v052466.w953472.mono sc.ω (v052466.w953472.v873474 sc.ω hs' hj') (by norm_num) ?_
  rintro P hP ⟨hPs, w855329⟩
  have h7 : 7 ≤ (P : ℕ) := sc.ω.w899016 P hP
  obtain ⟨w191897, w768970⟩ := sc.w694196 P hP
  have w006016 : sc.lo ≤ ((P : ℕ) : ℝ) := by exact_mod_cast w191897
  have w780938 : m < (P : ℕ) := by
    have : (m : ℝ) < ((P : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  have w747821 : 20 / (ε / 2) < ((P : ℕ) : ℝ) := by
    have e : 20 / (ε / 2) = 40 * ε⁻¹ := by field_simp; ring
    rw [e]
    have := hS.w649033
    linarith
  have w743437 : w019855 g i₀ kl w202795 ⊆ w357961.w560388.v383305 (P : ℕ) := by
    rw [w.w012600.1 (P : ℕ)]
    rintro μ ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  have w332728 : ∀ α : w536022 κ m, (0 : ℝ) < Q' α.2 := fun α => by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hQP : ∀ α : w536022 κ m, (((P : ℕ) : ℝ) ^ sc.n) ≤ sc.τ / 10 * Q' α.2 := by
    intro α
    have hh := (J' α).hat
    have : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) w768970 _
    linarith
  obtain ⟨E, w904687, w748464⟩ := w177933 (q := fun α : w536022 κ m => Q' α.2)
    (X := fun α o => B o α) hB (m := (P : ℕ) ^ sc.n) (fun α => by
      have h1 := hQP α
      have h2 : ((P : ℕ) : ℝ) ^ sc.n ≤ Q' α.2 :=
        calc ((P : ℕ) : ℝ) ^ sc.n ≤ sc.τ / 10 * Q' α.2 := h1
          _ ≤ 1 * Q' α.2 := mul_le_mul_of_nonneg_right (by linarith [hτ1, sc.w282656]) (w332728 α).le
          _ = Q' α.2 := one_mul _
      exact_mod_cast h2)
  have w515585 : w098394 sc.τ E (fun α o => ((B o α).val : ℤ)) := by
    refine ⟨w904687, fun α => (w748464 α).trans ?_⟩
    rw [div_le_iff₀ (w332728 α)]
    push_cast
    have h1 := hQP α
    have h2 := mul_nonneg sc.w282656.le (w332728 α).le
    linarith
  have w336062 : w369767 (fun o (k : Fin κ) (i : Fin (m + 1)) => E (k, i) o) :=
    w063112.w523873 w515585.1 (Equiv.curry (Fin κ) (Fin (m + 1)) (ZMod ((P : ℕ) ^ sc.n)))
  have hxs := hPs h7 (fun o k i => E (k, i) o) w515585
  have hxj := w855329 h7 (fun o k i => E (k, i) o) w515585
  obtain ⟨hfix, hx'⟩ := w654942.w558472 (w.sys P h7) w.w012600 h7 w780938 sc.w098468 hmn w336062 w378092 hmeas w743437
  have w320460 := w292746 (w.sys P h7) w.w012600 h7 w780938 sc.w098468 hmn w336062 (ε := ε / 2) (by linarith)
    (by linarith [hS.w421817]) w747821 w378092 hmeas hsub w743437 (w654942.w814383 g hmn i₀ kl w202795)
    (w654942.w350009 g m i₀ kl w202795) hhi w888618 hfix hx'
  have hna : w225675 (w.A.w420401 P ((w453656 (κ := κ) ϖ R' K).Y B)) ≤ Θ ^ w757551 := by rw [v746865.w466093]; exact hnx
  have hnb : w225675 (w.A.w420401 P ((w889322.v361912 fun α => (J' α).tow223076.tow889322).Y B)) ≤ Θ ^ w757551 := by
    rw [v746865.w466093]; exact hny
  have hfin := w930014 (w.core P).v133105 (fun u v => ((w.core P).w870966 u v).1) w845218
    (L := 5 * κ * (w625294 m : ℝ) * (w868153 - ε / 2)) (by
      refine le_of_eq_of_le ?_ w320460
      push_cast
      ring) hxs hxj hna hnb
  calc 5 * κ * (w625294 m : ℝ) * (w868153 - ε / 2) - 1 / 2
      ≤ 5 * κ * (w625294 m : ℝ) * (w868153 - ε / 2) -
          (w648824.v670591 sc 4 * Θ ^ w757551 + (Θ ^ w757551 + w648824.v670591 sc 4) * w648824.v670591 sc 4) := by linarith [w036682]
    _ ≤ _ := hfin

end w920300.Filter.w923932
