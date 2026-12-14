module

public import P.M64863
public import P.M70658
public import P.M51188
public import P.M11089
public import P.M90874
public import P.M55906
public import P.M52460
public import P.M59365
public import P.M59124

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w502244.w767491

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

def w931092 (c : ℕ) (Θ : ℝ) (M k' : ℕ) (h ϖ : ℝ) (t : ℝ≥0) (T : ℝ) : ℝ :=
  Θ ^ c * M * (k' * h * t * ϖ + h ^ 2 + M * k' ^ 2 * (t : ℝ) ^ ((3 : ℝ) / 2) + k' ^ 2 * (t : ℝ) ^ 2 / T)

theorem w838734 (hS : w416668) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ {w : w883580.w178017} {sc : w816080} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
    {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype w776805] [Nonempty σ]
    {e : w561867 Pl w776805 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} {k : ℕ}
    {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0} {D R o ε : ℝ} (hH : v724991 sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t),
    w579524 c Θ sc h η (Fintype.card σ) → sc.T ^ c ≤ (t : ℝ) →
    w332475 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (q α)) → lo ≤ 3 * Θ →
    (∀ α, 20 * Θ + c * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    (∀ α, Real.log (q α) ≤ z) → z ≤ Θ → (m : ℝ) ≤ Θ → Real.log (2 * Hn) ≤ Θ →
    ∀ (s : v568754 w sc h η (w716736 A f) q D R o ε),
    ∀ X₀ : w131897 → Box q, w369767 X₀ →
      ∃ D' : w904492.v999155 w.A.M ⌊sc.T ^ (1 / 100 : ℝ)⌋₊,
        (∀ v, D'.w932892 ((ν v : ℚ), (1 : ℚ))) ∧
        (∀ (ℓ : Nat.Primes) (p : ℕ), ∑ u : ZMod ℓ, w883580.v166931 ℓ D'.v565840 u p ≤
          w931092 c₀ Θ (Fintype.card σ) ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ h ϖ t sc.T) ∧
        ∀ v, dist (t • (e.v049779 (ν v) s.y).Y X₀)
            (((⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ≥0))⁻¹ • D'.v565840.v892529 ((ν v : ℚ), (1 : ℚ))) ≤
          t * (ε + 9 * ϖ + 20 / sc.T) * Real.sqrt (Fintype.card σ) +
            Real.sqrt (w931092 c₀ Θ (Fintype.card σ) ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ h ϖ t sc.T) /
              ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ := by
  obtain ⟨w040329, hcx⟩ := w513833 hS
  obtain ⟨ce, hce⟩ := v307400.exact hS
  obtain ⟨cn, w621878⟩ := w006246.w063615 hS
  obtain ⟨cs, hcs⟩ := w953845 (w040329 + ce + cn + 1)
  refine ⟨5 * (w040329 + ce + cn + 1) + 2 + cs, fun c hc => ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl w776805 _ _ _ _ _ _ e f A q _ a k ν Hn J ϖ lam t D R o ε hH hE htc hSup
    hfl hlo hU hUT hqz w906441 w394628 w772260 s X₀ w640087
  set c' := w040329 + ce + cn + 1 with hc'
  have w798747 : (10 : ℝ) ^ 5000 ≤ sc.T := hH.w350050.1
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) w798747
  have w404670 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos w857782
  have w236722 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ w857782
  have w420040 : 1 ≤ h := le_trans w236722 hE.w935568
  have hh : 0 < h := lt_of_lt_of_le one_pos w420040
  have w038255 : (1 : ℝ) ≤ (t : ℝ) := le_trans w236722 htc
  have w833424 : (1 : ℝ≥0) ≤ t := by exact_mod_cast w038255
  have w154330 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have w518418 : (5000 : ℝ) * Real.log 10 ≤ Real.log sc.T := by
    have h1 : Real.log ((10 : ℝ) ^ 5000) ≤ Real.log sc.T := Real.log_le_log (by positivity) w798747
    rw [Real.log_pow] at h1
    exact_mod_cast h1
  have w879478 : (10 : ℝ) ^ 50 ≤ sc.T ^ (1 / 100 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) w798747 (by norm_num : (0 : ℝ) ≤ 1 / 100)
    have h2 : ((10 : ℝ) ^ 5000) ^ (1 / 100 : ℝ) = (10 : ℝ) ^ 50 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact h2 ▸ h1
  have w626430 : 3 ≤ sc.G := le_trans (le_trans (by norm_num : (3 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) (le_trans w798747 sc.w935568)
  clear w798747
  have w681951 : 12 ≤ Θ := by
    have w754179 : (1 : ℝ) ≤ Real.log 10 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      exact Real.exp_one_lt_d9.le.trans (by norm_num)
    have := hE.w943696
    linarith
  have w220145 : (1 : ℝ) ≤ Hn := by
    have h3 := hH.w354613
    have w573381 := hH.nodes ⟨0, by omega⟩
    exact le_trans (by exact_mod_cast w573381.1) w573381.2
  have w590516 : (cs : ℝ) * Real.log sc.T ≤ c * Real.log sc.T :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : cs ≤ c)) w154330
  have w737348 : ∀ α, ((m : ℝ) + 1) * Real.log 5 + cs * Real.log sc.T ≤ Real.log (q α) := fun α => by
    linarith [hfl α]
  have hU' : ∀ α, 20 * Θ + cs * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn := fun α => by
    linarith [hU α]
  obtain ⟨g, Q, hQ, hβ, hη, w106278, hG, hCS, hQb, w513829⟩ :=
    hcs hH (w579524.mono (by omega) hE) hSup w737348 hlo hU' hUT w220145
  haveI := hQ
  let w353905 : ∀ α, w.w514595 sc (Q α) (w858600 h η (w716736 A f) α) := fun α => (w513829 α).some
  set k' := ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ with hk'
  have w809222 : 3 ≤ k' := Nat.le_floor (by push_cast; exact le_trans (le_trans (by norm_num : (3 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) w879478)
  have w873099 : (k' : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) := Nat.floor_le (by positivity)
  have hkk' : (k : ℝ) ≤ k' := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
    exact_mod_cast Nat.le_floor (hH.w470813.trans h1)
  have w799821 : (0 : ℝ) < k' := by exact_mod_cast (by omega : 0 < k')
  have hsupp : ∀ α j μ, w858600 h η (w716736 A f) α j μ ≠ 0 → h ≤ μ ∧ μ ≤ 19 / 10 * h := by
    intro α j μ w713276
    obtain ⟨i, hi, hμ⟩ := hCS.supp α j μ w713276
    rw [Finset.mem_Ico] at hi
    have hb := w767739.w339575 (g := g) (K := k₁) (by rw [hη]; exact hH.ratio)
      (by simpa using hi.2) hμ
    rw [hβ] at hb
    exact hb
  have w632629 : (0 : ℝ) ≤ J := by linarith [hH.w144903]
  have w328243 : v307400.w152899 e q 1 J := fun π => by
    have h1 := hH.w938749 π
    have h2 : (1 : ℝ) * J * q (e.lo π) ≤ Hn * J * q (e.lo π) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w220145 w632629) (Nat.cast_nonneg _)
    linarith
  have w270733 : Real.log Hn ≤ Θ :=
    le_trans (Real.log_le_log (by linarith) (by linarith)) w772260
  have w423507 : 0 ≤ Θ := by linarith
  have w892868 : ∀ α, Real.log (Q α) ≤ 12 * Θ := fun α => by
    have := (hQb α).2.2 z hqz
    linarith
  have w462342 : (m : ℝ) ≤ 12 * Θ := by linarith
  have w396357 : sc.n * Real.log sc.Y ≤ 12 * Θ := by linarith [hE.w848283]
  have w823132 : Real.log (Hn + k') ≤ 12 * Θ := by
    have hT' : (1 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := le_trans (one_le_pow₀ (by norm_num)) w879478
    have hle : Hn + k' ≤ (2 * Hn) * sc.T ^ (1 / 100 : ℝ) := by
      have h1 := Nat.floor_le (a := sc.T ^ (1 / 100 : ℝ)) (by positivity)
      have h2 : Hn ≤ Hn * sc.T ^ (1 / 100 : ℝ) := le_mul_of_one_le_right (by linarith) hT'
      have h3 : sc.T ^ (1 / 100 : ℝ) ≤ Hn * sc.T ^ (1 / 100 : ℝ) := le_mul_of_one_le_left (by positivity) w220145
      have h4 : (2 * Hn) * sc.T ^ (1 / 100 : ℝ) = Hn * sc.T ^ (1 / 100 : ℝ) + Hn * sc.T ^ (1 / 100 : ℝ) := by ring
      rw [h4]
      linarith
    have h1 := Real.log_le_log (by positivity) hle
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow w404670] at h1
    have := hE.w943696
    linarith
  obtain ⟨α₀⟩ := (inferInstance : Nonempty σ)
  have w263766 : Real.log (g.β * sc.T) ≤ 12 * Θ := by
    have w307765 := hCS.w311812 α₀
    have w722820 : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ (by linarith [(w883580.w816080.w722368 sc).1])
    have hb1 : 1 ≤ g.β * sc.T := by rw [hβ]; exact one_le_mul_of_one_le_of_one_le w420040 w857782
    have h2 : (g.β * sc.T) ^ c' ≤ Q α₀ :=
      le_trans (le_mul_of_one_le_left (by positivity) w722820) w307765
    have hl := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at hl
    have w308160 : 0 ≤ Real.log (g.β * sc.T) := Real.log_nonneg hb1
    have h3 : Real.log (g.β * sc.T) ≤ (c' : ℝ) * Real.log (g.β * sc.T) :=
      le_mul_of_one_le_left w308160 (by exact_mod_cast (by omega : 1 ≤ c'))
    linarith [w892868 α₀]
  have w941235 : ∀ u : Fin k', w767739.w692845 Hn u ≠ 0 ∧ w767739.w692845 Hn u ≠ 1 :=
    fun u => by
      have := w767739.w005020 w220145 u
      omega
  have w063429 : 4 * (19 / 10 * h) ≤ (k' : ℝ) * t := by
    have h1 := hH.w571296
    rw [hH.w193262] at h1
    have h2 : (k : ℝ) * t ≤ k' * t := mul_le_mul_of_nonneg_right hkk' (by positivity)
    linarith
  have w417284 : 1 ≤ sc.G := le_trans w857782 sc.w935568
  have hΛ : ((t : ℝ) * sc.G * sc.T) ^ c' ≤ sc.ω.Λ := by
    have w646872 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le w420040 w857782
    have w739744 : h ≤ sc.G :=
      le_trans (le_trans (le_mul_of_one_le_right hh.le w857782) (le_self_pow₀ w646872 (by omega))) hE.w919198
    have w449538 : (t : ℝ) ≤ sc.G := le_trans hH.w318159 w739744
    have h3 : (t : ℝ) * sc.G * sc.T ≤ sc.G ^ 3 := by
      have := sc.w935568
      calc (t : ℝ) * sc.G * sc.T ≤ sc.G * sc.G * sc.G := by gcongr
        _ = sc.G ^ 3 := by ring
    calc ((t : ℝ) * sc.G * sc.T) ^ c' ≤ (sc.G ^ 3) ^ c' := pow_le_pow_left₀ (by positivity) h3 c'
      _ = sc.G ^ (3 * c') := by rw [← pow_mul]
      _ ≤ sc.G ^ c := pow_le_pow_right₀ w417284 (by omega)
      _ ≤ sc.ω.Λ := hE.w694232
  set Rx : ℕ := ⌈(t : ℝ) * sc.G ^ 5⌉₊ + 2 with w593010
  have hR1 : (t : ℝ) * sc.G ^ 5 + 2 ≤ Rx := by
    rw [w593010]
    push_cast
    linarith [Nat.le_ceil ((t : ℝ) * sc.G ^ 5)]
  have w043364 : (Rx : ℝ) ≤ sc.G ^ 7 := by
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (t : ℝ) * sc.G ^ 5)
    have w449538 : (t : ℝ) ≤ sc.G := by
      have w646872 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le w420040 w857782
      exact le_trans hH.w318159 (le_trans (le_trans (le_mul_of_one_le_right hh.le w857782)
        (le_self_pow₀ w646872 (by omega))) hE.w919198)
    have h2 : (t : ℝ) * sc.G ^ 5 ≤ sc.G ^ 6 := by
      have : (t : ℝ) * sc.G ^ 5 ≤ sc.G * sc.G ^ 5 := mul_le_mul_of_nonneg_right w449538 (by positivity)
      linarith [show sc.G * sc.G ^ 5 = sc.G ^ 6 by ring]
    have h3 : 3 ≤ sc.G ^ 6 := le_trans w626430 (le_self_pow₀ w417284 (by norm_num))
    have h4 : sc.G ^ 7 = sc.G ^ 6 * sc.G := by ring
    have h5 : sc.G ^ 6 * 3 ≤ sc.G ^ 6 * sc.G := mul_le_mul_of_nonneg_left w626430 (by positivity)
    rw [w593010]
    push_cast
    linarith
  obtain ⟨w218667, w105040, w054985, hDz⟩ := hcx c' (by omega) w sc g w106278 hG e (w858600 h η (w716736 A f)) m 0 k₁.toNat 5
    q Q (Hn + k') hCS w353905 (w767739.w692845 Hn) (w767739.w409888 Hn)
    (fun u => w767739.w391505 w220145 u) t w833424 Rx hR1 w043364 X₀ w640087
  obtain ⟨w472461, w423081⟩ := hce c' (by omega) w sc g w106278 hG e (w858600 h η (w716736 A f)) m 0 k₁.toNat 5 q Q
    (Hn + k') hCS h (19 / 10 * h) hsupp (le_refl _) (by linarith) J (by linarith [hH.w144903]) w328243 (12 * Θ) w462342
    w892868 w396357 w823132 w263766 w353905 (w767739.w692845 Hn) (w767739.w409888 Hn) w809222 w873099
    (fun u => w767739.w391505 w220145 u) w941235 t w833424 hH.w318159 w063429 hΛ X₀ w640087 w218667 w105040
    (fun u => by rw [w054985 u]; exact ⟨hR1, w043364⟩) hDz
  have hsq : Real.sqrt (10 * Real.log J / J) = ϖ := by
    rw [← hH.w788387]
    exact Real.sqrt_sq hH.w230822
  have w032394 : ∀ x : ℝ, x ≤ (12 * Θ) ^ c' * Fintype.card σ * (k' * (19 / 10 * h) * t * Real.sqrt (10 * Real.log J / J) +
      (19 / 10 * h) ^ 2 + Fintype.card σ * k' ^ 2 * (t : ℝ) ^ ((3 : ℝ) / 2) + k' ^ 2 * (t : ℝ) ^ 2 / sc.T) →
      x ≤ w931092 (5 * c' + 2 + cs) Θ (Fintype.card σ) k' h ϖ t sc.T := fun x hx => by
    rw [hsq] at hx
    exact hx.trans (w767739.w595755 w681951 (by omega) (Fintype.card σ) k' t (by positivity) (by linarith)
      hH.w230822 w404670)
  refine ⟨w218667, fun v => ?_, fun ℓ p => w032394 _ (w472461 ℓ p), fun v => ?_⟩
  · refine ⟨fun h0 => by simpa using congrArg Prod.snd h0, fun u => ?_⟩
    have hlt : (ν v : ℝ) < (w767739.w692845 Hn u : ℝ) :=
      lt_of_le_of_lt (hH.nodes v).2 (w767739.w285736 Hn u)
    have w713276 : ν v ≠ w767739.w692845 Hn u := by
      intro h0
      rw [h0] at hlt
      exact lt_irrefl _ hlt
    have w500060 : ((ν v : ℤ) : ℚ) - (w767739.w692845 Hn u : ℚ) ≠ 0 := by
      rw [sub_ne_zero]
      exact_mod_cast w713276
    simp only [w904492.v999155.v957874, w105040 u]
    simp [w320320]
    first
      | exact w713276
      | (intro h0; apply w500060; linarith)
      | (intro h0; apply w713276; linarith)
      | (intro h0; apply w713276; exact_mod_cast (by linarith : ((ν v : ℤ) : ℚ) = (w767739.w692845 Hn u : ℚ)))
  · have hv1 := hH.nodes v
    have w224187 : (0 : ℝ) ≤ k' := Nat.cast_nonneg k'
    have w914497 : |((ν v : ℤ) : ℝ)| ≤ Hn + k' := by
      rw [abs_of_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ ν v))]
      linarith [hv1.2]
    have w713276 : ∀ u : Fin k', ν v ≠ w767739.w692845 Hn u := fun u h0 => by
      have hlt := lt_of_le_of_lt hv1.2 (w767739.w285736 Hn u)
      rw [h0] at hlt
      exact lt_irrefl _ hlt
    have hF := w032394 _ (w423081 (ν v) w914497 w713276)
    have d1 : dist ((e.v049779 (ν v) s.y).Y X₀) ((e.v049779 (ν v) (w889322.v361912 fun α => (s.ζ α).tow889322)).Y X₀) ≤
        ε * Real.sqrt (Fintype.card σ) :=
      (v477383.w623087.w062687 1 _ (v477383.w623087.v663963 _ s.w305471)) X₀ w640087
    have d2 := w621878 c' (by omega) w sc g w106278 hG e (w858600 h η (w716736 A f)) m 0 k₁.toNat 5 q Q (Hn + k') hCS w353905
      s.ζ s.good (v := ν v) (by have := hv1.1; omega) hv1.2 (by linarith) hH.w144903 hH.w938749 hH.w788387 hH.w230822 X₀ w640087
    have d3 := le_trans (le_abs_self _) (Real.abs_le_sqrt hF)
    have w278878 : (k' : ℝ≥0) ≠ 0 := by exact_mod_cast (by omega : k' ≠ 0)
    have hC : t • (v307400.w828377 e (fun α => (w353905 α).tow223076.tow889322) (ν v) q).Y X₀ =
        (k' : ℝ≥0)⁻¹ • (((k' : ℝ≥0) * t) • (v307400.w828377 e (fun α => (w353905 α).tow223076.tow889322) (ν v) q).Y X₀) := by
      rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ w278878, one_mul]
    have w881442 := dist_triangle4 (t • (e.v049779 (ν v) s.y).Y X₀)
      (t • (e.v049779 (ν v) (w889322.v361912 fun α => (s.ζ α).tow889322)).Y X₀)
      (t • (v307400.w828377 e (fun α => (w353905 α).tow223076.tow889322) (ν v) q).Y X₀)
      ((k' : ℝ≥0)⁻¹ • w218667.v565840.v892529 ((ν v : ℚ), (1 : ℚ)))
    have e1 := w357961.w903466.v039638 t ((e.v049779 (ν v) s.y).Y X₀)
      ((e.v049779 (ν v) (w889322.v361912 fun α => (s.ζ α).tow889322)).Y X₀)
    have e2 := w357961.w903466.v039638 t ((e.v049779 (ν v) (w889322.v361912 fun α => (s.ζ α).tow889322)).Y X₀)
      ((v307400.w828377 e (fun α => (w353905 α).tow223076.tow889322) (ν v) q).Y X₀)
    have w694113 : dist (t • (v307400.w828377 e (fun α => (w353905 α).tow223076.tow889322) (ν v) q).Y X₀)
        ((k' : ℝ≥0)⁻¹ • w218667.v565840.v892529 ((ν v : ℚ), (1 : ℚ))) =
        (k' : ℝ)⁻¹ * dist (w218667.v565840.v892529 ((ν v : ℚ), (1 : ℚ)))
          (((k' : ℝ≥0) * t) • (v307400.w828377 e (fun α => (w353905 α).tow223076.tow889322) (ν v) q).Y X₀) := by
      rw [hC, w357961.w903466.v039638, dist_comm]
      simp
    rw [e1, e2, w694113] at w881442
    have w846707 : (0 : ℝ) ≤ t := t.2
    have w747348 := mul_le_mul_of_nonneg_left d1 w846707
    have w583709 := mul_le_mul_of_nonneg_left d2 w846707
    have w462446 := mul_le_mul_of_nonneg_left d3 (inv_nonneg.2 w224187)
    have eq : (t : ℝ) * (ε * Real.sqrt (Fintype.card σ)) +
        t * (9 * ϖ * Real.sqrt (Fintype.card σ) + 20 * Real.sqrt (Fintype.card σ) / sc.T) +
        (k' : ℝ)⁻¹ * Real.sqrt (w931092 (5 * c' + 2 + cs) Θ (Fintype.card σ) k' h ϖ t sc.T) =
        t * (ε + 9 * ϖ + 20 / sc.T) * Real.sqrt (Fintype.card σ) +
          Real.sqrt (w931092 (5 * c' + 2 + cs) Θ (Fintype.card σ) k' h ϖ t sc.T) / k' := by
      ring
    linarith

end w920300.w502244.w767491
