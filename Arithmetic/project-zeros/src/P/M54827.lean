module

public import P.M54296
public import P.M53687
public import P.M81327
public import P.M01786
public import P.M03106
public import P.M51302
public import P.M30227

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w947691

open w883580 w357961 w357961.w080701 w903466 w920300.w502244 w920300.v307400

private theorem w926836 {w : w883580.w178017} {σ : Type} [Fintype σ] (x : σ → w.A.M.F)
    {T G e : ℝ} (c₁ : ℕ) (hT : 100 ≤ T) (w743664 : T ^ (c₁ + 3) ≤ G) (hcard : (Fintype.card σ : ℝ) ≤ T)
    (he : e ≤ (T ^ (c₁ + 3))⁻¹) (hx0 : ∀ i, (x i).v463997 = 0) (hx : ∀ i, w.v090508 (x i) G G e) :
    w.v090508 (w381257 Finset.univ x) (8 * G ^ 2) (10 ^ 6 * G ^ 6) (T ^ (c₁ + 1))⁻¹ := by
  classical
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have w404670 : (0 : ℝ) < T := by linarith
  have w236722 : T ≤ T ^ (c₁ + 3) := le_self_pow₀ w857782 (by omega)
  have w002358 : T ≤ G := w236722.trans w743664
  have w736210 : 0 < G := by linarith
  have hpos : 0 < T ^ (c₁ + 3) := by positivity
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : ℝ, e₀ = (T ^ (c₁ + 3))⁻¹ := ⟨_, rfl⟩
  have w848723 : 0 < e₀ := by rw [he₀]; positivity
  have w254653 : e₀ ≤ 1 := by rw [he₀]; exact inv_le_one_of_one_le₀ (one_le_pow₀ w857782)
  obtain ⟨N, w902749⟩ : ∃ N : ℕ, N = Fintype.card σ + 1 := ⟨_, rfl⟩
  have hN1 : (1 : ℝ) ≤ N := by
    rw [w902749]; push_cast; linarith [(Nat.cast_nonneg (Fintype.card σ) : (0 : ℝ) ≤ _)]
  have hN2 : (N : ℝ) ≤ 2 * T := by rw [w902749]; push_cast; linarith
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = N * (G + 2) := ⟨_, rfl⟩
  have hS0 : 0 < S := by rw [hS]; positivity
  have w773264 : S ≤ 4 * G ^ 2 := by
    rw [hS]
    calc (N : ℝ) * (G + 2) ≤ (2 * G) * (2 * G) := by gcongr <;> linarith
      _ = 4 * G ^ 2 := by ring
  have hS1 : 1 ≤ S := by rw [hS]; nlinarith
  have w463900 : Real.log (2 * S / e₀) ≤ 8 * G ^ 3 := by
    have hq : 2 * S / e₀ = 2 * S * T ^ (c₁ + 3) := by rw [he₀, div_inv_eq_mul]
    rw [hq]
    have h1 := Real.log_le_sub_one_of_pos (show 0 < 2 * S * T ^ (c₁ + 3) by positivity)
    have h2 : 2 * S * T ^ (c₁ + 3) ≤ 2 * (4 * G ^ 2) * G := by gcongr
    nlinarith
  have w823810 : 0 ≤ Real.log (2 * S / e₀) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ w848723]
    linarith
  obtain ⟨ω, -, -, hΛ, -⟩ := w127349 (x := max (10 ^ 6)
      (8 * S * (N : ℝ) ^ 3 * ((N : ℝ) * G + 2000 * N * S * Real.log (2 * S / e₀)) / (1 / 2 : ℝ) ^ 3))
      (le_max_left _ _)
  have hsum := (w.w250156 Finset.univ (N := N) (by rw [w902749]; simp) (by rw [w902749]; omega) x
    (fun _ => 1) ω (R₀ := G) (B₀ := G) (e₀ := e₀) (e₁ := 1 / 2) (S := S) (fun i _ => hx0 i)
    (fun i _ => w178017.v090508.mono w (hx i) le_rfl le_rfl (he.trans he₀.symm.le)) (fun _ _ => le_rfl)
    (by linarith) w736210.le w848723 w254653 (by norm_num) hS ((le_max_right _ _).trans hΛ)).1
  simp only [one_smul] at hsum
  refine w178017.v090508.mono w hsum (by linarith) ?_ ?_
  · have w729139 : (N : ℝ) ≤ 2 * G := by linarith
    have h1 : (N : ℝ) * G ≤ 2 * G ^ 6     := by
      have : G ^ 2 ≤ G ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
    have h2 : 2000 * (N : ℝ) * S * Real.log (2 * S / e₀) ≤ 2000 * (2 * G) * (4 * G ^ 2) * (8 * G ^ 3) := by
      gcongr
    nlinarith
  · have hp : T ^ (c₁ + 3) = T ^ (c₁ + 1) * T ^ 2 := by rw [← pow_add]
    have hp0 : 0 < T ^ (c₁ + 1) := by positivity
    calc 20 * (N : ℝ) * e₀ ≤ 20 * (2 * T) * e₀ := by gcongr
      _ = (T ^ (c₁ + 1))⁻¹ * (40 / T) := by rw [he₀, hp]; field_simp; ring
      _ ≤ (T ^ (c₁ + 1))⁻¹ * 1 := by
          gcongr
          rw [div_le_one w404670]; linarith
      _ = (T ^ (c₁ + 1))⁻¹ := mul_one _

private theorem w117725 {c c₁ : ℕ} (hc : c₁ + 5 ≤ c) {sc : w816080} {g : w566519} (hR : w111917 c sc g)
    (hG : (g.β * sc.T) ^ c ≤ sc.G) : sc.T ^ (c₁ + 5) ≤ sc.G ∧ sc.e ≤ (sc.T ^ (c₁ + 3))⁻¹ := by
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  unfold w111917 w386538 at hR
  obtain ⟨⟨he, -⟩, -, -, hβ, -⟩ := hR
  have w195375 : 1 ≤ g.β := (one_le_pow₀ w857782).trans hβ
  have h1 : sc.T ^ (c₁ + 5) ≤ sc.T ^ c := pow_le_pow_right₀ w857782 hc
  have h2 : sc.T ^ c ≤ (g.β * sc.T) ^ c :=
    pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) w195375) c
  refine ⟨h1.trans (h2.trans hG), he.trans ?_⟩
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 (by omega))

private theorem w439049 {w : w883580.w178017} {sc : w816080} {Pl w776805 σ : Type} [Fintype σ] [DecidableEq σ]
    (e : w561867 Pl w776805 σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.w514595 sc (Q α) (st α)) (u : ℤ) (c₁ : ℕ) (hT : 100 ≤ sc.T) (w743664 : sc.T ^ (c₁ + 3) ≤ sc.G)
    (hcard : (Fintype.card σ : ℝ) ≤ sc.T) (he : sc.e ≤ (sc.T ^ (c₁ + 3))⁻¹) (X : w131897 → Box Q) (hX : w369767 X) :
    w.v090508 ((w479061 e (fun α => (J α).tow223076.tow889322) u).Y X) (8 * sc.G ^ 2) (10 ^ 6 * sc.G ^ 6)
      (sc.T ^ (c₁ + 1))⁻¹ := by
  classical
  have hY : w369767 fun o => e.w381272 u (X o) := v477383.w723595 (e.w259327 u) X hX
  have w734129 : ∀ α, w369767 fun o => e.w381272 u (X o) α :=
    ((w834876 (E := fun α o => e.w381272 u (X o) α)).mp hY).1
  exact w926836 (fun α => (J α).Y fun o => e.w381272 u (X o) α) c₁ hT w743664 hcard he
    (fun α => (J α).mean _ (w734129 α)) (fun α => (J α).approx _ (w734129 α))

private theorem w121288 {sc : w816080} {σ : Type} [Fintype σ]
    (h : (Fintype.card σ : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100)) : (Fintype.card σ : ℝ) ≤ sc.T := by
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  refine h.trans ?_
  simpa using Real.rpow_le_rpow_of_exponent_le w857782 (show (1 : ℝ) / 100 ≤ 1 by norm_num)

theorem w187630 (hS : w416668) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ] [DecidableEq σ] (e : w561867 Pl w776805 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      w780015 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.w514595 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      v477383.v542217 (w479061 e (fun α => (J α).tow223076.tow889322) u) (sc.G ^ 4) (sc.G ^ 20) (sc.T ^ c₁)⁻¹ := by
  refine ⟨c₁ + 5, ?_⟩
  intro c hc w sc g hR hG Pl w776805 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC J u _ X hX
  have hT := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  obtain ⟨w893384, he⟩ := w117725 hc hR hG
  have w743664 : sc.T ^ (c₁ + 3) ≤ sc.G := (pow_le_pow_right₀ w857782 (by omega)).trans w893384
  have hG : 100 ≤ sc.G := (le_self_pow₀ w857782 (by omega)).trans w743664 |>.trans' hT
  have h := w439049 e J u c₁ hT w743664 (w121288 hC.card_le) he X hX
  refine w178017.v090508.mono w h ?_ ?_ ?_
  · have w688451 : 100 ≤ sc.G ^ 2 := by nlinarith
    have h4 : sc.G ^ 4 = sc.G ^ 2 * sc.G ^ 2 := by ring
    rw [h4]
    nlinarith
  · have w428469 : (100 : ℝ) ^ 14 ≤ sc.G ^ 14 := pow_le_pow_left₀ (by norm_num) hG 14
    have w911673 : 0 ≤ sc.G ^ 6 := by positivity
    have : sc.G ^ 20 = sc.G ^ 6 * sc.G ^ 14 := by ring
    rw [this]
    nlinarith
  · exact inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 (by omega))

theorem w001477 (hS : w416668) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ] [DecidableEq σ] (e : w561867 Pl w776805 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      w780015 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.w514595 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      v477383.v542217 (w153456.w884070 e (fun α => (J α).tow223076.tow889322) u N) (sc.G ^ 4) (sc.G ^ 20) (sc.T ^ c₁)⁻¹ := by
  classical
  refine ⟨c₁ + 5, ?_⟩
  intro c hc w sc g hR hG Pl w776805 σ _ _ _ _ e st m l L q₀ N Q _ _ w768333 hC J u _ X hX
  have hT := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w404670 : (0 : ℝ) < sc.T := by linarith
  obtain ⟨w893384, he⟩ := w117725 hc hR hG
  have w743664 : sc.T ^ (c₁ + 3) ≤ sc.G := (pow_le_pow_right₀ w857782 (by omega)).trans w893384
  have w366393 : sc.T ^ 5 ≤ sc.G := (pow_le_pow_right₀ w857782 (by omega)).trans w893384
  have w038467 : sc.T ≤ sc.G := (le_self_pow₀ w857782 (by omega)).trans w366393
  have w833019 : (10 : ℝ) ^ 10 ≤ sc.G := by
    refine le_trans ?_ w366393
    calc (10 : ℝ) ^ 10 = 100 ^ 5 := by norm_num
      _ ≤ sc.T ^ 5 := pow_le_pow_left₀ (by norm_num) hT 5
  have hcard := w121288 hC.card_le
  have hAdd : w369767 fun o => w961946 (X o).1 (X o).2 := v477383.w723595 w876560 X hX
  have hA := w439049 e J u c₁ hT w743664 hcard he _ hAdd
  have hfst : w369767 fun o => (X o).1 := v477383.w723595 v477383.w668252 X hX
  have hH : H (fun o => (X o).1) ≤ sc.T ^ 2 := by
    have h1 := w883580.w340130 hfst.1
    have w216844 : (Fintype.card (w502244.Box Q) : ℝ) = ∏ α, (Q α : ℝ) := by
      simp [w502244.Box, Fintype.card_pi, ZMod.card]
    have h2 : Real.log (∏ α, (Q α : ℝ)) = ∑ α, Real.log (Q α) :=
      Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))
    have h3 : ∑ α, Real.log (Q α) ≤ Fintype.card σ * (sc.T / 100) := by
      have := Finset.sum_le_card_nsmul Finset.univ (fun α => Real.log (Q α)) (sc.T / 100)
        (fun α _ => hC.w328857 α)
      simpa [nsmul_eq_mul] using this
    rw [w216844, h2] at h1
    have h4 : (Fintype.card σ : ℝ) * (sc.T / 100) ≤ sc.T * (sc.T / 100) := by gcongr
    nlinarith
  have w736210 : 0 < sc.G := by linarith
  have w417284 : 1 ≤ sc.G := by linarith
  have w626430 : sc.G ≤ sc.G ^ 3 := le_self_pow₀ w417284 (by norm_num)
  obtain ⟨ω, -, -, hΛ, -⟩ := w127349 (x := max (10 ^ 6) ((sc.G ^ 24) ^ 140)) (le_max_left _ _)
  have hr : v477383.w182047.w111917 (sc.G ^ 24) (sc.G ^ 3) (1 / (4 * sc.G ^ 3)) := by
    refine ⟨by linarith, le_of_eq (by ring), le_rfl, ?_, ⟨ω, (le_max_right _ _).trans hΛ⟩⟩
    rw [div_le_one (by positivity)]
    linarith
  have hB := v477383.w182047.w478178 hr hA (by nlinarith) (by
      have w643135 : (4 * 10 ^ 6 : ℝ) ≤ sc.G ^ 18 :=
        le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) w833019 18)
      have : sc.G ^ 24 = sc.G ^ 6 * sc.G ^ 18 := by ring
      rw [this]
      nlinarith [pow_pos w736210 6])
    1 (by simpa using one_le_pow₀ w417284) hfst.1 (σ := sc.T) w857782 (by linarith) hH (η := 1 / sc.G ^ 24) le_rfl
    (div_le_one_of_le₀ (one_le_pow₀ w417284) (by positivity))
  simp only [NNReal.coe_one, one_mul] at hB
  refine w178017.v090508.mono w hB ?_ ?_ ?_
  ·
    have hq : sc.T / (1 / (4 * sc.G ^ 3)) = 4 * sc.T * sc.G ^ 3 := by rw [one_div, div_inv_eq_mul]; ring
    have w817782 : Real.log sc.G ≤ sc.G := (Real.log_le_sub_one_of_pos w736210).trans (by linarith)
    have h5 : 4 * sc.T * sc.G ^ 3 ≤ sc.G ^ 5 := by
      have : sc.G ^ 5 = sc.G * sc.G * sc.G ^ 3 := by ring
      rw [this]
      gcongr
      linarith
    have hl : Real.log (sc.T / (1 / (4 * sc.G ^ 3))) ≤ 5 * sc.G := by
      rw [hq]
      calc Real.log (4 * sc.T * sc.G ^ 3) ≤ Real.log (sc.G ^ 5) := Real.log_le_log (by positivity) h5
        _ = 5 * Real.log sc.G := by rw [Real.log_pow]; norm_num
        _ ≤ 5 * sc.G := by linarith
    have w308160 : 0 ≤ 1 + Real.log (sc.T / (1 / (4 * sc.G ^ 3))) := by
      have : 0 ≤ Real.log (sc.T / (1 / (4 * sc.G ^ 3))) := by
        rw [hq]; apply Real.log_nonneg; nlinarith [one_le_pow₀ (n := 3) w417284]
      linarith
    have hR1 : 20 * sc.T * (1 + Real.log (sc.T / (1 / (4 * sc.G ^ 3)))) ≤ 20 * sc.G * (6 * sc.G) := by
      gcongr
      linarith
    have hη : 1 / sc.G ^ 24 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ w417284) (by positivity)
    have w688451 : 1000 ≤ sc.G ^ 2 := by nlinarith
    have h4 : sc.G ^ 4 = sc.G ^ 2 * sc.G ^ 2 := by ring
    rw [h4]
    nlinarith
  ·
    have w817782 : Real.log sc.G ≤ sc.G := (Real.log_le_sub_one_of_pos w736210).trans (by linarith)
    have hl : Real.log (sc.G ^ 24) ≤ 24 * sc.G := by rw [Real.log_pow]; push_cast; linarith
    have h7 : (10 : ℝ) ^ 9 ≤ sc.G ^ 7 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) w833019 7)
    have w800085 : 0 ≤ sc.G ^ 13 := by positivity
    have e1 : 10 ^ 6 * sc.G ^ 6 ≤ 10 ^ 6 * sc.G ^ 13 := by
      gcongr
      · norm_num
    have e2 : 2 * 10 ^ 6 * (sc.G ^ 3) ^ 4 * Real.log (sc.G ^ 24) ≤ 2 * 10 ^ 6 * (sc.G ^ 3) ^ 4 * (24 * sc.G) := by
      gcongr
    have w694113 : (2 * 10 ^ 6 * (sc.G ^ 3) ^ 4 * (24 * sc.G) : ℝ) = 48 * 10 ^ 6 * sc.G ^ 13 := by ring
    have w033666 : sc.G ^ 20 = sc.G ^ 13 * sc.G ^ 7 := by ring
    rw [w033666]
    nlinarith
  ·
    have ht : 0 < (sc.T ^ c₁)⁻¹ := by positivity
    have e1 : (sc.T ^ (c₁ + 1))⁻¹ ≤ (sc.T ^ c₁)⁻¹ * 100⁻¹ := by
      rw [pow_succ, mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) hT) ht.le
    have e2 : 1 / sc.G ≤ (sc.T ^ c₁)⁻¹ * 100⁻¹ := by
      rw [one_div]
      refine (inv_anti₀ (by positivity) w893384).trans ?_
      rw [pow_add, mul_inv]
      refine mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) ?_) ht.le
      exact hT.trans (le_self_pow₀ w857782 (by norm_num))
    have w694113 : 1 / (4 * sc.G ^ 3) ≤ 1 / sc.G := one_div_le_one_div_of_le w736210 (by linarith)
    have w033666 : 1 / sc.G ^ 24 ≤ 1 / sc.G := one_div_le_one_div_of_le w736210 (le_self_pow₀ w417284 (by norm_num))
    linarith

end w920300.v307400.w947691
