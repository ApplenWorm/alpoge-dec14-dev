module
public import P.M87392
public import P.M60904

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w658928

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter
open w920300.w164049

private theorem w879161 {w : w883580.w178017} {sc : w816080} {Θ : ℝ} {κ m : ℕ} {Q : Fin (m + 1) → ℕ}
    [∀ i, NeZero (Q i)] {a : ℕ → ℝ → ℝ≥0} (J : ∀ i, w.w514595 sc (Q i) a) (B : w131897 → w231710 (κ := κ) Q)
    (hB : w369767 B) (hΘ : 100 ≤ Θ) (w074880 : Θ ^ 40 ≤ sc.T) (w394628 : (m : ℝ) ≤ Θ)
    (hN1 : (1 : ℝ) ≤ ((Fintype.card (w536022 κ m) + 1 : ℕ) : ℝ))
    (w360284 : ((Fintype.card (w536022 κ m) + 1 : ℕ) : ℝ) ≤ 3 * Θ ^ 2) (he : sc.e ≤ (sc.T ^ 2)⁻¹)
    (hΛ : sc.G ^ 14 ≤ sc.ω.Λ) :
    w.v090508 ((w889322.smul ((5 * m : ℕ) : ℝ≥0)
        (w889322.v361912 fun α : w536022 κ m => (J α.2).tow223076.tow889322)).Y B) (sc.G ^ 10) (sc.G ^ 10) (100 / sc.T) := by
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w743664 : sc.T ≤ sc.G := sc.w935568
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : 0 < sc.T := by linarith
  have w417284 : (1 : ℝ) ≤ sc.G := by linarith
  have w852216 : Θ ≤ sc.G := by
    have : Θ ≤ Θ ^ 40 := le_self_pow₀ w650868 (by norm_num)
    linarith
  have he₀ : 0 < (sc.T ^ 2)⁻¹ := by positivity
  have w674354 : ∀ α, w369767 (fun o => B o α) := w883580.w644756 (X := fun α o => B o α) hB
  obtain ⟨w247534, hS1, w119855, w453616, he1, w239942⟩ := w169921 (K := ((1 : ℝ≥0) : ℝ)) hΘ w074880 w743664 hN1 w360284
    (by simp) (by simpa using w650868)
  have hP := w467657 (fun α : w536022 κ m => (J α.2).Y fun o => B o α) (fun _ => 1) 1 le_rfl
    (fun _ => le_rfl) sc.ω w417284 he₀ w247534 (fun α => (J α.2).mean _ (w674354 α))
    (fun α => w178017.v090508.mono w ((J α.2).approx _ (w674354 α)) le_rfl le_rfl he) (w453616.trans hΛ)
  simp only [one_smul] at hP
  have w460004 := w132731 hP ((5 * m : ℕ) : ℝ≥0)
  have h5 : (((5 * m : ℕ) : ℝ≥0) : ℝ) ≤ 5 * Θ := by push_cast; linarith
  have w502008 : (0 : ℝ) ≤ (((5 * m : ℕ) : ℝ≥0) : ℝ) := by positivity
  have w268925 : ∀ j k : ℕ, j ≤ k → sc.G ^ j ≤ sc.G ^ k := fun j k h => pow_le_pow_right₀ w417284 h
  have hS0 : 0 ≤ 2 * (((Fintype.card (w536022 κ m) + 1 : ℕ) : ℝ) * (((1 : ℝ≥0) : ℝ) * sc.G + 2)) := by positivity
  refine w178017.v090508.mono w w460004 ?_ ?_ ?_
  · calc (((5 * m : ℕ) : ℝ≥0) : ℝ) * (2 * (((Fintype.card (w536022 κ m) + 1 : ℕ) : ℝ) * (((1 : ℝ≥0) : ℝ) * sc.G + 2)))
        ≤ (5 * Θ) * (2 * (sc.G ^ 2 / 100)) := by gcongr
      _ ≤ sc.G * sc.G ^ 2 := by nlinarith
      _ = sc.G ^ 3 := by ring
      _ ≤ sc.G ^ 10 := w268925 3 10 (by norm_num)
  · have w152520 : 0 ≤ ((Fintype.card (w536022 κ m) + 1 : ℕ) : ℝ) * (((1 : ℝ≥0) : ℝ) * sc.G) +
        2000 * ((Fintype.card (w536022 κ m) + 1 : ℕ) : ℝ) *
        (((Fintype.card (w536022 κ m) + 1 : ℕ) : ℝ) * (((1 : ℝ≥0) : ℝ) * sc.G + 2)) *
        Real.log (2 * (((Fintype.card (w536022 κ m) + 1 : ℕ) : ℝ) * (((1 : ℝ≥0) : ℝ) * sc.G + 2)) /
          (((1 : ℝ≥0) : ℝ) * (sc.T ^ 2)⁻¹)) := by
      positivity
    calc _ ≤ (5 * Θ) * sc.G ^ 8 := mul_le_mul h5 w119855 w152520 (by positivity)
      _ ≤ sc.G ^ 2 * sc.G ^ 8 := by
          gcongr
          nlinarith
      _ = sc.G ^ 10 := by ring
  · calc (((5 * m : ℕ) : ℝ≥0) : ℝ) * (20 * ((Fintype.card (w536022 κ m) + 1 : ℕ) : ℝ) *
          (((1 : ℝ≥0) : ℝ) * (sc.T ^ 2)⁻¹))
        ≤ (5 * Θ) * (20 * ((Fintype.card (w536022 κ m) + 1 : ℕ) : ℝ) * (((1 : ℝ≥0) : ℝ) * (sc.T ^ 2)⁻¹)) := by
          gcongr
      _ = 100 * Θ * ((Fintype.card (w536022 κ m) + 1 : ℕ) : ℝ) * (((1 : ℝ≥0) : ℝ) * (sc.T ^ 2)⁻¹) := by ring
      _ ≤ 1 / sc.T := he1
      _ ≤ 100 / sc.T := by gcongr; norm_num

private theorem w322953 {w201609 : ℝ} {w : w883580.w178017} {sc : w816080} {Θ : ℝ} {κ m : ℕ} {ϖ : ℝ≥0} {R : ℕ}
    {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] {a : ℕ → ℝ → ℝ≥0} (J : ∀ i, w.w514595 sc (Q i) a)
    (B : w131897 → w231710 (κ := κ) Q) (hB : w369767 B)
    (hCf : ∀ (w882505 : Fin 3 → w.A.M.F) (R₀ : ℕ) (hz : ∀ v, w904492.w327685 (w882505 v) R₀), (∀ v, w.A.w152852 (w882505 v)) →
      1 ≤ R₀ →
      w.d.D ((v477383.w480057 w999859 w882505 R₀ hz).v565840.v892529 ((((1, 0) : ℤ × ℤ).1 : ℚ), (((1, 0) : ℤ × ℤ).2 : ℚ))) ≤
        ∑ v, w.d.D (w882505 v) + w201609 * (R₀ : ℝ) ^ 2)
    (w868192 : 0 ≤ w201609) (w860327 : w201609 ≤ sc.G) (hΘ : 100 ≤ Θ) (w074880 : Θ ^ 40 ≤ sc.T) (hm : 1 ≤ m)
    (w394628 : (m : ℝ) ≤ Θ) (hN1 : (1 : ℝ) ≤ ((Fintype.card (w536022 κ m) + 1 : ℕ) : ℝ))
    (w360284 : ((Fintype.card (w536022 κ m) + 1 : ℕ) : ℝ) ≤ 3 * Θ ^ 2) (he : sc.e ≤ (sc.T ^ 2)⁻¹)
    (hΛ : sc.G ^ 14 ≤ sc.ω.Λ) (w070453 : sc.T ≤ ϖ) (w235926 : (ϖ : ℝ) * sc.G ^ 2 ≤ R) (w751564 : (R : ℝ) ≤ sc.G ^ 4) :
    w.v090508 ((w966174 ϖ R fun v => w117314 (κ := κ) J v).Y B) (sc.G ^ 10) (sc.G ^ 10) (100 / sc.T) := by
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w743664 : sc.T ≤ sc.G := sc.w935568
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : 0 < sc.T := by linarith
  have w417284 : (1 : ℝ) ≤ sc.G := by linarith
  have w736210 : 0 < sc.G := by linarith
  have w688451 : 100 ≤ sc.G ^ 2 := by nlinarith
  have he₀ : 0 < (sc.T ^ 2)⁻¹ := by positivity
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨w213643, hS2, w775326, w099661, w441559, w667311⟩ := w169921 (K := ((m : ℝ≥0) : ℝ)) hΘ w074880 w743664 hN1 w360284
    (by simpa using hm1) (by simpa using w394628)
  have hK : (1 : ℝ≥0) ≤ (m : ℝ≥0) := by exact_mod_cast hm
  have hfin := w427459 (σ := w536022 κ m) (q := fun α => Q α.2) (fun α => J α.2)
    (fun α => (m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) (m : ℝ≥0) hK (fun α => tsub_le_self) he₀ he w213643 (w099661.trans hΛ)
  have hinf := w427459 (σ := w536022 κ m) (q := fun α => Q (Fin.rev α.2)) (fun α => J (Fin.rev α.2))
    (fun α => (m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) (m : ℝ≥0) hK (fun α => tsub_le_self) he₀ he w213643 (w099661.trans hΛ)
  set N₁ : ℝ := ((Fintype.card (w536022 κ m) + 1 : ℕ) : ℝ) with hN₁
  set K₁ : ℝ := ((m : ℝ≥0) : ℝ) with hK₁
  set w765278 : ℝ := 2 * (N₁ * (K₁ * sc.G + 2)) with w467552
  set w675108 : ℝ := N₁ * (K₁ * sc.G) + 2000 * N₁ * (N₁ * (K₁ * sc.G + 2)) *
    Real.log (2 * (N₁ * (K₁ * sc.G + 2)) / (K₁ * (sc.T ^ 2)⁻¹)) with w238492
  set op : ℝ := 20 * N₁ * (K₁ * (sc.T ^ 2)⁻¹) with w825371
  have w441161 : ∀ v : v617641, v477383.v542217 (w117314 (κ := κ) J v) w765278 w675108 op := by
    intro v
    cases v with
    | none => exact v477383.w272972 (w322240 w565681) hinf
    | some b => exact v477383.w272972 (w322240 (w958524 b)) hfin
  have hK0 : 0 ≤ K₁ := by positivity
  have w708019 : 0 ≤ w765278 := by positivity
  have w773883 : 0 ≤ w675108 := by positivity
  have w424072 : 0 ≤ op := by positivity
  have hz : ∀ i : Fin 3, v477383.v542217 (w889322.smul (w364621 (w071925 i)) (w117314 (κ := κ) J (w071925 i)))
      (4 * w765278) (4 * w675108) (4 * op) := by
    intro i X hX
    have h := w132731 (w441161 (w071925 i) X hX) (w364621 (w071925 i))
    have w351557 : ((w364621 (w071925 i) : ℝ≥0) : ℝ) ≤ 4 := by
      fin_cases i <;> simp [w364621, w071925] <;> norm_num
    exact w178017.v090508.mono w h (by gcongr) (by gcongr) (by gcongr)
  have w521307 : (1 : ℝ) ≤ ϖ := by linarith
  have w783453 : (1 : ℝ≥0) ≤ ϖ := by exact_mod_cast w521307
  have w845218 : (0 : ℝ) < ϖ := by linarith
  have w878216 : 4 * op ≤ 1 / sc.T := by
    have hx : 0 ≤ N₁ * (K₁ * (sc.T ^ 2)⁻¹) := by positivity
    have e1 : 4 * op = 80 * (N₁ * (K₁ * (sc.T ^ 2)⁻¹)) := by rw [w825371]; ring
    have e2 : 100 * Θ * N₁ * (K₁ * (sc.T ^ 2)⁻¹) = (100 * Θ) * (N₁ * (K₁ * (sc.T ^ 2)⁻¹)) := by ring
    have h3 : 80 * (N₁ * (K₁ * (sc.T ^ 2)⁻¹)) ≤ (100 * Θ) * (N₁ * (K₁ * (sc.T ^ 2)⁻¹)) :=
      mul_le_mul_of_nonneg_right (by linarith) hx
    linarith
  have w857782 : 1 / sc.T ≤ 1 := by rw [div_le_one w404670]; linarith
  have w912836 : (ϖ : ℝ) * (4 * w765278 + 4 * op) + 4 ≤ R := by
    have h1 : 4 * w765278 + 4 * op + 4 ≤ sc.G ^ 2 := by
      have : 4 * w765278 = 8 * (N₁ * (K₁ * sc.G + 2)) := by rw [w467552]; ring
      linarith
    have h2 : (ϖ : ℝ) * (4 * w765278 + 4 * op + 4) ≤ ϖ * sc.G ^ 2 := mul_le_mul_of_nonneg_left h1 w845218.le
    have e : (ϖ : ℝ) * (4 * w765278 + 4 * op + 4) = ϖ * (4 * w765278 + 4 * op) + 4 * ϖ := by ring
    linarith
  obtain ⟨w882505, hzI, w802131, w378312, -, w459568⟩ := v477383.w083436 (k := 3) (by norm_num) w999859 w783453
    (R₀ := R) (z := fun i => w889322.smul (w364621 (w071925 i)) (w117314 (κ := κ) J (w071925 i))) hz w912836 B hB
  have w167635 : v477383.w318935 (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by norm_num, fun v => by simp⟩
  have hA := w459568 (1, 0) w167635 B hB
  have w427030 := w132731 hA 3
  have hR1 : 1 ≤ R := by
    have : (1 : ℝ) ≤ R := le_trans (one_le_mul_of_one_le_of_one_le w521307 (by linarith)) w235926
    exact_mod_cast this
  have w423081 := hCf w882505 R hzI w802131 hR1
  have w300559 : ((3 : ℝ≥0) : ℝ) = 3 := by norm_num
  refine w178017.v090508.mono w w427030 ?_ ?_ ?_
  · have h1 : (R : ℝ) / ϖ ≤ R := div_le_self (by positivity) w521307
    have h2 : (5 : ℝ) / ϖ ≤ 5 := div_le_self (by norm_num) w521307
    have h4 : 100 * sc.G ^ 4 ≤ sc.G * sc.G ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h5 : sc.G ^ 5 ≤ sc.G ^ 10 := pow_le_pow_right₀ w417284 (by norm_num)
    have w574061 : sc.G ^ 5 = sc.G * sc.G ^ 4 := by ring
    have w911673 : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ w417284
    rw [w300559]
    linarith
  · have hsum : ∑ v, w.d.D (w882505 v) ≤ 3 * (ϖ * (4 * w675108)) := by
      rw [Fin.sum_univ_three]
      linarith [w378312 0, w378312 1, w378312 2]
    have w221876 : (0 : ℝ) ≤ R := by positivity
    have w043364 : w201609 * (R : ℝ) ^ 2 ≤ sc.G ^ 9 := by
      have w181890 : (R : ℝ) ^ 2 ≤ sc.G ^ 8 := by
        calc (R : ℝ) ^ 2 ≤ (sc.G ^ 4) ^ 2 := pow_le_pow_left₀ w221876 w751564 2
          _ = sc.G ^ 8 := by ring
      calc w201609 * (R : ℝ) ^ 2 ≤ sc.G * sc.G ^ 8 := mul_le_mul w860327 w181890 (by positivity) w736210.le
        _ = sc.G ^ 9 := by ring
    have e : ((3 : ℝ≥0) : ℝ) * (w.d.D ((v477383.w480057 w999859 w882505 R hzI).v565840.v892529
        ((((1, 0) : ℤ × ℤ).1 : ℚ), (((1, 0) : ℤ × ℤ).2 : ℚ))) / (((3 : ℕ) : ℝ) * ϖ)) =
        w.d.D ((v477383.w480057 w999859 w882505 R hzI).v565840.v892529
        ((((1, 0) : ℤ × ℤ).1 : ℚ), (((1, 0) : ℤ × ℤ).2 : ℚ))) / ϖ := by
      rw [w300559]
      push_cast
      field_simp
    rw [e, div_le_iff₀ w845218]
    have a1 : (ϖ : ℝ) * (4 * w675108) ≤ ϖ * (4 * sc.G ^ 8) := mul_le_mul_of_nonneg_left (by linarith) w845218.le
    have a2 : sc.G ^ 9 ≤ ϖ * sc.G ^ 9 := le_mul_of_one_le_left (by positivity) w521307
    have a3 : 12 * sc.G ^ 8 + sc.G ^ 9 ≤ sc.G ^ 10 := by
      have w747348 : 100 * sc.G ^ 8 ≤ sc.G * sc.G ^ 8 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have w583709 : 100 * sc.G ^ 9 ≤ sc.G * sc.G ^ 9 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have w089285 : sc.G ^ 9 = sc.G * sc.G ^ 8 := by ring
      have w931234 : sc.G ^ 10 = sc.G * sc.G ^ 9 := by ring
      have w462446 : 0 ≤ sc.G ^ 8 := by positivity
      linarith
    have w560602 : (ϖ : ℝ) * (12 * sc.G ^ 8 + sc.G ^ 9) ≤ ϖ * sc.G ^ 10 := mul_le_mul_of_nonneg_left a3 w845218.le
    have e2 : 3 * ((ϖ : ℝ) * (4 * sc.G ^ 8)) + ϖ * sc.G ^ 9 = ϖ * (12 * sc.G ^ 8 + sc.G ^ 9) := by ring
    have w694113 : sc.G ^ 10 * (ϖ : ℝ) = ϖ * sc.G ^ 10 := by ring
    linarith
  · have h1 : (10 : ℝ) / ϖ ≤ 10 / sc.T := div_le_div_of_nonneg_left (by norm_num) w404670 w070453
    have h2 : 3 * (1 / sc.T + 10 / sc.T) = 33 / sc.T := by ring
    have h3 : 33 / sc.T ≤ 100 / sc.T := div_le_div_of_nonneg_right (by norm_num) w404670.le
    rw [w300559]
    linarith

theorem w715412 : ∃ c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w579524 c sc g →
    ∀ Θ : ℝ, 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ κ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (ϖ : ℝ≥0) (R : ℕ), sc.T ≤ ϖ → (ϖ : ℝ) ≤ g.β * sc.T → (ϖ : ℝ) * sc.G ^ 2 ≤ R →
      (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], w518834 ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (J : ∀ i, w.w514595 sc (Q i) a) (B : w131897 → w231710 (κ := κ) Q), w369767 B →
      w.v090508 ((w966174 ϖ R fun v => w117314 (κ := κ) J v).Y B) (sc.G ^ 10) (sc.G ^ 10) (100 / sc.T) ∧
      w.v090508 ((w889322.smul ((5 * m : ℕ) : ℝ≥0)
        (w889322.v361912 fun α : w536022 κ m => (J α.2).tow223076.tow889322)).Y B) (sc.G ^ 10) (sc.G ^ 10) (100 / sc.T) := by
  obtain ⟨w201609, w868192, hCf⟩ := w272351
  refine ⟨40 + ⌈w201609⌉₊, ?_⟩
  intro w sc g w556666 Θ hΘ w671688 κ m hm w394628 w263410 ϖ R w070453 w263270 w235926 w751564 Q _ hQ w757490 a J B hB
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w074880 : Θ ^ 40 ≤ sc.T := (pow_le_pow_right₀ w650868 (by omega)).trans w671688
  have w743664 : sc.T ≤ sc.G := sc.w935568
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : 0 < sc.T := by linarith
  have w417284 : (1 : ℝ) ≤ sc.G := by linarith
  have w736210 : 0 < sc.G := by linarith
  have w852216 : Θ ≤ sc.G := by
    have : Θ ≤ Θ ^ 40 := le_self_pow₀ w650868 (by norm_num)
    linarith
  have w860327 : w201609 ≤ sc.G := by
    have h1 : w201609 ≤ ((40 + ⌈w201609⌉₊ : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil w201609]
    have h2 : ((40 + ⌈w201609⌉₊ : ℕ) : ℝ) ≤ (100 : ℝ) ^ (40 + ⌈w201609⌉₊) := by
      exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 100) : 40 + ⌈w201609⌉₊ < 100 ^ (40 + ⌈w201609⌉₊)).le
    have h3 : (100 : ℝ) ^ (40 + ⌈w201609⌉₊) ≤ Θ ^ (40 + ⌈w201609⌉₊) := pow_le_pow_left₀ (by norm_num) hΘ _
    linarith
  have he : sc.e ≤ (sc.T ^ 2)⁻¹ := by
    have h1 := w556666.w654594.1.1
    have h2 : sc.T ^ 2 ≤ sc.T ^ (40 + ⌈w201609⌉₊) := pow_le_pow_right₀ (by linarith) (by omega)
    exact h1.trans (inv_anti₀ (by positivity) h2)
  have he₀ : 0 < (sc.T ^ 2)⁻¹ := by positivity
  have hΛ : sc.G ^ 14 ≤ sc.ω.Λ := (pow_le_pow_right₀ w417284 (by omega)).trans w556666.w659948
  have hcard : ((Fintype.card (w536022 κ m) + 1 : ℕ) : ℝ) = κ * (m + 1) + 1 := by
    simp [w536022, Fintype.card_prod, Fintype.card_fin]
  have hN1 : (1 : ℝ) ≤ ((Fintype.card (w536022 κ m) + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_add_left 1 _
  have w360284 : ((Fintype.card (w536022 κ m) + 1 : ℕ) : ℝ) ≤ 3 * Θ ^ 2 := by
    rw [hcard]
    have w336326 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
    nlinarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have w674354 : ∀ α, w369767 (fun o => B o α) := w883580.w644756 (X := fun α o => B o α) hB
  exact ⟨w322953 J B hB (hCf w) w868192 w860327 hΘ w074880 hm w394628 hN1 w360284 he hΛ w070453 w235926 w751564,
    w879161 J B hB hΘ w074880 w394628 hN1 w360284 he hΛ⟩

end w920300.Filter.w658928
