module
public import P.M58629
public import P.M51577
public import P.M23720
public import P.M77814

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400

open w883580 w357961 w357961.w080701 w903466 w920300.w502244 w920300.v477383

theorem w348208 {s G T R₁ D₁ L : ℝ} {c₁ c : ℕ} (hs1 : 1 ≤ s) (hG : 100 ≤ G) (w857782 : 1 ≤ T)
    (w261501 : R₁ ≤ G ^ 7) (w731726 : D₁ = 10 ^ 6 * (((c₁ + 2 : ℕ) : ℝ) + 3) * G ^ 2) (w694410 : 0 ≤ R₁)
    (hc : 100 * (c₁ + 15) ≤ c) (hΛ : (s * G * T) ^ c ≤ L) : (s * (R₁ + D₁ + 1) * T) ^ 100 ≤ L := by
  have w417284 : (1 : ℝ) ≤ G := by linarith
  obtain ⟨Y, w474468⟩ : ∃ Y : ℝ, Y = s * G * T := ⟨_, rfl⟩
  rw [← w474468] at hΛ
  have hsG : G ≤ s * G := le_mul_of_one_le_left (by positivity) hs1
  have w333214 : s * G ≤ s * G * T := le_mul_of_one_le_right (by positivity) w857782
  have w722820 : (100 : ℝ) ≤ Y := by rw [w474468]; linarith
  have w597482 : (1 : ℝ) ≤ Y := by linarith
  obtain ⟨M, w727508⟩ : ∃ M : ℝ, M = 10 ^ 6 * (((c₁ + 2 : ℕ) : ℝ) + 3) + 2 := ⟨_, rfl⟩
  have w826130 : G ^ 2 ≤ G ^ 7 := pow_le_pow_right₀ w417284 (by norm_num)
  have w755086 : (1 : ℝ) ≤ G ^ 7 := one_le_pow₀ w417284
  have hc0 : (0 : ℝ) ≤ ((c₁ + 2 : ℕ) : ℝ) + 3 := by positivity
  have w646646 : 0 ≤ M := by rw [w727508]; positivity
  have h1 : R₁ + D₁ + 1 ≤ M * G ^ 7 := by
    have hD : D₁ ≤ 10 ^ 6 * (((c₁ + 2 : ℕ) : ℝ) + 3) * G ^ 7 := by
      rw [w731726]; gcongr
    have e1 : M * G ^ 7 = 10 ^ 6 * (((c₁ + 2 : ℕ) : ℝ) + 3) * G ^ 7 + 2 * G ^ 7 := by rw [w727508]; ring
    rw [e1]; linarith
  have w718974 : s ≤ s ^ 7 := le_self_pow₀ hs1 (by norm_num)
  have w122025 : T ≤ T ^ 7 := le_self_pow₀ w857782 (by norm_num)
  have h2 : s * (R₁ + D₁ + 1) * T ≤ M * Y ^ 7 := by
    have e1 : Y ^ 7 = s ^ 7 * G ^ 7 * T ^ 7 := by rw [w474468]; ring
    rw [e1]
    have hs0 : 0 ≤ s := by linarith
    have w404670 : 0 ≤ T := by linarith
    calc s * (R₁ + D₁ + 1) * T ≤ s * (M * G ^ 7) * T := by gcongr
      _ = M * (s * G ^ 7 * T) := by ring
      _ ≤ M * (s ^ 7 * G ^ 7 * T ^ 7) := by gcongr
  have h3 : M ≤ Y ^ (c₁ + 8) := by
    have hb := one_add_mul_le_pow (a := (99 : ℝ)) (by norm_num) (c₁ + 5)
    have e2 : (1 + 99 : ℝ) = 100 := by norm_num
    rw [e2] at hb
    have w715732 : (100 : ℝ) ^ (c₁ + 8) = 100 ^ 3 * 100 ^ (c₁ + 5) := by ring
    have w200670 : (100 : ℝ) ^ (c₁ + 8) ≤ Y ^ (c₁ + 8) := pow_le_pow_left₀ (by norm_num) w722820 _
    have h4 : M ≤ (100 : ℝ) ^ (c₁ + 8) := by
      rw [w715732, w727508]; push_cast at hb ⊢; linarith
    linarith
  have w966046 : 0 ≤ s * (R₁ + D₁ + 1) * T := by
    have : 0 ≤ D₁ := by rw [w731726]; positivity
    have hs0 : 0 ≤ s := by linarith
    have w404670 : 0 ≤ T := by linarith
    positivity
  have h4 : s * (R₁ + D₁ + 1) * T ≤ Y ^ (c₁ + 15) := by
    have w180309 : (0 : ℝ) ≤ Y ^ 7 := by positivity
    calc s * (R₁ + D₁ + 1) * T ≤ M * Y ^ 7 := h2
      _ ≤ Y ^ (c₁ + 8) * Y ^ 7 := by gcongr
      _ = Y ^ (c₁ + 15) := by rw [← pow_add]
  calc (s * (R₁ + D₁ + 1) * T) ^ 100 ≤ (Y ^ (c₁ + 15)) ^ 100 := by gcongr
    _ = Y ^ (100 * (c₁ + 15)) := by rw [← pow_mul, mul_comm]
    _ ≤ Y ^ c := pow_le_pow_right₀ w597482 hc
    _ ≤ L := hΛ

open Classical in
theorem v841068 (c₁ : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    {w : w883580.w178017} {sc : w816080} (e : w561867 Unit Empty σ) {Q : σ → ℕ}
    [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.w514595 sc (Q α) (st α))
    {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν), 3 ≤ k → (k : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) →
    ∀ {H : ℝ}, 1 ≤ H → (∀ v, (|ν v| : ℝ) ≤ H) → Real.log H ≤ sc.T ^ (1 / 100 : ℝ) →
    H * sc.T ^ c * Q (e.lo ()) ≤ Q (e.up ()) →
    ∀ σ' : ℝ≥0, 1 ≤ σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ s : ℤ, w318935 ν (s, 1) → (|s| : ℝ) ≤ H → sc.e ≤ (sc.T ^ c)⁻¹ →
    ∀ B : w131897 → Box Q, w369767 B →
      sc.ω.w953472 (1 / 8) (fun P =>
        ∀ E : σ → w131897 → ZMod ((P : ℕ) ^ sc.n), w098394 sc.τ E (fun α => w136914 fun o => B o α) →
          (Function.Injective fun v => ((ν v : ℤ) : w637941 P)) → (∀ v, (((s - ν v : ℤ)) : w637941 P) ≠ 0) →
          ∀ z : OnePoint (w637941 P) → (w.A.res P).M.F,
            (∀ v, z (((ν v : ℤ) : w637941 P) : OnePoint (w637941 P)) =
              σ' • (w.v439092 P sc.n (st (e.up ())) (fun ω => E (e.up ()) ω +
                  ((ν v : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E (e.lo ()) ω) ⊞₂
                w.v439092 P sc.n (st (e.lo ())) (E (e.lo ())))) →
            dist (w.A.w420401 P ((w482450 hν (s, 1) σ' R fun v =>
                w479061 e (fun α => (J α).tow223076.tow889322) (ν v)).Y B))
              (((k : ℝ≥0) * σ')⁻¹ • w926984 (P : ℕ)
                (Finset.univ.image fun v => (((ν v : ℤ) : w637941 P) : OnePoint (w637941 P))) z
                (((s : ℤ) : w637941 P) : OnePoint (w637941 P))) ≤
              (sc.T ^ c₁)⁻¹ + 20 / σ') := by
  classical
  obtain ⟨w929975, hA⟩ := w101317.w371930 (c₁ + 2)
  refine ⟨max w929975 (100 * (c₁ + 30)), ?_⟩
  intro c hc σ _ _ w sc e Q _ st J k ν hν w809222 w602379 H hH w198784 w700731 hQ σ' hσ' hΛ R hR1 w043364 s hs w944985 he B hB
  have w970366 : w929975 ≤ c := le_trans (le_max_left _ _) hc
  have w877290 : 100 * (c₁ + 30) ≤ c := le_trans (le_max_right _ _) hc
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w743664 : sc.T ≤ sc.G := sc.w935568
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w417284 : (1 : ℝ) ≤ sc.G := by linarith
  have hs1 : (1 : ℝ) ≤ (σ' : ℝ) := by exact_mod_cast hσ'
  have hs0 : (0 : ℝ) < (σ' : ℝ) := by linarith
  have w351038 : sc.T ^ (1 / 100 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 100 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = sc.T := Real.rpow_one _
  set o : ℝ := (sc.T ^ (c₁ + 2))⁻¹ with w832495
  have w944431 : (10000 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  have w807425 : sc.T ^ 2 ≤ sc.T ^ (c₁ + 2) := pow_le_pow_right₀ w857782 (by omega)
  have w706041 : (1 : ℝ) ≤ sc.T ^ c₁ := one_le_pow₀ w857782
  have w116903 : 0 ≤ o := by positivity
  have w050605 : o ≤ (sc.T ^ 2)⁻¹ := inv_anti₀ (by positivity) w807425
  have w088816 : (sc.T ^ 2)⁻¹ ≤ 1 / 10000 := by rw [one_div]; exact inv_anti₀ (by norm_num) w944431
  have w122121 : o ≤ 1 := by linarith
  have w190211 : 4 * o ≤ (sc.T ^ c₁)⁻¹ := by
    have h1 : o = (sc.T ^ c₁)⁻¹ * (sc.T ^ 2)⁻¹ := by rw [w832495, pow_add, mul_inv]
    have h2 : 0 ≤ (sc.T ^ c₁)⁻¹ := by positivity
    rw [h1]; nlinarith
  have hA' := fun v => hA c w970366 e J (u := ν v) hH (w198784 v) hQ he B hB
  set R₁ : ℝ := ((R : ℝ) - 4) / σ' - o with w544677
  set D₁ : ℝ := 10 ^ 6 * (((c₁ + 2 : ℕ) : ℝ) + 3) * sc.G ^ 2 with w799306
  have w054873 : (σ' : ℝ) * (R₁ + o) = R - 4 := by
    rw [show R₁ + o = ((R : ℝ) - 4) / σ' by rw [w544677]; ring]; field_simp
  have w394784 : sc.G ≤ sc.G ^ 4 := le_self_pow₀ w417284 (by norm_num)
  have w534712 : sc.G ^ 5 = sc.G * sc.G ^ 4 := by ring
  have w804568 : sc.G ^ 5 - 2 ≤ ((R : ℝ) - 4) / σ' := by
    rw [le_div_iff₀ hs0]; nlinarith
  have w888150 : 2 * sc.G + 1 ≤ R₁ := by
    have : 100 * sc.G ≤ sc.G ^ 5 := by nlinarith
    rw [w544677]; nlinarith
  have w775914 : 1 ≤ R₁ := by linarith
  have w831166 : 0 ≤ D₁ := by positivity
  have w840424 : (0 : ℝ) ≤ (R : ℝ) - 4 := by
    have hsG : sc.G ^ 5 ≤ (σ' : ℝ) * sc.G ^ 5 := le_mul_of_one_le_left (by positivity) hs1
    have h5 : sc.G ≤ sc.G ^ 5 := le_self_pow₀ w417284 (by norm_num)
    linarith
  have w261501 : R₁ ≤ sc.G ^ 7 := by
    have : ((R : ℝ) - 4) / σ' ≤ (R : ℝ) - 4 := div_le_self w840424 hs1
    rw [w544677]; linarith
  have w752295 : (k : ℝ) ≤ sc.T := w602379.trans w351038
  have w842426 : Real.log H ≤ sc.T := w700731.trans w351038
  have w421737 : (σ' : ℝ) * (R₁ + o) + 4 ≤ R := by linarith
  have w558889 : (R : ℝ) ≤ σ' * (R₁ + o) + 5 := by linarith
  have w694410 : 0 ≤ R₁ := by linarith
  obtain ⟨r, -, hr1, w367731⟩ := w920300.w502244.w658928.w244561 (w := w) (sc := sc) (Γ := Box Q)
    (by omega : 0 < k) w752295 hν hH w198784 w842426 hs ⟨by simpa using w944985, by simpa using hH⟩ hσ' w775914 w831166 w116903 w122121
    w421737 w558889 (w348208 hs1 (hT.trans w743664) w857782 w261501 w799306 w694410 (by omega) hΛ) (fun v => w479061 e (fun α => (J α).tow223076.tow889322) (ν v)) B hB
    (fun v => (hA' v).1 R₁ D₁ w888150 (by rw [w799306]))
  have hM := sc.ω.w600634 Finset.univ (fun _ => o) _ (fun v _ => (hA' v).2)
  refine v052466.w953472.mono sc.ω (v052466.w953472.v873474 sc.ω w367731 hM) ?_ ?_
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have w770581 : (k : ℝ) * o ≤ 1 / 100 := by
      have h1 : (k : ℝ) * o ≤ sc.T * (sc.T ^ 2)⁻¹ := by
        have : (0 : ℝ) ≤ k := by positivity
        calc (k : ℝ) * o ≤ sc.T * o := by gcongr
          _ ≤ sc.T * (sc.T ^ 2)⁻¹ := by gcongr
      have h2 : sc.T * (sc.T ^ 2)⁻¹ = sc.T⁻¹ := by
        field_simp
      have h3 : sc.T⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) hT
      linarith
    have w952356 : 1 / sc.T ≤ 1 / 100 := by
      rw [one_div, one_div]; exact inv_anti₀ (by norm_num) hT
    linarith
  · intro P _ hP E hE hinj w109850 z hz
    obtain ⟨hP1, hP2⟩ := hP
    have hsn : ∀ v, ((s : ℤ) : w637941 P) ≠ ((ν v : ℤ) : w637941 P) := by
      intro v h
      apply w109850 v
      push_cast
      rw [h, sub_self]
    have w137697 := hP1 hinj ((s : ℤ) : w637941 P) hsn (by simp) _ z hz
    have w573381 : ∀ v, dist (w.A.w420401 P ((w479061 e (fun α => (J α).tow223076.tow889322) (ν v)).Y B))
          (w.v439092 P sc.n (st (e.up ())) (fun ω => E (e.up ()) ω + ((ν v : ℤ) : ZMod ((P : ℕ) ^ sc.n)) *
            E (e.lo ()) ω) ⊞₂ w.v439092 P sc.n (st (e.lo ())) (E (e.lo ()))) +
          |(w.v439092 P sc.n (st (e.up ())) (fun ω => E (e.up ()) ω + ((ν v : ℤ) : ZMod ((P : ℕ) ^ sc.n)) *
            E (e.lo ()) ω) ⊞₂ w.v439092 P sc.n (st (e.lo ())) (E (e.lo ()))).v463997| ≤ 2 * o := by
      intro v
      obtain ⟨h1, h2⟩ := hP2 v (Finset.mem_univ _) E hE
      linarith
    have w532320 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have w130404 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => w573381 v
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at w130404
    have w886307 := div_le_div_of_nonneg_right w130404 w532320.le
    rw [mul_div_cancel_left₀ _ w532320.ne'] at w886307
    have hlip : dist (w.A.w420401 P ((w482450 hν (s, 1) σ' R fun v =>
        w479061 e (fun α => (J α).tow223076.tow889322) (ν v)).Y B)) (w.A.w420401 P r) ≤ o + 10 / σ' := by
      have := (v746865.w586893 P).dist_le_mul ((w482450 hν (s, 1) σ' R fun v =>
        w479061 e (fun α => (J α).tow223076.tow889322) (ν v)).Y B) r
      rw [NNReal.coe_one, one_mul] at this
      exact this.trans ((dist_comm _ _).le.trans hr1)
    calc _ ≤ _ := dist_triangle _ (w.A.w420401 P r) _
      _ ≤ (o + 10 / σ') + ((2 * o) + o + 10 / σ') := by gcongr; exact w137697.trans (by gcongr)
      _ ≤ (sc.T ^ c₁)⁻¹ + 20 / σ' := by
        have : (20 : ℝ) / σ' = 10 / σ' + 10 / σ' := by ring
        linarith

end w920300.v307400
