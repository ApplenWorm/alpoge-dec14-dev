module
public import P.M67128
public import P.M51302
public import P.M41516
public import P.M76334
public import P.M72055
public import P.M88122
public import P.M03228

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

variable {A : v746865} {d : v622112 A}

set_option maxHeartbeats 800000 in
open Classical in
theorem w731877 (hA : d.w339979 2000) (ω : v052466) {S δ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) (w858857 : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (w557112 : ∀ v, (w858857 v).det = 1)
    (hap : Pairwise fun v w => w858857 v 0 0 * w858857 w 0 1 - w858857 v 0 1 * w858857 w 0 0 ≠ 0) {Hn : ℕ} (w691000 : 1 ≤ Hn)
    (hH : ∀ v, v232916 (w858857 v) ≤ Hn) (w463900 : Real.log Hn ≤ S) (hoff : ∀ v, w858857 v 0 1 ≠ 0)
    {u : A.M.F} (w338389 : A.w152852 u) {w281968 : ℝ} (hu : w032032 u w281968) {t ρ₀ : ℝ} (ht : 1 ≤ t) (w150613 : 1 ≤ ρ₀)
    {y : Fin k → A.M.F} {R : ℝ} {B : Fin k → ℝ} (hy : ∀ v, IsRat d (y v) R (B v))
    (w667996 : ∀ v a, u.step (a / t + ρ₀) ≤ (y v).step a ∧ (y v).step a ≤ u.step (a / t - ρ₀))
    (hρ : (k : ℝ) * (R + 3) ≤ S) (hB : ∑ v, B v ≤ S) (hΛ : S ^ 20 ≤ ω.Λ) :
    ∃ w, IsRat d w (k * (R + 3) + 2 * k)
        (∑ v, B v + 240 * (k * t * (ρ₀ + 1)) ^ 2 * Real.log (2 * Hn) +
          80 * (k * t) * (w281968 + 8 * (ρ₀ + 1)) * Real.log (48 * (k * t) * (ρ₀ + 1))) ∧
      ω.w953472 δ fun P => ∀ nd : Fin k → OnePoint (w637941 P), Function.Injective nd →
        (∀ v, w377981 (w858857 v) (w904492.v749107 (nd v)) = 0) → ∀ s : OnePoint (w637941 P), s ∉ Set.range nd →
        (w904492.v749107 s).1 = 0 → ∀ z : OnePoint (w637941 P) → (A.res P).M.F,
          dist (A.w420401 P w) (w926984 (P : ℕ) (Finset.univ.image nd) z s) ≤
            ∑ v, dist (A.w420401 P (y v)) (z (nd v)) + 2 * k + δ + |∑ v, (z (nd v)).v463997| := by
  have w532320 : (0 : ℝ) < k := by exact_mod_cast hk
  have w221876 : 0 ≤ R := w368653.w260403 (w280452 A) (hy ⟨0, hk⟩).range
  have w807124 : 0 ≤ w281968 := w368653.w260403 (w280452 A) hu
  have hS0 : 0 < S := by linarith
  have w522544 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  set R' : ℕ := ⌈R⌉₊ + 2 with w670018
  have w461024 : R + 2 * 1 ≤ (R' : ℝ) := by
    have := Nat.le_ceil R
    rw [w670018]
    push_cast
    linarith
  have w518390 : (R' : ℝ) ≤ R + 3 := by
    have := Nat.ceil_lt_add_one w221876
    rw [w670018]
    push_cast
    linarith
  choose z w802131 w988301 w201816 w937726 w305968 w397141 using
    fun v => w196591 hA (hy v) one_pos w461024
  simp only [mul_one] at w937726 w305968 w397141
  unfold w038385 at w397141
  have hzint : ∀ v, w904492.w327685 (z v) R' := fun v => w368653.w956802 (w988301 v)
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  set nd : Fin k → OnePoint ℚ := fun v => w368653.w628546 (w858857 v) with w407864
  have hnd : ∀ v, w377981 (w858857 v) (w904492.v749107 (nd v)) = 0 := fun v => w368653.w559758 (w858857 v)
  have w727000 : Function.Injective nd := w368653.w229613 hap
  set Z : OnePoint ℚ → A.M.F := fun s => z (Function.invFun nd s) with w508491
  have w512847 : ∀ v, Z (nd v) = z v := fun v => by simp only [w508491, Function.leftInverse_invFun w727000 v]
  set s₀ : OnePoint ℚ := ((0 : ℚ) : OnePoint ℚ) with w899425
  have w897110 : w904492.v749107 s₀ = (0, 1) := rfl
  have w762180 : ∀ v, w858857 v 0 0 * (0, 1).1 + w858857 v 0 1 * (0, 1).2 ≠ 0 := fun v => by simpa using hoff v
  obtain ⟨w549770, w346488, w192890, w336717, w182489, w521841, w753979⟩ :=
    w372811 (p := (0, 1)) hA w858857 w557112 hap hH (by simp [isCoprime_zero_left]) w762180 nd hnd Z
      (fun v => by rw [w512847]; exact w802131 v) (fun v => by rw [w512847]; exact hzint v) s₀ (by simp [w897110])
  set F := w029595 nd Z R' s₀ with w517647
  let E : A.w494126 k :=
    { g := fun v => w837720 ℚ (w858857 v)
      det := fun v => by
        have h := w557112 v
        rw [Matrix.det_fin_two] at h
        rw [Matrix.det_fin_two]
        change ((w858857 v 0 0 : ℚ) * w858857 v 1 1 - w858857 v 0 1 * w858857 v 1 0) ≠ 0
        exact_mod_cast h.symm ▸ one_ne_zero
      w560302 := fun v w hvw => by
        change ((w858857 v 0 0 : ℚ) * w858857 w 0 1) ≠ w858857 v 0 1 * w858857 w 0 0
        intro e
        exact hap hvw (by exact_mod_cast sub_eq_zero.2 e)
      z := z
      R := fun _ => R'
      int := hzint
      w858857 := w858857
      cast := fun _ => rfl
      one := w557112
      fin := w802131
      H := Hn
      bound := hH }
  have w479898 : E.w932892 (0, 1) := by
    refine ⟨by simp, fun v => ?_⟩
    change (w858857 v 0 0 : ℚ) * 0 + (w858857 v 0 1 : ℚ) * 1 ≠ 0
    simpa using hoff v
  have hFE : F = E.v892529 (0, 1) := by
    rw [w517647]
    unfold w029595
    rw [w009761 E.tov999155 _ Z R' nd (fun x => by simp) (fun v => hnd v) (fun v => (w512847 v).symm)
      (fun v => le_rfl) s₀, w897110]
    exact E.tov999155.w775319 w479898
  set t' : ℝ≥0 := ⟨t, by linarith⟩ with w536805
  have w832694 : (t' : ℝ) = t := rfl
  have w758230 : t' ≠ 0 := by
    intro h
    have := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
    simp only [w832694, NNReal.coe_zero] at this
    linarith
  have w846707 : 0 < t := by linarith
  set w595871 : ℕ := ⌈t * ρ₀⌉₊ + 2 with w411379
  have w073853 : t * ρ₀ + 2 ≤ (w595871 : ℝ) := by
    have := Nat.le_ceil (t * ρ₀)
    rw [w411379]
    push_cast
    linarith
  have w071451 : (w595871 : ℝ) ≤ 2 * t * (ρ₀ + 1) := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ t * ρ₀)
    rw [w411379]
    push_cast
    have := one_le_mul_of_one_le_of_one_le ht w150613
    linarith
  have w424931 : ∀ a, (t' • u).step a = u.step (a / t) := fun a => w560912.w927538 w758230 u a
  have hlo : ∀ v a, ((t' • u).v933416 (-(w595871 : ℝ))).step a ≤ (E.z v).step a := by
    intro v a
    rw [w560912.w328518, w424931]
    refine le_trans (u.anti ?_) (le_trans (w667996 v (a + 2)).1 ((w397141 v) a).1)
    have e : (a + 2) / t + ρ₀ = (a + 2 + t * ρ₀) / t := by field_simp
    rw [e, sub_neg_eq_add]
    exact div_le_div_of_nonneg_right (by linarith) w846707.le
  have hhi : ∀ v a, (E.z v).step a ≤ ((t' • u).v933416 (w595871 : ℝ)).step a := by
    intro v a
    rw [w560912.w328518, w424931]
    refine le_trans ((w397141 v) a).2 (le_trans (w667996 v (a - 2)).2 (u.anti ?_))
    have e : (a - 2) / t - ρ₀ = (a - 2 - t * ρ₀) / t := by field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) w846707.le
  have w040236 := w463483 d hk E w479898 (u := t' • u) (R := t * w281968) (ρ := w595871) (by rw [w411379]; omega)
    (w338389.smul t') (hu.smul t') hlo hhi
  have w220145 : (1 : ℝ) ≤ Hn := by exact_mod_cast w691000
  have w148851 : (1 : ℝ) ≤ w595871 := by linarith [mul_pos w846707 (by linarith : (0 : ℝ) < ρ₀)]
  have hDF : d.D F ≤ ∑ v, B v + 240 * (k * t * (ρ₀ + 1)) ^ 2 * Real.log (2 * Hn) +
      80 * (k * t) * (w281968 + 8 * (ρ₀ + 1)) * Real.log (48 * (k * t) * (ρ₀ + 1)) := by
    rw [hFE]
    refine w040236.trans ?_
    have h1 : ∑ v, d.D (E.z v) ≤ ∑ v, B v := Finset.sum_le_sum fun v _ => w201816 v
    have w615223 : (k : ℝ) * w595871 ≤ 2 * (k * t * (ρ₀ + 1)) :=
      calc (k : ℝ) * w595871 ≤ k * (2 * t * (ρ₀ + 1)) := mul_le_mul_of_nonneg_left w071451 w532320.le
        _ = 2 * (k * t * (ρ₀ + 1)) := by ring
    have hL : 0 ≤ Real.log (2 * (Hn : ℝ)) := Real.log_nonneg (by linarith)
    have h2 : 60 * ((k : ℝ) * w595871) ^ 2 * Real.log (2 * (E.H : ℝ)) ≤
        240 * (k * t * (ρ₀ + 1)) ^ 2 * Real.log (2 * Hn) := by
      change 60 * ((k : ℝ) * w595871) ^ 2 * Real.log (2 * (Hn : ℝ)) ≤ _
      have hsq : ((k : ℝ) * w595871) ^ 2 ≤ 4 * (k * t * (ρ₀ + 1)) ^ 2 := by
        have h0 : 0 ≤ (k : ℝ) * w595871 := by positivity
        calc ((k : ℝ) * w595871) ^ 2 ≤ (2 * (k * t * (ρ₀ + 1))) ^ 2 := pow_le_pow_left₀ h0 w615223 2
          _ = 4 * (k * t * (ρ₀ + 1)) ^ 2 := by ring
      have := mul_le_mul_of_nonneg_right hsq hL
      linarith
    have h3 : 80 * (k : ℝ) * (t * w281968 + 4 * w595871) * Real.log (24 * k * w595871) ≤
        80 * (k * t) * (w281968 + 8 * (ρ₀ + 1)) * Real.log (48 * (k * t) * (ρ₀ + 1)) := by
      have hpos : (0 : ℝ) < 24 * k * w595871 := by positivity
      have w502370 : Real.log (24 * k * w595871) ≤ Real.log (48 * (k * t) * (ρ₀ + 1)) :=
        Real.log_le_log hpos (by linarith)
      have w823810 : 0 ≤ Real.log (24 * k * w595871) := Real.log_nonneg (by
        have := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hk : (1 : ℝ) ≤ k) w148851
        linarith)
      have ha : 0 ≤ (k : ℝ) * (t * w281968 + 4 * w595871) := by positivity
      have hb : (k : ℝ) * (t * w281968 + 4 * w595871) ≤ k * t * (w281968 + 8 * (ρ₀ + 1)) := by linarith
      calc 80 * (k : ℝ) * (t * w281968 + 4 * w595871) * Real.log (24 * k * w595871)
          = 80 * ((k : ℝ) * (t * w281968 + 4 * w595871)) * Real.log (24 * k * w595871) := by ring
        _ ≤ 80 * (k * t * (w281968 + 8 * (ρ₀ + 1))) * Real.log (48 * (k * t) * (ρ₀ + 1)) := by
          apply mul_le_mul (by linarith) w502370 w823810 (by positivity)
        _ = 80 * (k * t) * (w281968 + 8 * (ρ₀ + 1)) * Real.log (48 * (k * t) * (ρ₀ + 1)) := by ring
    linarith
  have w460637 : |F.v463997| ≤ 2 * k := by
    rw [w192890]
    calc |∑ v, (Z (nd v)).v463997| ≤ ∑ v, |(Z (nd v)).v463997| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v : Fin k, (2 : ℝ) := Finset.sum_le_sum fun v _ => by rw [w512847]; exact w305968 v
      _ = 2 * k := by simp [mul_comm]
  have hmono : ∀ {x : A.M.F} {r r' : ℝ}, w032032 x r → r ≤ r' → w032032 x r' := fun {x r r'} h hr =>
    ⟨top_unique (by rw [← h.1]; exact x.anti (by linarith)), fun a ha => h.2 a (by linarith)⟩
  have w942730 : (k : ℝ) * R' ≤ k * (R + 3) := mul_le_mul_of_nonneg_left w518390 w532320.le
  refine ⟨F.w219048, ⟨w549770.v933416 _, w560912.w432460 (w280452 A) F, ?_, ?_⟩, ?_⟩
  · refine hmono (w346488.v933416 (-F.v463997)) ?_
    rw [abs_neg]
    linarith
  · have hc : d.D F.w219048 = d.D F := by simpa [w560912.w219048] using d.w179796 1 (-F.v463997) F
    rw [hc]
    exact hDF
  set w140197 := (Finset.univ : Finset (Fin k × Fin k)).filter (fun w285451 => w285451.1 ≠ w285451.2) with w218117
  set cr : Fin k × Fin k → ℤ := fun w285451 => w858857 w285451.1 0 0 * w858857 w285451.2 0 1 - w858857 w285451.1 0 1 * w858857 w285451.2 0 0 with w652731
  have hm1 := v052466.w600634 ω w140197 (fun w285451 => Real.log |(cr w285451 : ℝ)| / ω.Λ)
    (fun w285451 P => ¬ ((P : ℕ) : ℤ) ∣ cr w285451)
    fun w285451 hvw => w368653.w197660 ω (hap (Finset.mem_filter.1 hvw).2)
  have w304552 := v052466.w600634 ω Finset.univ (fun v => Real.log |(w858857 v 0 1 : ℝ)| / ω.Λ)
    (fun v P => ¬ ((P : ℕ) : ℤ) ∣ w858857 v 0 1) fun v _ => w368653.w197660 ω (hoff v)
  have w513716 : (0 : ℝ) < R' := by linarith
  set K := δ ^ 2 / (4 * k * R') with w423438
  have hK : 0 < K := by positivity
  have w078760 := v052466.w965994 ω w336717 w182489 hK (w521841 ω.S)
  have hm := v052466.w953472.v873474 ω (v052466.w953472.v873474 ω hm1 w304552) w078760
  refine v052466.w953472.mono ω hm ?_ ?_
  · have w302204 : (k : ℝ) ≤ S := by nlinarith [mul_nonneg w532320.le w221876]
    have w107921 : (k : ℝ) * R' ≤ S := by linarith
    have hS1 : (1 : ℝ) ≤ S := by linarith
    have w595263 : S ^ 2 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
    have w912697 : S ^ 3 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
    have e1 : ∑ w285451 ∈ w140197, Real.log |(cr w285451 : ℝ)| / ω.Λ ≤ δ / 3 := by
      rw [← Finset.sum_div]
      apply w368653.w921558 hS hδ hΛ
      have hcard : (w140197.card : ℝ) ≤ S ^ 2 := by
        have h1 : w140197.card ≤ k * k := (Finset.card_filter_le _ _).trans (by simp)
        have h2 : (w140197.card : ℝ) ≤ k * k := by exact_mod_cast h1
        nlinarith
      calc ∑ w285451 ∈ w140197, Real.log |(cr w285451 : ℝ)| ≤ ∑ w285451 ∈ w140197, (1 + 2 * S) :=
            Finset.sum_le_sum fun w285451 hvw =>
              (w368653.w618930 w691000 (hH _) (hH _) (hap (Finset.mem_filter.1 hvw).2)).trans
                (by linarith)
        _ = w140197.card * (1 + 2 * S) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ S ^ 2 * (1 + 2 * S) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = S ^ 2 + 2 * S ^ 3 := by ring
        _ ≤ 10 ^ 5 * S ^ 7 := by linarith
    have e2 : ∑ v, Real.log |(w858857 v 0 1 : ℝ)| / ω.Λ ≤ δ / 3 := by
      rw [← Finset.sum_div]
      apply w368653.w921558 hS hδ hΛ
      calc ∑ v, Real.log |(w858857 v 0 1 : ℝ)| ≤ ∑ _v : Fin k, S :=
            Finset.sum_le_sum fun v _ => (w368653.w210682 (hH v) (hoff v)).trans w463900
        _ = k * S := by simp
        _ ≤ S * S := mul_le_mul_of_nonneg_right w302204 hS0.le
        _ = S ^ 2 := by ring
        _ ≤ 10 ^ 5 * S ^ 7 := by linarith [pow_pos hS0 7]
    have hD : ∑ v, d.D (Z (nd v)) ≤ S := by
      simp only [w512847]
      exact (Finset.sum_le_sum fun v _ => w201816 v).trans hB
    have w779834 : (0 : ℝ) < k * R' := mul_pos w532320 w513716
    have w262360 : 0 ≤ Real.log (2 * Hn * k * R') := by
      apply Real.log_nonneg
      have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have h2 : (1 : ℝ) ≤ R' := by linarith
      have := one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by linarith : (1 : ℝ) ≤ 2 * Hn) h1) h2
      linarith
    have hL : Real.log (2 * Hn * k * R') ≤ 2 * S + 1 := by
      rw [show (2 : ℝ) * Hn * k * R' = (2 * Hn) * (k * R') by ring,
        Real.log_mul (by positivity) w779834.ne', Real.log_mul (by norm_num) (by positivity)]
      have := Real.log_le_sub_one_of_pos w779834
      linarith [Real.log_two_lt_d9]
    have hX : ∑ v, d.D (Z (nd v)) + 2000 * ((k : ℝ) * R') ^ 2 * Real.log (2 * Hn * k * R') ≤
        5000 * S ^ 3 := by
      have hsq : ((k : ℝ) * R') ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ w779834.le w107921 2
      have h1 : ((k : ℝ) * R') ^ 2 * Real.log (2 * Hn * k * R') ≤ S ^ 2 * (2 * S + 1) :=
        mul_le_mul hsq hL w262360 (by positivity)
      have hS2 : 100 * S ^ 2 ≤ S ^ 3 := by
        calc 100 * S ^ 2 ≤ S * S ^ 2 := mul_le_mul_of_nonneg_right hS (sq_nonneg S)
          _ = S ^ 3 := by ring
      have w430054 : 100 * S ≤ S ^ 2 := by
        calc 100 * S ≤ S * S := mul_le_mul_of_nonneg_right hS hS0.le
          _ = S ^ 2 := by ring
      linarith
    have w694113 := w368653.w287696 hS hδ hΛ w779834 w107921 hX
    linarith
  · rintro P - ⟨⟨hP1, hP2⟩, w169846⟩ w258507 hinj w908846 s hs hs1 w476996
    have w146387 : Pairwise fun v w => ¬ ((P : ℕ) : ℤ) ∣ w858857 v 0 0 * w858857 w 0 1 - w858857 v 0 1 * w858857 w 0 0 :=
      fun v w hvw => hP1 (v, w) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hvw⟩)
    have w376242 : ∀ v, ¬ ((P : ℕ) : ℤ) ∣ w858857 v 0 0 * (0, 1).1 + w858857 v 0 1 * (0, 1).2 := fun v => by
      simpa using hP2 v (Finset.mem_univ v)
    set w855427 : OnePoint (w637941 P) → (A.res P).M.F := fun x => A.w420401 P (z (Function.invFun w258507 x))
      with w905584
    have w489167 : ∀ v, w855427 (w258507 v) = A.w420401 P (Z (nd v)) := fun v => by
      simp only [w905584, Function.leftInverse_invFun hinj v, w512847]
    have w359813 := w753979 P w146387 w376242 w258507 w908846 w855427 w489167 s (by simp [hs1])
    have hint : w926984 (P : ℕ) (Finset.univ.image w258507) w855427 s = w029595 w258507 w855427 R' s := by
      unfold w029595
      refine w248261 (P : ℕ) _ w855427 s fun x hx => ?_
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
      rw [w489167, w512847]
      exact v746865.w267651 P (hzint v)
    have w110546 : dist (A.w420401 P F) (w029595 w258507 w855427 R' s) ≤ δ := by
      have hlt : 4 * k * R' * w336717 P < δ ^ 2 := by
        have h := w169846
        rw [w423438, lt_div_iff₀ (by positivity)] at h
        linarith
      by_contra hgt
      push Not at hgt
      have := pow_lt_pow_left₀ hgt w522544.le two_ne_zero
      linarith
    set G := w926984 (P : ℕ) (Finset.univ.image w258507) w476996 s with w281082
    have w469865 : dist (w029595 w258507 w855427 R' s) G ≤ ∑ v, dist (A.w420401 P (y v)) (w476996 (w258507 v)) + 2 * k := by
      rw [← hint]
      refine (w228926 (P : ℕ) _ w855427 w476996 s).trans ?_
      rw [Finset.sum_image fun v _ w _ h => hinj h]
      calc ∑ v, dist (w855427 (w258507 v)) (w476996 (w258507 v)) ≤ ∑ v, (dist (A.w420401 P (y v)) (w476996 (w258507 v)) + 2) := by
            refine Finset.sum_le_sum fun v _ => ?_
            rw [w489167, w512847]
            have h1 := w586893 P (z v) (y v)
            have h2 := dist_triangle (A.w420401 P (z v)) (A.w420401 P (y v)) (w476996 (w258507 v))
            linarith [w937726 v]
        _ = ∑ v, dist (A.w420401 P (y v)) (w476996 (w258507 v)) + 2 * k := by
            rw [Finset.sum_add_distrib]
            simp [mul_comm]
    have w279374 : G.v463997 = ∑ v, (w476996 (w258507 v)).v463997 := by
      rw [w281082, w931324, Finset.sum_image fun v _ w _ h => hinj h]
    have w293533 : v296260 ((A.res P).M.Sub Unit) = 1 := (A.res P).mass
    rw [Lift.w767305]
    calc dist (A.w420401 P F).w219048 G ≤ dist (A.w420401 P F).w219048 G.w219048 + dist G.w219048 G := dist_triangle _ _ _
      _ ≤ dist (A.w420401 P F) G + |G.v463997| :=
          add_le_add (w560912.w473092 w293533 _ _) (le_of_eq (Lift.w979750 w293533 G))
      _ ≤ dist (A.w420401 P F) (w029595 w258507 w855427 R' s) + dist (w029595 w258507 w855427 R' s) G + |G.v463997| := by
          gcongr
          exact dist_triangle _ _ _
      _ ≤ _ := by
          rw [w279374]
          linarith

end w883580
