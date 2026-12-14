module

public import P.M51188
public import P.M58629
public import P.M93821
public import P.M48366
public import P.M52190
public import P.M71258
public import P.M82134
public import P.M99637
public import P.M58205
public import P.M99286

@[expose] public section

open scoped NNReal

noncomputable section

namespace w920300.w502244.w719477

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244

private theorem w364539 {T M F t ε : ℝ} (hT : 2 ≤ T) (hε : ε = ((T ^ 20)⁻¹) ^ 2)
    (w463283 : M ≤ T) (hF0 : 0 ≤ F) (w601808 : F ≤ T) (ht : T ^ 40 ≤ t) :
    100 * (ε + √(ε + 100 * M * F / t) + √((ε + ε + 1 / t) * (F + 1)) + ε + 1 / t) ≤ 1 / T := by
  have w404670 : 0 < T := by linarith
  have w857782 : 1 ≤ T := by linarith
  have w643135 : (2 : ℝ) ^ 18 ≤ T ^ 18 := pow_le_pow_left₀ (by norm_num) hT 18
  have hu : T ^ 2 * 2 ^ 18 ≤ T ^ 20 := by
    have : T ^ 20 = T ^ 2 * T ^ 18 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left w643135 (by positivity)
  have hu0 : 0 < T ^ 20 := by positivity
  set s : ℝ := (T ^ 20)⁻¹ with w039754
  have hs0 : 0 < s := inv_pos.2 hu0
  have w905690 : s * T ^ 20 = 1 := inv_mul_cancel₀ hu0.ne'
  have hu1 : 1 ≤ T ^ 20 := one_le_pow₀ w857782
  have hs1 : s ≤ 1 := inv_le_one_of_one_le₀ hu1
  have w514477 : s ^ 2 ≤ T * s := by nlinarith
  have w846707 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have h1t : 1 / t ≤ s ^ 2 := by
    have w560937 : T ^ 40 = (T ^ 20) ^ 2 := by ring
    rw [w039754, inv_pow, ← w560937, one_div]
    exact inv_anti₀ (by positivity) ht
  have w064228 : 0 ≤ 1 / t := by positivity
  have w269173 : M * F ≤ T ^ 2 := by
    have := mul_le_mul w463283 w601808 hF0 (by linarith)
    nlinarith
  have hA : ε + 100 * M * F / t ≤ (11 * T * s) ^ 2 := by
    have e1 : 100 * M * F / t = 100 * (M * F) * (1 / t) := by ring
    have e2 : 100 * (M * F) * (1 / t) ≤ 100 * T ^ 2 * s ^ 2 := by
      have := mul_le_mul w269173 h1t w064228 (by positivity)
      nlinarith
    have w694113 : s ^ 2 ≤ T ^ 2 * s ^ 2 := le_mul_of_one_le_left (sq_nonneg s) (by nlinarith)
    rw [e1, hε]
    nlinarith [e2, w694113]
  have hB : (ε + ε + 1 / t) * (F + 1) ≤ (3 * T * s) ^ 2 := by
    have e1 : ε + ε + 1 / t ≤ 3 * s ^ 2 := by rw [hε]; linarith
    have e2 : F + 1 ≤ 2 * T := by linarith
    have := mul_le_mul e1 e2 (by linarith) (by positivity)
    nlinarith
  have hA' : √(ε + 100 * M * F / t) ≤ 11 * T * s :=
    (Real.sqrt_le_sqrt hA).trans_eq (Real.sqrt_sq (by positivity))
  have hB' : √((ε + ε + 1 / t) * (F + 1)) ≤ 3 * T * s :=
    (Real.sqrt_le_sqrt hB).trans_eq (Real.sqrt_sq (by positivity))
  have hfin : 1700 * T * s ≤ 1 / T := by
    rw [le_div_iff₀ w404670]
    have : 1700 * T ^ 2 * s ≤ T ^ 20 * s := mul_le_mul_of_nonneg_right (by nlinarith) hs0.le
    nlinarith
  linarith [hε, hA', hB', hfin, h1t, w514477]

theorem w521839 (hS : w416668) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype w776805] (e : w561867 Pl w776805 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      v307400.w780015 c sc g e st m l L q₀ N Q H →
    ∀ (lo' hi' : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo' ≤ μ ∧ μ ≤ hi') → hi' ≤ 19 / 10 * lo' → lo' ≤ hi' →
    ∀ (J : ∀ α, w.w514595 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ) (hν : Function.Injective ν), 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) → (∀ v, (|ν v| : ℝ) ≤ H) →
    ∀ (t : ℝ≥0), sc.T ^ c ≤ (t : ℝ) → (t : ℝ) ≤ lo' → 4 * hi' ≤ k * t → ((t : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, (t : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ s : ℤ, w318935 ν (s, 1) → (|s| : ℝ) ≤ H →
    ∀ (B' : w131897 → Box Q) (Z : w131897 → Box N), w369767 (v908891 B' Z) →
      w225675 ((w482450 hν (s, 1) t R fun v => v307400.w828377 e (fun α => (J α).tow223076.tow889322) (ν v) N).Y Z) ≤
        w225675 ((w482450 hν (s, 1) t R fun v => v307400.w479061 e (fun α => (J α).tow223076.tow889322) (ν v)).Y
          fun o => w961946 (B' o) (Z o)) + w648824.v670591 sc 4 := by
  obtain ⟨w010438, hB⟩ := v307400.w761928.w546903 hS 40
  obtain ⟨cS, w898539⟩ := v307400.w925296 hS 40
  obtain ⟨w229224, hR⟩ := v307400.w816737.w061226 hS 40
  refine ⟨w010438 + cS + w229224 + 40, ?_⟩
  intro c hc w sc g w106278 hG σ Pl w776805 _ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo' hi' hsupp hhi w475534 J k ν hν hk
    w602379 w198784 t w421401 w545840 w666504 hΛ R hR1 w043364 s hs w944985 B' Z w987637
  have w944431 : (2 : ℝ) ≤ sc.T := le_trans (by exact_mod_cast hC.prime.two_le) hC.w775467
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w236722 : sc.T ^ 40 ≤ sc.T ^ c := pow_le_pow_right₀ w857782 (by omega)
  have w282073 : sc.T ^ 40 ≤ (t : ℝ) := w236722.trans w421401
  have w038255 : (1 : ℝ) ≤ (t : ℝ) := (one_le_pow₀ w857782).trans w282073
  have w833424 : (1 : ℝ≥0) ≤ t := by exact_mod_cast w038255
  have w846707 : (0 : ℝ≥0) < t := lt_of_lt_of_le one_pos w833424
  set ε : ℝ := (sc.T ^ 40)⁻¹ with w262948
  have hε0 : 0 ≤ ε := inv_nonneg.2 (pow_nonneg (by linarith) _)
  have hρ : sc.G ^ 5 ≤ (R : ℝ) / (t : ℝ) := by
    rw [le_div_iff₀ (by linarith)]
    linarith [mul_comm (t : ℝ) (sc.G ^ 5)]
  have hrange := fun v => hR c (by omega) w sc g w106278 hG e st m l L q₀ N Q H hC J (ν v) (w198784 v) _ hρ
  have w387345 := w898539 c (by omega) w sc g w106278 hG e st m l L q₀ N Q H hC lo' hi' hsupp hhi w475534 J ν hν hk w602379 w198784 t
    w833424 w545840 w666504 hΛ R hR1 w043364 s hs w944985 B' Z w987637
  have h₀ : ∀ v, dist ((v307400.w479061 e (fun α => (J α).tow223076.tow889322) (ν v)).Y (fun o => w961946 (B' o) (Z o)) ⊞₂
      w851296 w.A.tow058570 B') ((v307400.w828377 e (fun α => (J α).tow223076.tow889322) (ν v) N).Y Z ⊞₂
      w851296 w.A.tow058570 B') ≤ ε := fun v =>
    hB c (by omega) w sc g w106278 hG e st m l L q₀ N Q H hC J (ν v) (w198784 v) B' Z w987637
  have hK := w648824.w928772 (by omega : 0 < k) hν hs w846707 (R := R)
    (fun v => v307400.w479061 e (fun α => (J α).tow223076.tow889322) (ν v))
    (fun v => v307400.w828377 e (fun α => (J α).tow223076.tow889322) (ν v) N)
    (fun V : Box Q × Box N => w961946 V.1 V.2) v307400.w876560 (e₀ := ε)
    (e₁ := ε + 100 * Fintype.card σ * √(∑ α, Real.log (Q α)) / t)
    (o := ε) hε0 hε0 (fun v => (hrange v).1) (fun v => (hrange v).2) (B := B') (X := Z) w987637 h₀ w387345
  have w010778 := v307400.w816737.w924334 w B' Z w987637
  have hF0 : 0 ≤ w225675 (w851296 w.A.tow058570 B') := w603083 _
  have hsq : √(∑ α, Real.log (Q α)) = w225675 (w851296 w.A.tow058570 B') := by
    rw [← w010778, Real.sqrt_sq hF0]
  rw [hsq] at hK
  have w463283 : (Fintype.card σ : ℝ) ≤ sc.T := hC.card_le.trans (by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have w600187 : ∑ α, Real.log (Q α) ≤ Fintype.card σ * (sc.T / 100) := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hC.w328857 α
      _ = Fintype.card σ * (sc.T / 100) := by simp
  have w601808 : w225675 (w851296 w.A.tow058570 B') ≤ sc.T := by
    have h2 : w225675 (w851296 w.A.tow058570 B') ^ 2 ≤ sc.T ^ 2 := by
      rw [w010778]
      have := mul_le_mul_of_nonneg_right w463283 (by linarith : (0 : ℝ) ≤ sc.T / 100)
      nlinarith
    exact (pow_le_pow_iff_left₀ hF0 (by linarith) two_ne_zero).1 h2
  have w382736 := w364539 (ε := ε) w944431 (by rw [w262948]; ring) w463283 hF0 w601808 w282073
  generalize (v477383.w482450 hν (s, 1) t R fun v => v307400.w828377 e (fun α => (J α).tow223076.tow889322) (ν v) N).Y Z = w972207
    at hK ⊢
  generalize (v477383.w482450 hν (s, 1) t R fun v => v307400.w479061 e (fun α => (J α).tow223076.tow889322) (ν v)).Y
    (fun o => w961946 (B' o) (Z o)) = w281531 at hK ⊢
  generalize w851296 w.A.tow058570 B' = w539019 at hK w382736
  have w631905 : w225675 w972207 ≤ w225675 w281531 + dist (w281531 ⊞₂ w539019) (w972207 ⊞₂ w539019) := by
    have h1 : w225675 w972207 = dist w539019 (w972207 ⊞₂ w539019) := by rw [w357961.w903466.w661912, w357961.w903466.w809199]
    have h2 : w225675 w281531 = dist w539019 (w281531 ⊞₂ w539019) := by rw [w357961.w903466.w661912, w357961.w903466.w809199]
    rw [h1, h2]
    exact dist_triangle _ _ _
  have w032394 : 1 / sc.T ≤ w648824.v670591 sc 4 := by
    unfold w648824.v670591
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  linarith

end w920300.w502244.w719477
