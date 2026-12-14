module

public import P.M51188
public import P.M26220
public import P.M58155
import P.M23879

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w502244.w658928

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem w750216 {q : σ → ℕ} [∀ α, NeZero (q α)] {X : w131897 → Box q} (hX : w369767 X) (α : σ) :
    w369767 fun o => X o α := by
  exact ((w357961.w080701.w834876 (E := fun β o => X o β)).mp hX).1 α

theorem w847117 (e : w561867 Unit Empty σ) : ¬ e.w907039 (e.lo ()) := by
  rintro ⟨π, h⟩
  simp [w561867.up, w561867.lo] at h

theorem w361606 (e : w561867 Unit Empty σ) (α : σ) : α = e.up () ∨ α = e.lo () := by
  obtain ⟨x, rfl⟩ := e.surjective α
  rcases x with ⟨⟨⟩, i⟩ | x
  · fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · exact x.elim

theorem w163488 (e : w561867 Unit Empty σ) {q : σ → ℕ} [∀ α, NeZero (q α)] {X : w131897 → Box q}
    (hX : w369767 X) : w369767 (v908891 (fun o => X o (e.up ())) (fun o => X o (e.lo ()))) := by
  have w713276 : e.up () ≠ e.lo () := fun h => w847117 e ⟨(), h⟩
  have hbij : Function.Bijective fun b : Box q => (b (e.up ()), b (e.lo ())) := by
    constructor
    · intro b b' h
      simp only [Prod.mk.injEq] at h
      funext α
      rcases w361606 e α with rfl | rfl
      · exact h.1
      · exact h.2
    · rintro ⟨x, y⟩
      refine ⟨Function.update (Function.update (0 : Box q) (e.up ()) x) (e.lo ()) y, ?_⟩
      simp [Function.update_of_ne w713276]
  exact w063112.w523873 hX (Equiv.ofBijective _ hbij)

theorem w252854 (e : w561867 Unit Empty σ) {q : σ → ℕ} [∀ α, NeZero (q α)] {sc : w816080}
    {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.w514595 sc (q α) (st α)) (s : ℤ) (X : w131897 → Box q) :
    (v663963 (e.w381272 s) (e.w259327 s) (w889322.v361912 fun α => (J α).tow223076.tow889322)).Y X =
      (J (e.up ())).Y (fun o => e.w381272 s (X o) (e.up ())) ⊞₂ (J (e.lo ())).Y (fun o => X o (e.lo ())) := by
  have hlo : (fun o => e.w381272 s (X o) (e.lo ())) = fun o => X o (e.lo ()) :=
    funext fun o => w561867.w034583 e s (X o) (e.lo ()) (w847117 e)
  show (w889322.v361912 fun α => (J α).tow223076.tow889322).Y (fun o => e.w381272 s (X o)) = _
  rw [w691704 e]
  exact congrArg (_ ⊞₂ ·) (congrArg (J (e.lo ())).Y hlo)

theorem w113626 (e : w561867 Unit Empty σ) {sc : w816080} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.w514595 sc (q α) (st α)) {X : w131897 → Box q} (hX : w369767 X)
    {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    ∃ E₁ E₂ : w131897 → ZMod ((P : ℕ) ^ sc.n), w369767 (v908891 E₁ E₂) ∧
      v780494 (fun o => E₁ o ≠ w398963 _ (w136914 fun o => X o (e.up ())) o) ≤ sc.τ ∧
      v780494 (fun o => E₂ o ≠ w398963 _ (w136914 fun o => X o (e.lo ())) o) ≤ sc.τ := by
  have w768970 : (P : ℝ) ≤ sc.Y := (sc.w694196 P hP).2
  have w773064 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) w768970 _
  have w912229 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by positivity
  have hq : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / (q α) ≤ sc.τ := by
    intro α
    have w190203 : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
    rw [div_le_iff₀ w190203]
    push_cast
    linarith only [w773064, w912229, (J α).hat]
  obtain ⟨E₁, E₂, hE, h₁, h₂, -⟩ := w256455 (w163488 e hX) ((P : ℕ) ^ sc.n)
  exact ⟨E₁, E₂, hE, h₁.trans (hq _), h₂.trans (hq _)⟩

theorem w608361 {T : ℝ} (hT : 100 ≤ T) : 30 / T ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) := by
  have w404670 : 0 < T := by linarith
  have w154330 : Real.log 100 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have h4 : 4 * Real.log 30 ≤ 3 * Real.log 100 := by
    have h1 : Real.log ((30 : ℝ) ^ 4) ≤ Real.log ((100 : ℝ) ^ 3) :=
      Real.log_le_log (by norm_num) (by norm_num)
    simpa [Real.log_pow] using h1
  have w565757 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have e1 : 30 / T = Real.exp (Real.log 30 - Real.log T) := by
    rw [Real.exp_sub, Real.exp_log (by norm_num), Real.exp_log w404670]
  have e2 : ((1 / 3 : ℝ)) ^ 5 = 1 / 243 := by norm_num
  rw [e1, Real.rpow_def_of_pos w404670, e2]
  apply Real.exp_le_exp.2
  linarith

theorem v818318 {T G t Λ : ℝ} (hT : 100 ≤ T) (w743664 : T ≤ G) (ht : 1 ≤ t) (hΛ : (t * G * T) ^ 1000 ≤ Λ) :
    (G * T ^ 2) ^ 10 ≤ Λ ∧
    (t * ((G + G + 1 / (G * T ^ 2)) + (G + G + 10 ^ 4 * (G + G + 1) * Real.log (G * T ^ 2)) + 1) * T) ^ 100 ≤ Λ ∧
    ((t * ((G + G + 1 / (G * T ^ 2)) + (G + G + 10 ^ 4 * (G + G + 1) * Real.log (G * T ^ 2)) + 1) * T) ^ 10 +
        (G + G + 10 ^ 4 * (G + G + 1) * Real.log (G * T ^ 2)) + 2000 * (3 * G) * (2 * (3 * G) / (1 / T))) /
      ((8 * (3 * G) * T ^ 2)⁻¹ * Λ) ≤ 1 / 4 ∧
    T ^ 6 ≤ Λ / 100 := by
  have hG : 100 ≤ G := hT.trans w743664
  have w404670 : 0 ≤ T := by linarith
  have w736210 : 0 ≤ G := by linarith
  have w846707 : 0 ≤ t := by linarith
  have htT : 1 ≤ t * T := by nlinarith
  have w449538 : 1 ≤ t * G := by nlinarith
  have w860779 : G ≤ t * G * T := by
    calc G = G * 1 := by ring
      _ ≤ G * (t * T) := mul_le_mul_of_nonneg_left htT w736210
      _ = t * G * T := by ring
  have w318454 : T ≤ t * G * T := by
    calc T = T * 1 := by ring
      _ ≤ T * (t * G) := mul_le_mul_of_nonneg_left w449538 w404670
      _ = t * G * T := by ring
  have w449161 : t * T ≤ t * G * T := by
    calc t * T = t * T * 1 := by ring
      _ ≤ t * T * G := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = t * G * T := by ring
  have w232560 : 100 * 100 ≤ G * T := mul_le_mul hG hT (by norm_num) w736210
  have w971829 : G * T ≤ t * G * T := by
    calc G * T = G * T * 1 := by ring
      _ ≤ G * T * t := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = t * G * T := by ring
  have w777765 : G * T ^ 2 ≤ (t * G * T) ^ 2 := by
    have e : G * T ^ 2 = (G * T) * T := by ring
    rw [e, sq]
    exact mul_le_mul w971829 w318454 w404670 (by positivity)
  have w869556 : 0 < G * T ^ 2 := by positivity
  have w367954 : 1 ≤ G * T ^ 2 := by nlinarith
  have hK : 2000 * (3 * G) * (2 * (3 * G) / (1 / T)) = 36000 * (G * (G * T)) := by
    have w348468 : T ≠ 0 := by positivity
    field_simp
    ring
  have hK1 : G * (G * T) ≤ (t * G * T) ^ 2 := by
    rw [sq]; exact mul_le_mul w860779 w971829 (by positivity) (by positivity)
  have hc0 : 0 < 8 * (3 * G) * T ^ 2 := by positivity
  have hcx : 8 * (3 * G) * T ^ 2 ≤ 24 * (t * G * T) ^ 2 := by nlinarith
  have hinv : 1 / (G * T ^ 2) ≤ 1 := by rw [div_le_iff₀ w869556]; linarith
  have w114572 : 0 ≤ 1 / (G * T ^ 2) := by positivity
  have w262360 : 0 ≤ Real.log (G * T ^ 2) := Real.log_nonneg w367954
  have w328808 : Real.log (G * T ^ 2) ≤ (t * G * T) ^ 2 := by
    have := Real.log_le_sub_one_of_pos w869556
    linarith
  rw [hK]
  generalize Real.log (G * T ^ 2) = L at w262360 w328808 ⊢
  generalize 1 / (G * T ^ 2) = I at hinv w114572 ⊢
  generalize 8 * (3 * G) * T ^ 2 = c at hc0 hcx ⊢
  generalize t * G * T = x at w860779 w318454 w449161 w971829 w777765 hK1 hcx w328808 hΛ ⊢
  have hx : 10000 ≤ x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 ≤ x := by linarith
  have w683248 : ∀ {a b : ℕ}, a ≤ b → x ^ a ≤ x ^ b := fun h => pow_le_pow_right₀ hx1 h
  have w437587 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have w501123 : x ≤ x ^ 4 := by simpa using w683248 (a := 1) (b := 4) (by norm_num)
  have w728137 : (10 : ℝ) ^ 4 * (G + G + 1) * L ≤ x * (3 * x) * x ^ 2 :=
    mul_le_mul (mul_le_mul (by linarith [show (10 : ℝ) ^ 4 = 10000 by norm_num]) (by linarith)
      (by positivity) hx0) w328808 w262360 (by positivity)
  have hB0 : 0 ≤ G + G + 10 ^ 4 * (G + G + 1) * L := by
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10 ^ 4) (by linarith : (0 : ℝ) ≤ G + G + 1)) w262360
    linarith
  have w434634 : G + G + 10 ^ 4 * (G + G + 1) * L ≤ 5 * x ^ 4 := by
    have e : x * (3 * x) * x ^ 2 = 3 * x ^ 4 := by ring
    linarith
  generalize G + G + 10 ^ 4 * (G + G + 1) * L = B at hB0 w434634 ⊢
  have hS0 : 0 ≤ G + G + I + B + 1 := by linarith
  have w268958 : G + G + I + B + 1 ≤ 9 * x ^ 4 := by linarith
  have w646646 : 0 ≤ t * (G + G + I + B + 1) * T := by positivity
  have w006910 : t * (G + G + I + B + 1) * T ≤ x ^ 6 := by
    calc t * (G + G + I + B + 1) * T = (G + G + I + B + 1) * (t * T) := by ring
      _ ≤ (9 * x ^ 4) * x := mul_le_mul w268958 w449161 (by positivity) (by positivity)
      _ = 9 * x ^ 5 := by ring
      _ ≤ x * x ^ 5 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = x ^ 6 := by ring
  generalize t * (G + G + I + B + 1) * T = M at w646646 w006910 ⊢
  have hK2 : 36000 * (G * (G * T)) ≤ 4 * x ^ 4 := by
    have hx2 : 10000 ≤ x ^ 2 := by nlinarith
    have e : x ^ 4 = x ^ 2 * x ^ 2 := by ring
    nlinarith [mul_nonneg (sq_nonneg x) (by linarith : (0 : ℝ) ≤ x ^ 2 - 9000)]
  generalize 36000 * (G * (G * T)) = K at hK2 ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (G * T ^ 2) ^ 10 ≤ (x ^ 2) ^ 10 := pow_le_pow_left₀ w869556.le w777765 10
      _ = x ^ 20 := by ring
      _ ≤ x ^ 1000 := w683248 (by norm_num)
      _ ≤ Λ := hΛ
  · calc M ^ 100 ≤ (x ^ 6) ^ 100 := pow_le_pow_left₀ w646646 w006910 100
      _ = x ^ 600 := by ring
      _ ≤ x ^ 1000 := w683248 (by norm_num)
      _ ≤ Λ := hΛ
  · have w741977 : M ^ 10 ≤ x ^ 60 := by
      calc M ^ 10 ≤ (x ^ 6) ^ 10 := pow_le_pow_left₀ w646646 w006910 10
        _ = x ^ 60 := by ring
    have w004267 : 9 * x ^ 4 ≤ x ^ 60 := by
      calc 9 * x ^ 4 ≤ x * x ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = x ^ 5 := by ring
        _ ≤ x ^ 60 := w683248 (by norm_num)
    have hN : M ^ 10 + B + K ≤ 2 * x ^ 60 := by linarith
    have key : 4 * (M ^ 10 + B + K) * c ≤ Λ := by
      calc 4 * (M ^ 10 + B + K) * c ≤ 4 * (2 * x ^ 60) * (24 * x ^ 2) :=
            mul_le_mul (by linarith) hcx hc0.le (by positivity)
        _ = 192 * x ^ 62 := by ring
        _ ≤ x * x ^ 62 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = x ^ 63 := by ring
        _ ≤ x ^ 1000 := w683248 (by norm_num)
        _ ≤ Λ := hΛ
    rw [div_le_iff₀ (mul_pos (inv_pos.2 hc0) w437587)]
    calc M ^ 10 + B + K = 1 / 4 * (c⁻¹ * (4 * (M ^ 10 + B + K) * c)) := by
          rw [mul_comm (4 * (M ^ 10 + B + K)) c, ← mul_assoc c⁻¹ c, inv_mul_cancel₀ hc0.ne', one_mul]; ring
      _ ≤ 1 / 4 * (c⁻¹ * Λ) := by gcongr
  · rw [le_div_iff₀ (by norm_num)]
    calc T ^ 6 * 100 ≤ x ^ 6 * x := mul_le_mul (pow_le_pow_left₀ w404670 w318454 6) (by linarith) (by norm_num) (by positivity)
      _ = x ^ 7 := by ring
      _ ≤ x ^ 1000 := w683248 (by norm_num)
      _ ≤ Λ := hΛ

end w920300.w502244.w658928
