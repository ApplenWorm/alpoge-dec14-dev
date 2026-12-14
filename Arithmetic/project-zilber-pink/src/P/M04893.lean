module
public import P.M64671
public import P.M98421

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace w883580.Field.v690086.w019716
open w357961 w357961.w080701 w903466 w904492 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w789920

private theorem w377261 (c : ℤ) (i l : Fin 2) :
    ∃ x : ℤ, w025540 ((c : ℤ) : 𝓞 L) i l = (x : 𝓞 L) ∧ x.natAbs ≤ c.natAbs + 1 := by
  fin_cases i <;> fin_cases l
  · exact ⟨1, by simp [w025540], by omega⟩
  · exact ⟨-c, by simp [w025540], by simp⟩
  · exact ⟨0, by simp [w025540], by omega⟩
  · exact ⟨1, by simp [w025540], by omega⟩

private theorem w062032 (x : ℤ) :
    NumberField.house (((x : 𝓞 L) : L)) = ((x.natAbs : ℕ) : ℝ) := by
  rw [Nat.cast_natAbs, ← NumberField.house_intCast (K := L) x]
  congr 1

private theorem w711193 (a : 𝓞 L) (i l : Fin 2) :
    NumberField.house ((w025540 a i l : 𝓞 L) : L) ≤ NumberField.house (a : L) + 1 := by
  have h0 := NumberField.house_nonneg (a : L)
  have h1 : NumberField.house (1 : L) = 1 := by simpa using NumberField.house_intCast (K := L) 1
  have hz : NumberField.house (0 : L) = 0 := by simpa using NumberField.house_intCast (K := L) 0
  have hneg : NumberField.house (-(a : L)) = NumberField.house (a : L) := by
    simp [NumberField.house]
  fin_cases i <;> fin_cases l <;> simp [w025540, h1, hz, hneg] <;> linarith

private theorem w617284 {k : ℕ} (cN : Fin k → ℤ) (a : 𝓞 L) {T : ℝ}
    (w463900 : ∀ v, Real.log (1 + |(cN v : ℝ)|) ≤ T ^ 2)
    (w404379 : Real.log (1 + NumberField.house (a : L)) ≤ T ^ 2) :
    ((∑ v, ((cN v).natAbs + 1) + ⌈NumberField.house (a : L)⌉₊ + 1 : ℕ) : ℝ) ≤
      ((k : ℝ) + 2) * Real.exp (T ^ 2) := by
  have he1 : 1 ≤ Real.exp (T ^ 2) := Real.one_le_exp (by positivity)
  have hc : ∀ v, ((cN v).natAbs : ℝ) + 1 ≤ Real.exp (T ^ 2) := fun v => by
    have h := (Real.log_le_iff_le_exp (by positivity)).1 (w463900 v)
    rw [Nat.cast_natAbs, Int.cast_abs]
    linarith only [h]
  have ha0 := NumberField.house_nonneg (a : L)
  have ha := (Real.log_le_iff_le_exp (by positivity)).1 w404379
  have hceil := Nat.ceil_lt_add_one ha0
  push_cast
  have hs : ∑ v, (((cN v).natAbs : ℝ) + 1) ≤ (k : ℝ) * Real.exp (T ^ 2) := by
    calc ∑ v, (((cN v).natAbs : ℝ) + 1) ≤ ∑ _v : Fin k, Real.exp (T ^ 2) := Finset.sum_le_sum fun v _ => hc v
      _ = k * Real.exp (T ^ 2) := by simp
  nlinarith only [hs, ha, hceil, he1]

private theorem w728648 (w : w178017 L) {ω : v052466} {m : ℕ} (E : w.w555175 m) {X : ℝ} (w110641 : 500 ≤ X)
    (w181890 : (E.w492462 : ℝ) ≤ X) (w886503 : ∑ v, w.v319926 (E.z v) ≤ X) (w916902 : w.w809109 ≤ X)
    (w643909 : (Fintype.card w.D : ℝ) ≤ X) (w700731 : Real.log (E.H : ℝ) ≤ X + X ^ 2) (hΛ : X ^ 8 ≤ ω.Λ) :
    2 * (Fintype.card w.D : ℝ) * w250505 w E / ω.Λ ≤ 1 / 4 := by
  have w835017 : (0 : ℝ) ≤ (E.w492462 : ℝ) := Nat.cast_nonneg _
  have w119855 : (1 : ℝ) ≤ (E.H : ℝ) := by exact_mod_cast E.one_le
  have w007632 : 0 ≤ Real.log (2 * (E.H : ℝ) * (E.w492462 : ℝ)) := by
    rcases eq_or_lt_of_le w835017 with h0 | h0
    · rw [← h0, mul_zero, Real.log_zero]
    · have h1 : (1 : ℝ) ≤ (E.w492462 : ℝ) := by
        have : 0 < E.w492462 := by exact_mod_cast h0
        exact_mod_cast this
      exact Real.log_nonneg (by nlinarith only [h1, w119855])
  have w859586 : Real.log (2 * (E.H : ℝ) * (E.w492462 : ℝ)) ≤ 2 * X ^ 2 := by
    rcases eq_or_lt_of_le w835017 with h0 | h0
    · rw [← h0, mul_zero, Real.log_zero]
      positivity
    · rw [Real.log_mul (by positivity) h0.ne', Real.log_mul (by norm_num) (by linarith only [w119855])]
      have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      have h3 := Real.log_le_sub_one_of_pos h0
      nlinarith only [h2, h3, w700731, w181890, w110641]
  have w966046 : 0 ≤ X := by linarith only [w110641]
  have w671926 : 0 ≤ (E.w492462 : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.w492462 : ℝ)) := mul_nonneg (by positivity) w007632
  have hA : (E.w492462 : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.w492462 : ℝ)) ≤ X ^ 2 * (2 * X ^ 2) :=
    (mul_le_mul_of_nonneg_left w859586 (by positivity)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ w835017 w181890 2) (by positivity))
  have w970366 : w.w809109 * (E.w492462 : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.w492462 : ℝ)) ≤ X * (2 * X ^ 4) := by
    rw [mul_assoc]
    exact mul_le_mul w916902 (by nlinarith only [hA]) w671926 w966046
  have hI : ∑ v, w.v319926 (E.z v) + w.w809109 * (E.w492462 : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.w492462 : ℝ)) ≤
      X + 2 * X ^ 5 := by nlinarith only [w970366, w886503]
  have hE : w250505 w E = 2 * (E.w492462 : ℝ) * (∑ v, w.v319926 (E.z v) +
      w.w809109 * (E.w492462 : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.w492462 : ℝ))) := rfl
  have hB1 : w250505 w E ≤ 2 * X * (X + 2 * X ^ 5) := by
    rw [hE]
    have h1 := mul_le_mul_of_nonneg_left hI (show 0 ≤ 2 * (E.w492462 : ℝ) by positivity)
    have h2 := mul_le_mul_of_nonneg_right (show 2 * (E.w492462 : ℝ) ≤ 2 * X by linarith only [w181890])
      (show 0 ≤ X + 2 * X ^ 5 by positivity)
    linarith only [h1, h2]
  have w214987 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have w347809 : (Fintype.card w.D : ℝ) * w250505 w E ≤ X * (2 * X * (X + 2 * X ^ 5)) :=
    (mul_le_mul_of_nonneg_left hB1 w214987).trans (mul_le_mul_of_nonneg_right w643909 (by positivity))
  have w120189 : 8 * (X * (2 * X * (X + 2 * X ^ 5))) ≤ X ^ 8 := by
    have h7 : 0 ≤ X ^ 7 := by positivity
    have w128852 : X ^ 3 ≤ X ^ 7 := pow_le_pow_right₀ (by linarith only [w110641]) (by norm_num)
    have e1 : 8 * (X * (2 * X * (X + 2 * X ^ 5))) = 16 * X ^ 3 + 32 * X ^ 7 := by ring
    have e2 : X ^ 8 = X * X ^ 7 := by ring
    rw [e1, e2]
    nlinarith only [h7, w128852, w110641]
  rw [div_le_iff₀ ω.w077387]
  linarith only [w347809, w120189, hΛ]

end w789920

open w789920 in
theorem w910135 (w : w178017 L) {ω : v052466} {k : ℕ} (cN : Fin k → ℤ) (D : w904492.v999155 w.W.M k)
    (hg : ∀ v, D.g v = toF (w025540 ((cN v : ℤ) : 𝓞 L))) (hfin : ∀ v, w.w152852 (D.z v)) {T R B : ℝ}
    (hT : 100 ≤ T) (hk : 3 ≤ k) (hR1 : 1 ≤ R) (hB0 : 0 ≤ B) (hR : ∀ v, (D.R v : ℝ) ≤ R)
    (hD : ∀ v, w.v319926 (D.z v) ≤ B) (w463900 : ∀ v, Real.log (1 + |(cN v : ℝ)|) ≤ T ^ 2) (w916902 : w.w809109 ≤ T)
    (w643909 : (Fintype.card w.D : ℝ) ≤ T) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 90 ≤ ω.Λ)
    (a : 𝓞 L) (ha : ∀ v, a ≠ ((cN v : ℤ) : 𝓞 L)) (w404379 : Real.log (1 + NumberField.house (a : L)) ≤ T ^ 2)
    (y : w.W.M.F) (hyf : w.w152852 y) {R₁ : ℕ} (hyI : w327685 y R₁) (hR₁ : (R₁ : ℝ) ≤ R) (hyh : w.v319926 y ≤ R) :
    ∃ E : w.w555175 (k + 1), (∀ v : Fin k, E.w858857 v.castSucc = w025540 ((cN v : ℤ) : 𝓞 L)) ∧
      E.w858857 (Fin.last k) = w025540 a ∧ (∀ v : Fin k, E.z v.castSucc = D.z v) ∧
      (∀ v : Fin k, E.R v.castSucc = D.R v) ∧ E.z (Fin.last k) = y ∧ E.R (Fin.last k) = R₁ ∧
      2 * (Fintype.card w.D : ℝ) * w250505 w E / ω.Λ ≤ 1 / 4 := by
  have hinj := FaithfulSMul.algebraMap_injective (𝓞 L) L
  obtain ⟨E, h1, h2, h3, h4, h5, w911673, hH⟩ : ∃ E : w.w555175 (k + 1),
      (∀ v : Fin k, E.w858857 v.castSucc = w025540 ((cN v : ℤ) : 𝓞 L)) ∧
      E.w858857 (Fin.last k) = w025540 a ∧ (∀ v : Fin k, E.z v.castSucc = D.z v) ∧
      (∀ v : Fin k, E.R v.castSucc = D.R v) ∧ E.z (Fin.last k) = y ∧ E.R (Fin.last k) = R₁ ∧
      E.H = ∑ v, ((cN v).natAbs + 1) + ⌈NumberField.house (a : L)⌉₊ + 1 := by
    refine ⟨{
      tov999155 :=
        { g := Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) L) D.g (toF (w025540 a))
          det := fun v => by
            induction v using Fin.lastCases with
            | last => simp [toF, w025540, Matrix.det_fin_two]
            | cast v => simpa using D.det v
          w560302 := fun v u hvu => by
            induction v using Fin.lastCases with
            | last =>
              induction u using Fin.lastCases with
              | last => exact absurd rfl hvu
              | cast u =>
                simp only [Fin.snoc_last, Fin.snoc_castSucc, hg u, toF, w025540]
                intro h
                apply ha u
                apply hinj
                simp at h
                simpa using h.symm
            | cast v =>
              induction u using Fin.lastCases with
              | last =>
                simp only [Fin.snoc_last, Fin.snoc_castSucc, hg v, toF, w025540]
                intro h
                apply ha v
                apply hinj
                simp at h
                simpa using h
              | cast u =>
                simpa using D.w560302 (fun h => hvu (by rw [h]))
          z := Fin.snoc (α := fun _ => w.W.M.F) D.z y
          R := Fin.snoc (α := fun _ => ℕ) D.R R₁
          int := fun v => by
            induction v using Fin.lastCases with
            | last => simpa using hyI
            | cast v => simpa using D.int v }
      w858857 := Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) (𝓞 L)) (fun v => w025540 ((cN v : ℤ) : 𝓞 L))
        (w025540 a)
      cast := fun v => by
        induction v using Fin.lastCases with
        | last => simp
        | cast v => simpa using hg v
      one := fun v => by
        induction v using Fin.lastCases with
        | last => simp [w025540, Matrix.det_fin_two]
        | cast v => simp [w025540, Matrix.det_fin_two]
      fin := fun v => by
        induction v using Fin.lastCases with
        | last => simpa using hyf
        | cast v => simpa using hfin v
      H := ∑ v, ((cN v).natAbs + 1) + ⌈NumberField.house (a : L)⌉₊ + 1
      one_le := Nat.le_add_left 1 _
      bound := fun v i l => by
        induction v using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_last]
          have h := w711193 a i l
          have hc := Nat.le_ceil (NumberField.house (a : L))
          push_cast
          have : (0 : ℝ) ≤ ∑ v, (((cN v).natAbs : ℝ) + 1) := by positivity
          linarith only [h, hc, this]
        | cast v =>
          simp only [Fin.snoc_castSucc]
          obtain ⟨x, hx, hxc⟩ := w377261 (L := L) (cN v) i l
          rw [hx, w062032]
          have h1 : x.natAbs ≤ ∑ v, ((cN v).natAbs + 1) := hxc.trans
            (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1) (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ v))
          have h2 : x.natAbs ≤ ∑ v, ((cN v).natAbs + 1) + ⌈NumberField.house (a : L)⌉₊ + 1 := by omega
          exact_mod_cast h2 }, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;> intros <;> simp
  refine ⟨E, h1, h2, h3, h4, h5, w911673, ?_⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ((k : ℝ) + 2) * (R + B + T + 100) := ⟨_, rfl⟩
  rw [← hX] at hΛ
  have w532320 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hS : (100 : ℝ) ≤ R + B + T + 100 := by linarith only [hR1, hB0, hT]
  have w110641 : 500 ≤ X := by rw [hX]; nlinarith only [w532320, hS]
  have w035229 : ∀ z : ℝ, 0 ≤ z → z ≤ R + B + T + 100 → (k : ℝ) * z ≤ X := fun z w333658 hz => by
    rw [hX]
    exact mul_le_mul (by linarith only) hz w333658 (by linarith only [hS])
  have w365658 : R ≤ X := by
    have := w035229 R (by linarith only [hR1]) (by linarith only [hB0, hT]); nlinarith only [this, w532320, hR1]
  have w018205 : T ≤ X := by
    have := w035229 T (by linarith only [hT]) (by linarith only [hR1, hB0]); nlinarith only [this, w532320, hT]
  have w012985 : (k : ℝ) + 1 ≤ X := by
    have := w035229 2 (by norm_num) (by linarith only [hS]); linarith only [this, w532320]
  have w181890 : (E.w492462 : ℝ) ≤ 2 * X := by
    unfold w904492.v999155.w492462
    push_cast
    rw [Fin.sum_univ_castSucc]
    simp only [h4, w911673]
    have h1 : ∑ v : Fin k, (D.R v : ℝ) ≤ k * R := by
      calc ∑ v : Fin k, (D.R v : ℝ) ≤ ∑ _v : Fin k, R := Finset.sum_le_sum fun v _ => hR v
        _ = k * R := by simp
    have h2 := w035229 R (by linarith only [hR1]) (by linarith only [hB0, hT])
    linarith only [h1, h2, hR₁, w365658]
  have w886503 : ∑ v, w.v319926 (E.z v) ≤ 2 * X := by
    rw [Fin.sum_univ_castSucc]
    simp only [h3, h5]
    have h1 : ∑ v : Fin k, w.v319926 (D.z v) ≤ k * B := by
      calc ∑ v : Fin k, w.v319926 (D.z v) ≤ ∑ _v : Fin k, B := Finset.sum_le_sum fun v _ => hD v
        _ = k * B := by simp
    have h2 := w035229 B hB0 (by linarith only [hR1, hT])
    linarith only [h1, h2, hyh, w365658]
  have w700731 : Real.log (E.H : ℝ) ≤ 2 * X + (2 * X) ^ 2 := by
    have w014067 := w617284 (L := L) cN a w463900 w404379
    have w119855 : (1 : ℝ) ≤ (E.H : ℝ) := by exact_mod_cast E.one_le
    rw [← hH] at w014067
    have h1 := Real.log_le_log (by linarith only [w119855]) w014067
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h1
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k + 2 by positivity)
    have h3 : T ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith only [hT]) w018205 2
    nlinarith only [h1, h2, h3, w012985, w110641]
  have w974235 : (2 * X) ^ 8 ≤ ω.Λ := by
    have w376869 : (2 * X) ^ 8 = 256 * X ^ 8 := by ring
    have hp : 0 ≤ X ^ 8 := by positivity
    have w004267 : X ^ 9 ≤ X ^ 90 := pow_le_pow_right₀ (by linarith only [w110641]) (by norm_num)
    have w089285 : X ^ 9 = X * X ^ 8 := by ring
    rw [w376869]
    nlinarith only [hp, w004267, w089285, w110641, hΛ]
  exact w728648 w E (by linarith only [w110641]) w181890 w886503 (by linarith only [w916902, w018205, w110641])
    (by linarith only [w643909, w018205, w110641]) w700731 w974235

end w883580.Field.v690086.w019716
