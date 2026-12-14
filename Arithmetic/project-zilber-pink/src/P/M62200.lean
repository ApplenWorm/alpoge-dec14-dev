module
public import P.M64671
public import P.M98421

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace w883580.Field.v690086.w651274
open w357961 w357961.w080701 w903466 w904492 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def w137816 : Matrix (Fin 2) (Fin 2) (𝓞 L) := !![0, 1; -1, 0]

theorem w274179 : (toF (w137816 (L := L)) : Matrix (Fin 2) (Fin 2) L) = w904492.w004295 (OnePoint.infty : OnePoint L) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toF, w137816, w904492.w004295]

private theorem w752053 (i l : Fin 2) : ∃ x : ℤ, w137816 (L := L) i l = (x : 𝓞 L) ∧ x.natAbs ≤ 1 := by
  fin_cases i <;> fin_cases l
  · exact ⟨0, by simp [w137816], by omega⟩
  · exact ⟨1, by simp [w137816], by omega⟩
  · exact ⟨-1, by simp [w137816], by omega⟩
  · exact ⟨0, by simp [w137816], by omega⟩

private theorem w741341 (c : ℤ) (i l : Fin 2) :
    ∃ x : ℤ, w025540 ((c : ℤ) : 𝓞 L) i l = (x : 𝓞 L) ∧ x.natAbs ≤ c.natAbs + 1 := by
  fin_cases i <;> fin_cases l
  · exact ⟨1, by simp [w025540], by omega⟩
  · exact ⟨-c, by simp [w025540], by simp⟩
  · exact ⟨0, by simp [w025540], by omega⟩
  · exact ⟨1, by simp [w025540], by omega⟩

private theorem w361188 (x : ℤ) : NumberField.house (((x : 𝓞 L) : L)) = ((x.natAbs : ℕ) : ℝ) := by
  rw [Nat.cast_natAbs, ← NumberField.house_intCast (K := L) x]
  congr 1

private def w505027 (w : w178017 L) {k : ℕ} (cN : Fin k → ℤ) (D : w904492.v999155 w.W.M k)
    (hg : ∀ v, D.g v = toF (w025540 ((cN v : ℤ) : 𝓞 L))) (y : w.W.M.F) {R₁ : ℕ} (hyI : w327685 y R₁) :
    w904492.v999155 w.W.M (k + 1) where
  g := Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) L) D.g (toF (w137816 (L := L)))
  det v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simp [w274179, w904492.w004295, Matrix.det_fin_two]
    · simpa using D.det v
  w560302 := by
    intro v v'
    refine Fin.lastCases ?_ (fun u => ?_) v <;> refine Fin.lastCases ?_ (fun u' => ?_) v' <;> intro h
    · exact absurd rfl h
    · simp [hg, w274179, w904492.w004295, w025540]
    · simp [hg, w274179, w904492.w004295, w025540]
    · simpa using D.w560302 (fun e => h (by rw [e]))
  z := Fin.snoc (α := fun _ => w.W.M.F) D.z y
  R := Fin.snoc (α := fun _ => ℕ) D.R R₁
  int v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simpa using hyI
    · simpa using D.int v

private def w451210 (w : w178017 L) {k : ℕ} (cN : Fin k → ℤ) (D : w904492.v999155 w.W.M k)
    (hg : ∀ v, D.g v = toF (w025540 ((cN v : ℤ) : 𝓞 L))) (hfin : ∀ v, w.w152852 (D.z v)) (hk : 1 ≤ k)
    (y : w.W.M.F) (hyf : w.w152852 y) {R₁ : ℕ} (hyI : w327685 y R₁) : w.w555175 (k + 1) where
  tov999155 := w505027 w cN D hg y hyI
  w858857 := Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) (𝓞 L)) (fun v => w025540 ((cN v : ℤ) : 𝓞 L)) w137816
  cast v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simp [w505027]
    · simp [w505027, hg]
  one v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simp [w137816, Matrix.det_fin_two]
    · simp [w025540, Matrix.det_fin_two]
  fin v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simpa [w505027] using hyf
    · simpa [w505027] using hfin v
  H := ∑ v, ((cN v).natAbs + 1)
  one_le := le_trans (by omega) (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin k)))
  bound v i l := by
    have w119855 : 1 ≤ ∑ v, ((cN v).natAbs + 1) := le_trans (by omega) (Finset.single_le_sum
      (f := fun v => (cN v).natAbs + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin k)))
    refine Fin.lastCases ?_ (fun v => ?_) v
    · obtain ⟨x, hx, hx1⟩ := w752053 (L := L) i l
      simp only [Fin.snoc_last]
      rw [hx, w361188]
      exact_mod_cast hx1.trans w119855
    · obtain ⟨x, hx, hxc⟩ := w741341 (L := L) (cN v) i l
      simp only [Fin.snoc_castSucc]
      rw [hx, w361188]
      have h1 : x.natAbs ≤ ∑ v, ((cN v).natAbs + 1) := hxc.trans
        (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
      exact_mod_cast h1

private theorem w838596 (w : w178017 L) {ω : v052466} {m : ℕ} (E : w.w555175 m) {T X : ℝ} (hT : 100 ≤ T)
    (w110641 : 500 ≤ X) (w018205 : T ≤ X) (w181890 : (E.w492462 : ℝ) ≤ X) (w886503 : ∑ v, w.v319926 (E.z v) ≤ X)
    (w700731 : Real.log (E.H : ℝ) ≤ X + X ^ 2) (w916902 : w.w809109 ≤ T) (w643909 : (Fintype.card w.D : ℝ) ≤ T)
    (hΛ : X ^ 90 ≤ ω.Λ) : 2 * (Fintype.card w.D : ℝ) * w250505 w E / ω.Λ ≤ 1 / 4 := by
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
  have w671926 : 0 ≤ (E.w492462 : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.w492462 : ℝ)) := by positivity
  have hA : (E.w492462 : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.w492462 : ℝ)) ≤ X ^ 2 * (2 * X ^ 2) :=
    (mul_le_mul_of_nonneg_left w859586 (by positivity)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ w835017 w181890 2) (by positivity))
  have w970366 : w.w809109 * (E.w492462 : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.w492462 : ℝ)) ≤ X * (2 * X ^ 4) := by
    rw [mul_assoc]
    have h1 := mul_le_mul_of_nonneg_right w916902 w671926
    have h2 := mul_le_mul w018205 (show (E.w492462 : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.w492462 : ℝ)) ≤ 2 * X ^ 4 by
      nlinarith only [hA]) w671926 w966046
    linarith only [h1, h2]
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
    (mul_le_mul_of_nonneg_left hB1 w214987).trans
      (mul_le_mul_of_nonneg_right (w643909.trans w018205) (by positivity))
  have w120189 : 8 * (X * (2 * X * (X + 2 * X ^ 5))) ≤ X ^ 8 := by
    have h7 : 0 ≤ X ^ 7 := by positivity
    have w128852 : X ^ 3 ≤ X ^ 7 := pow_le_pow_right₀ (by linarith only [w110641]) (by norm_num)
    have e1 : 8 * (X * (2 * X * (X + 2 * X ^ 5))) = 16 * X ^ 3 + 32 * X ^ 7 := by ring
    have e2 : X ^ 8 = X * X ^ 7 := by ring
    rw [e1, e2]
    nlinarith only [h7, w128852, w110641]
  have w557485 : X ^ 8 ≤ X ^ 90 := pow_le_pow_right₀ (by linarith only [w110641]) (by norm_num)
  rw [div_le_iff₀ ω.w077387]
  linarith only [w347809, w120189, w557485, hΛ]

theorem w728911 (w : w178017 L) {ω : v052466} {k : ℕ} (cN : Fin k → ℤ) (D : w904492.v999155 w.W.M k)
    (hg : ∀ v, D.g v = toF (w025540 ((cN v : ℤ) : 𝓞 L))) (hfin : ∀ v, w.w152852 (D.z v)) {T R B : ℝ}
    (hT : 100 ≤ T) (hk : 3 ≤ k) (hR1 : 1 ≤ R) (hB0 : 0 ≤ B) (hR : ∀ v, (D.R v : ℝ) ≤ R)
    (hD : ∀ v, w.v319926 (D.z v) ≤ B) (w463900 : ∀ v, Real.log (1 + |(cN v : ℝ)|) ≤ T ^ 2) (w916902 : w.w809109 ≤ T)
    (w643909 : (Fintype.card w.D : ℝ) ≤ T) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 90 ≤ ω.Λ)
    (y : w.W.M.F) (hyf : w.w152852 y) {R₁ : ℕ} (hyI : w327685 y R₁) (hR₁ : (R₁ : ℝ) ≤ R) (hyh : w.v319926 y ≤ R) :
    ∃ E : w.w555175 (k + 1), (∀ v : Fin k, E.w858857 v.castSucc = w025540 ((cN v : ℤ) : 𝓞 L)) ∧
      E.w858857 (Fin.last k) = w137816 ∧ (∀ v : Fin k, E.z v.castSucc = D.z v) ∧
      (∀ v : Fin k, E.R v.castSucc = D.R v) ∧ E.z (Fin.last k) = y ∧ E.R (Fin.last k) = R₁ ∧
      2 * (Fintype.card w.D : ℝ) * w250505 w E / ω.Λ ≤ 1 / 4 := by
  set E := w451210 w cN D hg hfin (by omega) y hyf hyI with w730890
  refine ⟨E, fun v => by simp [w730890, w451210], by simp [w730890, w451210],
    fun v => by simp [w730890, w451210, w505027], fun v => by simp [w730890, w451210, w505027],
    by simp [w730890, w451210, w505027], by simp [w730890, w451210, w505027], ?_⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ((k : ℝ) + 2) * (R + B + T + 100) := ⟨_, rfl⟩
  rw [← hX] at hΛ
  have w532320 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hS : (100 : ℝ) ≤ R + B + T + 100 := by linarith only [hR1, hB0, hT]
  have w110641 : 500 ≤ X := by rw [hX]; nlinarith only [w532320, hS]
  have w035229 : ∀ y : ℝ, 0 ≤ y → y ≤ R + B + T + 100 → ((k : ℝ) + 1) * y ≤ X := fun y hy0 hy => by
    rw [hX]
    exact mul_le_mul (by linarith only) hy hy0 (by linarith only [hS])
  have w018205 : T ≤ X := by
    have := w035229 T (by linarith only [hT]) (by linarith only [hR1, hB0]); nlinarith only [this, w532320, hT]
  have w012985 : (k : ℝ) ≤ X := by
    have := w035229 1 zero_le_one (by linarith only [hS]); linarith only [this]
  have w779291 : (E.w492462 : ℝ) = ∑ v, (D.R v : ℝ) + R₁ := by
    simp [w904492.v999155.w492462, w730890, w451210, w505027, Fin.sum_univ_castSucc]
  have w181890 : (E.w492462 : ℝ) ≤ X := by
    have h1 : ∑ v, (D.R v : ℝ) ≤ k * R := by
      calc ∑ v, (D.R v : ℝ) ≤ ∑ _v : Fin k, R := Finset.sum_le_sum fun v _ => hR v
        _ = k * R := by simp
    have h2 := w035229 R (by linarith only [hR1]) (by linarith only [hB0, hT])
    rw [w779291]
    linarith only [h1, h2, hR₁]
  have w743426 : ∑ v, w.v319926 (E.z v) = ∑ v, w.v319926 (D.z v) + w.v319926 y := by
    simp [w730890, w451210, w505027, Fin.sum_univ_castSucc]
  have w886503 : ∑ v, w.v319926 (E.z v) ≤ X := by
    have h1 : ∑ v, w.v319926 (D.z v) ≤ k * B := by
      calc ∑ v, w.v319926 (D.z v) ≤ ∑ _v : Fin k, B := Finset.sum_le_sum fun v _ => hD v
        _ = k * B := by simp
    have h2 := w035229 (R + B) (by linarith only [hR1, hB0]) (by linarith only [hT])
    rw [w743426]
    nlinarith only [h1, h2, hyh, w532320, hB0, hR1]
  have w014067 : (E.H : ℝ) ≤ k * Real.exp (T ^ 2) := by
    show (((∑ v, ((cN v).natAbs + 1) : ℕ)) : ℝ) ≤ _
    push_cast
    calc ∑ v, (((cN v).natAbs : ℝ) + 1) ≤ ∑ _v : Fin k, Real.exp (T ^ 2) := Finset.sum_le_sum fun v _ => by
          have h1 : (0 : ℝ) < 1 + |(cN v : ℝ)| := by positivity
          have h2 := (Real.log_le_iff_le_exp h1).1 (w463900 v)
          rw [Nat.cast_natAbs, Int.cast_abs]
          linarith only [h2]
      _ = k * Real.exp (T ^ 2) := by simp
  have w119855 : (1 : ℝ) ≤ (E.H : ℝ) := by exact_mod_cast E.one_le
  have w700731 : Real.log (E.H : ℝ) ≤ X + X ^ 2 := by
    have h1 := Real.log_le_log (by linarith only [w119855]) w014067
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h1
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k by positivity)
    have h3 : T ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith only [hT]) w018205 2
    linarith only [h1, h2, h3, w012985]
  exact w838596 w E hT w110641 w018205 w181890 w886503 w700731 w916902 w643909 hΛ

end w883580.Field.v690086.w651274
