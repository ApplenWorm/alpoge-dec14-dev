import P.M82031

open scoped ENNReal BigOperators

namespace w439130.w286904

private lemma w943114 (r : ℕ → Prop) [DecidablePred r] (n : ℕ) (a : ℝ≥0∞)
    (h : ∀ c, r c ↔ c < n) : ∑' c, (if r c then a else 0) = n * a := by
  have hf : (fun c => if r c then a else 0) = fun c => if c < n then a else 0 := by
    funext c
    simp only [h c]
  rw [hf, tsum_eq_sum (s := Finset.range n) (fun c hc => by simp_all)]
  rw [Finset.sum_ite_of_true fun c hc => Finset.mem_range.mp hc]
  simp [nsmul_eq_mul]

private lemma w146872 {γ : Type*} (r : γ → Prop) [DecidablePred r] (F : γ → ℝ≥0∞) :
    ∑' x : {x // r x}, F x.1 = ∑' x, if r x then F x else 0 :=
  (tsum_subtype {x | r x} F).trans (tsum_congr fun x => by simp [Set.indicator_apply])

private lemma w662969 {ι β : Type*} (g : ι × β → ℝ≥0∞) (h : β → ℝ≥0∞) :
    ∑' x : ι × β × β, g (x.1, x.2.1) * h x.2.2 = (∑' x : ι × β, g x) * ∑' b, h b := by
  rw [← ENNReal.tsum_mul_right]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [← ENNReal.tsum_prod]
  exact ((Equiv.prodAssoc ι β β).tsum_eq fun x => g (x.1, x.2.1) * h x.2.2).symm

private lemma w540524 {ι β : Type*} (r : ι × β → Prop) [DecidablePred r] (w : β → ℝ≥0∞) :
    ∑' x : {x : ι × β × β // r (x.1, x.2.1)}, w x.1.2.1 * w x.1.2.2 =
      (∑' z : ι × β, if r z then w z.2 else 0) * ∑' b, w b := by
  rw [w146872 (fun x : ι × β × β => r (x.1, x.2.1)) fun x => w x.2.1 * w x.2.2]
  rw [← w662969 (fun z : ι × β => if r z then w z.2 else 0) w]
  refine tsum_congr fun x => ?_
  split_ifs <;> simp

private lemma w356935 {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞) (X : ℕ) :
    ∑' z : ℕ × β, (if z.1 + u z.2 < X then w z.2 else 0) = ∑' a, ((X - u a : ℕ) : ℝ≥0∞) * w a := by
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  exact tsum_congr fun a => w943114 _ (X - u a) (w a) fun c => by dsimp only; omega

private lemma w203633 {β : Type*} (f g : β → ℝ≥0∞) :
    (∑' a, f a) * ∑' b, g b = ∑' w085426 : β × β, f w085426.1 * g w085426.2 := by
  rw [← ENNReal.tsum_mul_right]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [← ENNReal.tsum_prod]

private lemma w735405 {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞) (X : ℕ) :
    ∑' x : {x : ℕ × β × β // x.1 + u x.2.1 + u x.2.2 ≤ X}, w x.1.2.1 * w x.1.2.2 =
      ∑' w085426 : β × β, ((X + 1 - (u w085426.1 + u w085426.2) : ℕ) : ℝ≥0∞) * (w w085426.1 * w w085426.2) := by
  rw [w146872 (fun x : ℕ × β × β => x.1 + u x.2.1 + u x.2.2 ≤ X)
    fun x => w x.2.1 * w x.2.2]
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  exact tsum_congr fun w085426 =>
    w943114 _ (X + 1 - (u w085426.1 + u w085426.2)) (w w085426.1 * w w085426.2) fun c => by
      dsimp only; omega

private lemma w093638 {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞) (Y V : ℕ) :
    ∑' x : ℕ × ℕ × β, (if Y + (x.1 + 1) * (V + x.2.1) < u x.2.2 then w x.2.2 else 0) =
      ∑' a, ((u a - (Y + V) : ℕ) : ℝ≥0∞) * w a +
        ∑' z : (ℕ × ℕ) × β, (if Y + (z.1.1 + 2) * (V + z.1.2) < u z.2 then w z.2 else 0) := by
  rw [ENNReal.tsum_prod', tsum_eq_zero_add' ENNReal.summable]
  congr 1
  · rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
    exact tsum_congr fun a => w943114 _ (u a - (Y + V)) (w a) fun s => by
      dsimp only; omega
  · rw [ENNReal.tsum_prod', ENNReal.tsum_prod']
    refine tsum_congr fun e => ?_
    rw [ENNReal.tsum_prod']

private lemma w180083 (m D i : ℕ) {T : ℝ} (hT : 0 < T) : 0 ≤ w562433 m D i T := by
  unfold w562433
  have he : Real.exp (-(i : ℝ) / T) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by simp) hT.le)
  have hl : Real.log (1 - Real.exp (-(i : ℝ) / T)) ≤ 0 :=
    Real.log_nonpos (by linarith) (by linarith [Real.exp_pos (-(i : ℝ) / T)])
  have w463900 : 0 ≤ -T * Real.log (1 - Real.exp (-(i : ℝ) / T)) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) hl
  exact mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
    (add_nonneg w463900 (by positivity))

theorem w307041 : w251090 := by
  intro w850081 w937357 q p m D i N T hq hp hT hm hi w080981
  obtain ⟨w019127, w465970, μ, hμ0, hμ, hK⟩ := w850081 p m T hp hT
  have w551916 := w937357 p m D i T hp hT hm hi
  set y := v455516 p m T with hy
  set w : (Fin m → ℕ) → ℝ≥0∞ := fun a => y ^ v739766 p a with hw
  set Z := v333875 p m T with w512847
  have w193155 : Z = ∑' a, w a := rfl
  set K := ∑' a, (v645221 p a : ℝ≥0∞) * w a with w423438
  have hK' : K = ENNReal.ofReal μ * Z := hK
  set X := (D + i) * p ^ m with hX
  set A := ∑' a, ((X - v645221 p a : ℕ) : ℝ≥0∞) * w a with hA
  set w912200 := ∑' z : (ℕ × ℕ) × (Fin m → ℕ),
    (if D * p ^ m + (z.1.1 + 2) * (i * p ^ m + z.1.2) < v645221 p z.2 then w z.2 else 0) with w790301
  set R := ENNReal.ofReal ((p : ℝ) ^ m * w562433 m D i T) with hR
  have w285542 : ∑' x : w135607 p m D i, y ^ (v739766 p x.1.2.1 + v739766 p x.1.2.2) = A * Z := by
    simp only [pow_add]
    exact (w540524 (fun z : ℕ × (Fin m → ℕ) => z.1 + v645221 p z.2 < X) w).trans
      (by rw [w356935]; rfl)
  have w969528 : ∑' x : w875754 p m D i, y ^ (v739766 p x.1.2.1 + v739766 p x.1.2.2) = w912200 * Z := by
    simp only [pow_add]
    exact w540524 (fun z : (ℕ × ℕ) × (Fin m → ℕ) =>
      D * p ^ m + (z.1.1 + 2) * (i * p ^ m + z.1.2) < v645221 p z.2) w
  have w365187 : ∑' x : w937576 p m N, y ^ (v739766 p x.1.2.1 + v739766 p x.1.2.2) =
      ∑' w085426 : (Fin m → ℕ) × (Fin m → ℕ),
        ((N * p ^ m + 1 - (v645221 p w085426.1 + v645221 p w085426.2) : ℕ) : ℝ≥0∞) * (w w085426.1 * w w085426.2) := by
    simp only [pow_add]
    exact w735405 (v645221 p) w (N * p ^ m)
  have w951593 : A + K + w912200 ≤ (X + R) * Z := by
    have h1 : A + K = X * Z + ∑' a, ((v645221 p a - X : ℕ) : ℝ≥0∞) * w a := by
      rw [w193155, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
      refine tsum_congr fun a => ?_
      rw [← add_mul, ← add_mul]
      congr 1
      exact_mod_cast (show X - v645221 p a + v645221 p a = X + (v645221 p a - X) by omega)
    have hsplit := w093638 (v645221 p) w (D * p ^ m) (i * p ^ m)
    rw [show D * p ^ m + i * p ^ m = X by rw [hX]; ring] at hsplit
    calc A + K + w912200 = X * Z + (∑' a, ((v645221 p a - X : ℕ) : ℝ≥0∞) * w a + w912200) := by
          rw [h1, add_assoc]
      _ ≤ X * Z + R * Z := by
          gcongr
          rw [w790301, ← hsplit]
          exact w551916
      _ = (X + R) * Z := by rw [add_mul]
  have w688553 : (q : ℝ≥0∞) * (X + R) ≤ ((N * p ^ m : ℕ) : ℝ≥0∞) + ((q - 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal μ := by
    have hpc := w180083 m D i hT
    have hp0 : (0 : ℝ) ≤ (p : ℝ) ^ m := by positivity
    have w423175 : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have key : (q : ℝ) * ((X : ℝ) + (p : ℝ) ^ m * w562433 m D i T) ≤
        ((N * p ^ m : ℕ) : ℝ) + ((q - 2 : ℕ) : ℝ) * μ := by
      rw [hX]
      push_cast [Nat.cast_sub hq]
      unfold w111917 at w080981
      have h1 := mul_le_mul_of_nonneg_right w080981 hp0
      have h2 := mul_le_mul_of_nonneg_left hμ (show (0 : ℝ) ≤ q - 2 by linarith)
      linarith
    calc (q : ℝ≥0∞) * (X + R) = ENNReal.ofReal ((q : ℝ) * ((X : ℝ) + (p : ℝ) ^ m * w562433 m D i T)) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (((N * p ^ m : ℕ) : ℝ) + ((q - 2 : ℕ) : ℝ) * μ) := ENNReal.ofReal_le_ofReal key
      _ = _ := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  have hU : ((N * p ^ m + 1 : ℕ) : ℝ≥0∞) * (Z * Z) ≤
      ∑' x : w937576 p m N, y ^ (v739766 p x.1.2.1 + v739766 p x.1.2.2) + (K * Z + Z * K) := by
    rw [w365187, w423438, w193155, w203633 w w, w203633, w203633,
      ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun w085426 => ?_
    have hc : ((N * p ^ m + 1 : ℕ) : ℝ≥0∞) ≤
        ((N * p ^ m + 1 - (v645221 p w085426.1 + v645221 p w085426.2) : ℕ) : ℝ≥0∞) + v645221 p w085426.1 + v645221 p w085426.2 := by
      exact_mod_cast (le_tsub_add.trans (add_assoc _ _ _).symm.le)
    calc _ ≤ (((N * p ^ m + 1 - (v645221 p w085426.1 + v645221 p w085426.2) : ℕ) : ℝ≥0∞) + v645221 p w085426.1 + v645221 p w085426.2) *
          (w w085426.1 * w w085426.2) := by gcongr
      _ = _ := by ring
  have w911907 : K * Z ≠ ⊤ := by
    rw [hK']
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top w465970) w465970
  rw [w285542, w969528]
  have h1 : q * (A * Z + w912200 * Z) + q * (K * Z) ≤
      ((N * p ^ m : ℕ) : ℝ≥0∞) * (Z * Z) + ((q - 2 : ℕ) : ℝ≥0∞) * (K * Z) :=
    calc q * (A * Z + w912200 * Z) + q * (K * Z) = q * ((A + K + w912200) * Z) := by ring
      _ ≤ q * ((X + R) * Z * Z) := by gcongr
      _ = (q * (X + R)) * (Z * Z) := by ring
      _ ≤ (((N * p ^ m : ℕ) : ℝ≥0∞) + ((q - 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal           μ) * (Z * Z) :=
          by gcongr
      _ = _ := by rw [hK']; ring
  have w423175 : (q : ℝ≥0∞) = 2 + ((q - 2 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show q = 2 + (q - 2) by omega)
  have h2 : q * (A * Z + w912200 * Z) + 2 * (K * Z) ≤ ((N * p ^ m : ℕ) : ℝ≥0∞) * (Z * Z) := by
    have w713276 : ((q - 2 : ℕ) : ℝ≥0∞) * (K * Z) ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) w911907
    refine (ENNReal.add_le_add_iff_right w713276).mp ?_
    calc _ = q * (A * Z + w912200 * Z) + q * (K * Z) := by rw [w423175]; ring
      _ ≤ _ := h1
  have w449987 : ((N * p ^ m : ℕ) : ℝ≥0∞) * (Z * Z) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top w465970 w465970)
  have h3 : q * (A * Z + w912200 * Z) + 2 * (K * Z) <
      ∑' x : w937576 p m N, y ^ (v739766 p x.1.2.1 + v739766 p x.1.2.2) + 2 * (K * Z) :=
    calc _ ≤ ((N * p ^ m : ℕ) : ℝ≥0∞) * (Z * Z) := h2
      _ < ((N * p ^ m : ℕ) : ℝ≥0∞) * (Z * Z) + Z * Z := ENNReal.lt_add_right w449987 (mul_ne_zero w019127 w019127)
      _ = ((N * p ^ m + 1 : ℕ) : ℝ≥0∞) * (Z * Z) := by push_cast; ring
      _ ≤ _ := hU
      _ = _ := by ring
  exact lt_of_add_lt_add_right h3

end w439130.w286904
