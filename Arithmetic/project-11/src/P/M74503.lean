import P.M82031

open scoped ENNReal

namespace w439130.w286904

private theorem w158456 (r : ℕ → Prop) [DecidablePred r] (n : ℕ)
    (a : ℝ≥0∞) (hr : ∀ c, r c ↔ c < n) : ∑' c, (if r c then a else 0) = n * a := by
  simp only [hr]
  rw [tsum_eq_sum (s := Finset.range n) fun c hc => by simp_all,
    Finset.sum_ite_of_true fun c hc => Finset.mem_range.mp hc]
  simp [nsmul_eq_mul]

private theorem w189916 {γ : Type*} (r : γ → Prop) [DecidablePred r]
    (F : γ → ℝ≥0∞) : ∑' x : {x // r x}, F x.1 = ∑' x, if r x then F x else 0 :=
  (tsum_subtype {x | r x} F).trans (tsum_congr fun x => by simp [Set.indicator_apply])

private theorem w881091 {β γ : Type*} (f : β → ℝ≥0∞) (g : γ → ℝ≥0∞) :
    (∑' a, f a) * ∑' b, g b = ∑' w085426 : β × γ, f w085426.1 * g w085426.2 := by
  rw [← ENNReal.tsum_mul_right]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [← ENNReal.tsum_prod]

private theorem w150147 {ι β : Type*} (r : ι × β → Prop)
    [DecidablePred r] (w : β → ℝ≥0∞) :
    ∑' x : {x : ι × β × β // r (x.1, x.2.1)}, w x.1.2.1 * w x.1.2.2 =
      (∑' z : ι × β, if r z then w z.2 else 0) * ∑' b, w b := by
  rw [w189916 (fun x : ι × β × β => r (x.1, x.2.1)) fun x => w x.2.1 * w x.2.2,
    w881091,
    ← (Equiv.prodAssoc ι β β).symm.tsum_eq]
  refine tsum_congr fun x => ?_
  simp only [Equiv.prodAssoc_symm_apply]
  split_ifs <;> simp

private theorem w134145 {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞) (X : ℕ) :
    ∑' z : ℕ × β, (if z.1 + u z.2 < X then w z.2 else 0) =
      ∑' a, ((X - u a : ℕ) : ℝ≥0∞) * w a := by
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  exact tsum_congr fun a => w158456 _ (X - u a) (w a) fun c => by
    dsimp only; omega

private theorem w063425 {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞) (X : ℕ) :
    ∑' x : {x : ℕ × β × β // x.1 + u x.2.1 + u x.2.2 ≤ X}, w x.1.2.1 * w x.1.2.2 =
      ∑' w085426 : β × β, ((X + 1 - (u w085426.1 + u w085426.2) : ℕ) : ℝ≥0∞) * (w w085426.1 * w w085426.2) := by
  rw [w189916 (fun x : ℕ × β × β => x.1 + u x.2.1 + u x.2.2 ≤ X)
    fun x => w x.2.1 * w x.2.2]
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  exact tsum_congr fun w085426 =>
    w158456 _ (X + 1 - (u w085426.1 + u w085426.2)) (w w085426.1 * w w085426.2) fun c => by
      dsimp only; omega

private theorem w848887 {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞) (Y V : ℕ) :
    ∑' x : ℕ × ℕ × β, (if Y + (x.1 + 1) * (V + x.2.1) < u x.2.2 then w x.2.2 else 0) =
      ∑' a, ((u a - (Y + V) : ℕ) : ℝ≥0∞) * w a +
        ∑' z : (ℕ × ℕ) × β, (if Y + (z.1.1 + 2) * (V + z.1.2) < u z.2 then w z.2 else 0) := by
  rw [ENNReal.tsum_prod', tsum_eq_zero_add' ENNReal.summable]
  congr 1
  · rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
    exact tsum_congr fun a =>
      w158456 _ (u a - (Y + V)) (w a) fun s => by dsimp only; omega
  · rw [ENNReal.tsum_prod', ENNReal.tsum_prod']
    refine tsum_congr fun e => ?_
    rw [ENNReal.tsum_prod']

private theorem w429323 {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞)
    (X Y V : ℕ) (hX : Y + V = X) (R : ℝ≥0∞)
    (w937357 : ∑' x : ℕ × ℕ × β, (if Y + (x.1 + 1) * (V + x.2.1) < u x.2.2 then w x.2.2 else 0) ≤
      R * ∑' a, w a) :
    ∑' a, ((X - u a : ℕ) : ℝ≥0∞) * w a + ∑' a, (u a : ℝ≥0∞) * w a +
        ∑' z : (ℕ × ℕ) × β, (if Y + (z.1.1 + 2) * (V + z.1.2) < u z.2 then w z.2 else 0) ≤
      (X + R) * ∑' a, w a := by
  subst hX
  have w681546 : ∑' a, ((Y + V - u a : ℕ) : ℝ≥0∞) * w a + ∑' a, (u a : ℝ≥0∞) * w a =
      ((Y + V : ℕ) : ℝ≥0∞) * ∑' a, w a + ∑' a, ((u a - (Y + V) : ℕ) : ℝ≥0∞) * w a := by
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
    refine tsum_congr fun a => ?_
    rw [← add_mul, ← add_mul]
    congr 1
    exact_mod_cast (show Y + V - u a + u a = Y + V + (u a - (Y + V)) by omega)
  rw [w681546, add_assoc, add_mul, ← w848887]
  gcongr

private theorem w464704 {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞) (M : ℕ) :
    ((M + 1 : ℕ) : ℝ≥0∞) * ((∑' a, w a) * ∑' a, w a) ≤
      ∑' w085426 : β × β, ((M + 1 - (u w085426.1 + u w085426.2) : ℕ) : ℝ≥0∞) * (w w085426.1 * w w085426.2) +
        ((∑' a, (u a : ℝ≥0∞) * w a) * ∑' a, w a + (∑' a, w a) * ∑' a, (u a : ℝ≥0∞) * w a) := by
  rw [w881091 w w, w881091, w881091,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun w085426 => ?_
  have w725415 : ((M + 1 : ℕ) : ℝ≥0∞) ≤
      ((M + 1 - (u w085426.1 + u w085426.2) : ℕ) : ℝ≥0∞) + u w085426.1 + u w085426.2 := by
    exact_mod_cast (le_tsub_add.trans (add_assoc _ _ _).symm.le)
  calc _ ≤ (((M + 1 - (u w085426.1 + u w085426.2) : ℕ) : ℝ≥0∞) + u w085426.1 + u w085426.2) * (w w085426.1 * w w085426.2) := by
        gcongr
    _ = _ := by ring

private theorem w180083 (m D i : ℕ) {T : ℝ} (hT : 0 < T) : 0 ≤ w562433 m D i T := by
  unfold w562433
  have w354342 : Real.exp (-(i : ℝ) / T) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by simp) hT.le)
  have w463900 : Real.log (1 - Real.exp (-(i : ℝ) / T)) ≤ 0 :=
    Real.log_nonpos (by linarith) (by linarith [Real.exp_pos (-(i : ℝ) / T)])
  have hneg : 0 ≤ -T * Real.log (1 - Real.exp (-(i : ℝ) / T)) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) w463900
  exact mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
    (add_nonneg hneg (by positivity))

private theorem w773733 {q p m D i N : ℕ} {T μ : ℝ} (hq : 2 ≤ q) (hT : 0 < T) (hμ0 : 0 ≤ μ)
    (hμ : (p : ℝ) ^ m * (T * (harmonic m : ℝ) - 2) ≤ μ) (w080981 : w111917 q m D i N T) :
    (q : ℝ≥0∞) * (((D + i) * p ^ m : ℕ) + ENNReal.ofReal ((p : ℝ) ^ m * w562433 m D i T)) ≤
      ((N * p ^ m : ℕ) : ℝ≥0∞) + ((q - 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal μ := by
  unfold w111917 at w080981
  have hpc := w180083 m D i hT
  have w688553 : (q : ℝ) * ((((D + i) * p ^ m : ℕ) : ℝ) + (p : ℝ) ^ m * w562433 m D i T) ≤
      ((N * p ^ m : ℕ) : ℝ) + ((q - 2 : ℕ) : ℝ) * μ := by
    have w423175 : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have h1 := mul_le_mul_of_nonneg_right w080981 (pow_nonneg (Nat.cast_nonneg p) m)
    have h2 := mul_le_mul_of_nonneg_left hμ (sub_nonneg.mpr w423175)
    rw [Nat.cast_sub hq]
    push_cast
    linarith
  calc _ = ENNReal.ofReal
        ((q : ℝ) * ((((D + i) * p ^ m : ℕ) : ℝ) + (p : ℝ) ^ m * w562433 m D i T)) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg q),
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (((N * p ^ m : ℕ) : ℝ) + ((q - 2 : ℕ) : ℝ) * μ) :=
        ENNReal.ofReal_le_ofReal w688553
    _ = _ := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

private theorem w814375 {q M : ℕ} {A B K k X R U Z : ℝ≥0∞} (hq : 2 ≤ q) (w019127 : Z ≠ 0)
    (w465970 : Z ≠ ⊤) (hk : k ≠ ⊤) (hK : K = k * Z) (w500537 : A + K + B ≤ (X + R) * Z)
    (w080981 : q * (X + R) ≤ M + ((q - 2 : ℕ) : ℝ≥0∞) * k)
    (hU : ((M + 1 : ℕ) : ℝ≥0∞) * (Z * Z) ≤ U + (K * Z + Z * K)) :
    q * (A * Z + B * Z) < U := by
  have w911907 : K * Z ≠ ⊤ := hK ▸ ENNReal.mul_ne_top (ENNReal.mul_ne_top hk w465970) w465970
  have hle : q * (A * Z + B * Z) + q * (K * Z) ≤
      (M : ℝ≥0∞) * (Z * Z) + ((q - 2 : ℕ) : ℝ≥0∞) * (K * Z) :=
    calc q * (A * Z + B * Z) + q * (K * Z) = q * ((A + K + B) * Z) := by ring
      _ ≤ q * ((X + R) * Z * Z) := by gcongr
      _ = (q * (X + R)) * (Z * Z) := by ring
      _ ≤ ((M : ℝ≥0∞) + ((q - 2 : ℕ) : ℝ≥0∞) * k) * (Z * Z) := by gcongr
      _ = _ := by rw [hK]; ring
  have w325978 : (q : ℝ≥0∞) = 2 + ((q - 2 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show q = 2 + (q - 2) by omega)
  have w244896 : q * (A * Z + B * Z) + 2 * (K * Z) ≤ (M : ℝ≥0∞) * (Z * Z) := by
    refine (ENNReal.add_le_add_iff_right
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top (q - 2)) w911907)).mp ?_
    calc _ = q * (A * Z + B * Z) + q * (K * Z) := by rw [w325978]; ring
      _ ≤ _ := hle
  have w476979 : (M : ℝ≥0∞) * (Z * Z) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top w465970 w465970)
  refine lt_of_add_lt_add_right (a := 2 * (K * Z)) ?_
  calc _ ≤ (M : ℝ≥0∞) * (Z * Z) := w244896
    _ < (M : ℝ≥0∞) * (Z * Z) + Z * Z := ENNReal.lt_add_right w476979 (mul_ne_zero w019127 w019127)
    _ = ((M + 1 : ℕ) : ℝ≥0∞) * (Z * Z) := by push_cast; ring
    _ ≤ _ := hU
    _ = _ := by ring

theorem w307041 : w251090 := by
  intro w850081 w937357 q p m D i N T hq hp hT hm hi w080981
  obtain ⟨w019127, w465970, μ, hμ0, hμ, hK⟩ := w850081 p m T hp hT
  set w : (Fin m → ℕ) → ℝ≥0∞ := fun a => v455516 p m T ^ v739766 p a
  have w285542 : ∑' x : w135607 p m D i, v455516 p m T ^ (v739766 p x.1.2.1 + v739766 p x.1.2.2) =
      (∑' a, (((D + i) * p ^ m - v645221 p a : ℕ) : ℝ≥0∞) * w a) * v333875 p m T := by
    simp only [pow_add]
    exact (w150147
      (fun z : ℕ × (Fin m → ℕ) => z.1 + v645221 p z.2 < (D + i) * p ^ m) w).trans
      (by rw [w134145]; rfl)
  have w969528 : ∑' x : w875754 p m D i, v455516 p m T ^ (v739766 p x.1.2.1 + v739766 p x.1.2.2) =
      (∑' z : (ℕ × ℕ) × (Fin m → ℕ), if D * p ^ m + (z.1.1 + 2) * (i * p ^ m + z.1.2) <
        v645221 p z.2 then w z.2 else 0) * v333875 p m T := by
    simp only [pow_add]
    exact w150147 (fun z : (ℕ × ℕ) × (Fin m → ℕ) =>
      D * p ^ m + (z.1.1 + 2) * (i * p ^ m + z.1.2) < v645221 p z.2) w
  have w365187 : ∑' x : w937576 p m N, v455516 p m T ^ (v739766 p x.1.2.1 + v739766 p x.1.2.2) =
      ∑' w085426 : (Fin m → ℕ) × (Fin m → ℕ),
        ((N * p ^ m + 1 - (v645221 p w085426.1 + v645221 p w085426.2) : ℕ) : ℝ≥0∞) * (w w085426.1 * w w085426.2) := by
    simp only [pow_add]
    exact w063425 (v645221 p) w (N * p ^ m)
  rw [w285542, w969528]
  refine w814375 hq w019127 w465970 ENNReal.ofReal_ne_top hK
    (w429323 (v645221 p) w ((D + i) * p ^ m) (D * p ^ m) (i * p ^ m)
      (add_mul D i (p ^ m)).symm _ (w937357 p m D i T hp hT hm hi))
    (w773733 hq hT hμ0 hμ w080981) ?_
  rw [w365187]
  exact w464704 (v645221 p) w (N * p ^ m)

end w439130.w286904
