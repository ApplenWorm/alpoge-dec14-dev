module
public import P.M51399
public import P.M05145
public import P.M36251
public import P.M56492
public import P.M25131
public import P.M20194
public import P.M94734

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace w883580.Field.v690086.w993584.w317626

open w357961 w357961.w080701 w903466 w904492 w883580.Field w883580.Field.v690086.w993584

theorem w201591 {t a X N e ε k Or s : ℝ} (ht : 0 ≤ t) (ha : 0 < a) (hk : 0 < k) (hX : 0 ≤ X)
    (hN : 0 ≤ N) (w631487 : |N / k - a * X| ≤ ε) (he : e ≤ ε) (h1 : 3 * ε ≤ a * s) (h2 : 2 * ε ^ 2 ≤ a ^ 2 * s) :
    t * X ^ 2 - t * (X + 1) * s - t * Or / (k * a ^ 2) ≤ t * (N ^ 2 / k - Or - e * N) / (k * a ^ 2) := by
  set F := N / k with hF
  have hF0 : 0 ≤ F := div_nonneg hN hk.le
  obtain ⟨hl, hu⟩ := abs_le.mp w631487
  have w913887 : 0 ≤ a * X := mul_nonneg ha.le hX
  have hsq : (a * X) ^ 2 - 3 * ε * (a * X) - 2 * ε ^ 2 ≤ F ^ 2 - ε * F := by
    nlinarith [mul_nonneg w913887 (by linarith : 0 ≤ F - a * X + ε), sq_nonneg (F - a * X - ε / 2), sq_nonneg ε]
  have heF : F ^ 2 - ε * F ≤ F ^ 2 - e * F := by nlinarith [mul_nonneg hF0 (sub_nonneg.mpr he)]
  have h3 : 3 * ε * (a * X) ≤ a * s * (a * X) := mul_le_mul_of_nonneg_right h1 w913887
  have w137697 : a ^ 2 * (X ^ 2 - (X + 1) * s) ≤ F ^ 2 - e * F := by nlinarith
  have heq : t * (N ^ 2 / k - Or - e * N) / (k * a ^ 2) = t * (F ^ 2 - e * F) / a ^ 2 - t * Or / (k * a ^ 2) := by
    rw [hF]; field_simp; ring
  have hleft : t * X ^ 2 - t * (X + 1) * s = t * (a ^ 2 * (X ^ 2 - (X + 1) * s)) / a ^ 2 := by
    field_simp
  rw [heq, hleft]
  have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left w137697 ht) (sq_nonneg a)
  linarith

theorem w864833 {β a T : ℝ} (hβ : 0 < β) (w524668 : β ≤ a) (hT : 100 ≤ T) :
    3 * (β / T ^ 9 + β / T ^ 100) ≤ a * T ^ (-8 : ℤ) ∧ 2 * (β / T ^ 9 + β / T ^ 100) ^ 2 ≤ a ^ 2 * T ^ (-8 : ℤ) := by
  have w404670 : 0 < T := by linarith
  have w857782 : 1 ≤ T := by linarith
  have ha : 0 < a := lt_of_lt_of_le hβ w524668
  rw [show (-8 : ℤ) = -((8 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
  set u := (T ^ 8)⁻¹ with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ w857782)
  have w004267 : β / T ^ 9 = β * u / T := by rw [hu]; field_simp
  have w822322 : β / T ^ 9 ≤ a * u / 100 := by
    rw [w004267, div_le_div_iff₀ w404670 (by norm_num)]
    have : β * 100 ≤ a * T := mul_le_mul w524668 hT (by norm_num) ha.le
    nlinarith
  have w715732 : β / T ^ 100 ≤ β / T ^ 9 :=
    div_le_div_of_nonneg_left hβ.le (by positivity) (pow_le_pow_right₀ w857782 (by norm_num))
  have hε0 : 0 ≤ β / T ^ 9 + β / T ^ 100 := by positivity
  have hε : β / T ^ 9 + β / T ^ 100 ≤ a * u / 50 := by linarith
  have hau : 0 ≤ a * u := by positivity
  refine ⟨by linarith, ?_⟩
  have hsq : (β / T ^ 9 + β / T ^ 100) ^ 2 ≤ (a * u / 50) ^ 2 := pow_le_pow_left₀ hε0 hε 2
  have w391890 : u ^ 2 ≤ u := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left w391890 (sq_nonneg a)]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : w178017 L} {sc : w816080} {g : w566519} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {w743383 w700772 : Type} [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772] {N : ℕ} [NeZero N]
  {w340002 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (w340002 γ)] {C : Type} [Fintype C] [DecidableEq C] {p : v921748 L}
  (D : w196957 w sc g c σ₀ w743383 w700772 N w340002 C p)

theorem w800323 {Or : ℝ}
    (hOr : ∀ q, 2 * w346046 sc g ≤ q → (w.res p).v166931 D.cur.D.v565840 OnePoint.infty q ≤ Or) (x : w.W.M.F)
    (hx : w.w937997 sc (D.w696289.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.w696289.τ) (some (.inr ()), D.w696289.τ))
      D.w696289.V x)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.w696289.w056814) :
    t * w225675 (w.w420401 p x) ^ 2 - t * (w225675 (w.w420401 p x) + 1) * sc.T ^ (-8 : ℤ) - t * Or / (D.cur.k * D.w696289.w056814 ^ 2) ≤
      w628217.v748064 OnePoint.infty (t • w.w420401 p x) D.v932159 := by
  have hβ : 0 < g.β := g.w751549
  have w106705 : 0 < D.w696289.w056814 := lt_of_lt_of_le hβ D.w696289.w163821
  have ha₀ : ((D.w696289.w056814.toNNReal : ℝ≥0) : ℝ) = D.w696289.w056814 := Real.coe_toNNReal _ w106705.le
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w578897 : (1 : ℝ) < sc.T ^ 60 := one_lt_pow₀ (by linarith) (by norm_num)
  have hk : 2 ≤ D.cur.k := by
    rw [D.cur.hk]; exact Nat.lt_ceil.mpr (by exact_mod_cast w578897)
  have w942730 : (0 : ℝ) < D.cur.k := by exact_mod_cast (by omega : 0 < D.cur.k)
  set w656176 : Matrix (Fin 2) (Fin 2) (𝓞 L) := !![0, 1; -1, 0] with hgm
  have w557112 : w656176.det = 1 := by simp [hgm, Matrix.det_fin_two]
  have hgx : w656176.map p.1.ι = w004295 (OnePoint.infty : OnePoint (w637941 p.1.P)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hgm, w004295]
  have hz : w110438 (toF w656176 : Matrix (Fin 2) (Fin 2) L) = (-1, 0) := by
    simp [hgm, w110438, toF]
  have hoff : D.cur.D.w932892 (w110438 (toF w656176 : Matrix (Fin 2) (Fin 2) L)) := by
    rw [hz]
    refine ⟨by simp, fun v => ?_⟩
    simp [w904492.v999155.v957874, D.cur.hg v, toF, w025540]
  have hR : ∀ v, D.cur.D.R v ≤ D.w696289.R₀ := fun v => (D.cur.hR v).le
  have w094685 : 2 * (D.w696289.R₀ + 3) ≤ max (2 * (D.w696289.R₀ + 3)) (2 * w346046 sc g) := le_max_left _ _
  have w423175 : 2 * w346046 sc g ≤ max (2 * (D.w696289.R₀ + 3)) (2 * w346046 sc g) := le_max_right _ _
  have w669565 : t ≤ D.w696289.w056814.toNNReal := by rw [← NNReal.coe_le_coe, ha₀]; exact ht
  have key := (w.res p).w091330 (Φ := w.w420401 p x) D.cur.D hk hR D.w696289.w056814.toNNReal w557112 hgx hoff w094685
    (hOr _ w423175) le_rfl w669565
  have hf : D.cur.D.v565840.v892529 (w110438 (toF w656176 : Matrix (Fin 2) (Fin 2) L)) = D.cur.D.v565840.v892529 (1, 0) := by
    rw [hz, show ((-1 : L), (0 : L)) = (-1 : L) • ((1 : L), (0 : L)) by simp,
      w883580.w017031 D.cur.D _ (by norm_num)]
  have w713276 : ((1 : L), (0 : L)) ≠ 0 := by simp
  have w441161 : w225675 ((w.res p).w637387 D.cur.D.v565840) = w225675 (D.cur.D.v565840.v892529 (1, 0)) := (w.res p).w596685 _ w713276
  rw [hf, w441161, ha₀] at key
  have hinf := D.cur.w937522 x hx
  have w850081 := D.cur.mean (1, 0) w713276
  have w629873 : (((D.cur.k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (D.cur.k : ℝ)⁻¹ := by simp
  have w110546 : dist ((D.cur.k : ℝ≥0)⁻¹ • D.cur.D.v565840.v892529 (1, 0)) ((D.cur.k : ℝ≥0)⁻¹ • (D.cur.D.v565840.v892529 (1, 0)).w219048) ≤
      g.β / sc.T ^ 100 := by
    rw [w903466.v039638, w629873, dist_comm, w357961.w080701.v155653.w979750, inv_mul_le_iff₀ w942730]
    calc _ ≤ D.cur.k * g.β / sc.T ^ 100 := w850081
      _ = _ := by ring
  have hd : dist ((D.cur.k : ℝ≥0)⁻¹ • D.cur.D.v565840.v892529 (1, 0)) (D.w696289.w056814.toNNReal • x) ≤
      g.β / sc.T ^ 9 + g.β / sc.T ^ 100 := by
    have := dist_triangle ((D.cur.k : ℝ≥0)⁻¹ • D.cur.D.v565840.v892529 (1, 0))
      ((D.cur.k : ℝ≥0)⁻¹ • (D.cur.D.v565840.v892529 (1, 0)).w219048) (D.w696289.w056814.toNNReal • x)
    linarith
  have he1 : dist ((w.res p).w420401 ((D.cur.k : ℝ≥0)⁻¹ • D.cur.D.v565840.v892529 (1, 0))) (D.w696289.w056814.toNNReal • w.w420401 p x) ≤
      g.β / sc.T ^ 9 + g.β / sc.T ^ 100 := by
    have hs : D.w696289.w056814.toNNReal • w.w420401 p x = (w.res p).w420401 (D.w696289.w056814.toNNReal • x) :=
      ((w.res p).w817772 _ _).symm
    rw [hs]
    exact (v166225.w586893 w.tov166225 p _ _).trans hd
  have hx0 : w225675 x = w225675 (w.w420401 p x) := (v166225.w194888 w.tov166225 p x).2.symm
  have w631487 : |w225675 (D.cur.D.v565840.v892529 (1, 0)) / D.cur.k - D.w696289.w056814 * w225675 (w.w420401 p x)| ≤
      g.β / sc.T ^ 9 + g.β / sc.T ^ 100 := by
    have h0 := abs_dist_sub_le ((D.cur.k : ℝ≥0)⁻¹ • D.cur.D.v565840.v892529 (1, 0)) (D.w696289.w056814.toNNReal • x) 0
    have e1 : dist ((D.cur.k : ℝ≥0)⁻¹ • D.cur.D.v565840.v892529 (1, 0)) 0 = w225675 (D.cur.D.v565840.v892529 (1, 0)) / D.cur.k := by
      change w225675 ((D.cur.k : ℝ≥0)⁻¹ • D.cur.D.v565840.v892529 (1, 0)) = _
      rw [w903466.w889675, w629873]; ring
    have e2 : dist (D.w696289.w056814.toNNReal • x) 0 = D.w696289.w056814 * w225675 (w.w420401 p x) := by
      change w225675 (D.w696289.w056814.toNNReal • x) = _
      rw [w903466.w889675, ha₀, hx0]
    rw [e1, e2] at h0
    exact h0.trans hd
  obtain ⟨h1, h2⟩ := w864833 hβ D.w696289.w163821 hT
  refine le_trans ?_ key
  exact w201591 t.2 w106705 w942730 (w603083 _) (w603083 _) w631487 he1 h1 h2

end w883580.Field.v690086.w993584.w317626
