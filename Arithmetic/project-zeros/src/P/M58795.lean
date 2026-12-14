module
public import P.M97185
public import P.M40657
public import P.M47964
public import P.M36251
public import P.M93060
public import P.M94734

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace w920300.v705012
open w357961 w357961.w080701 w903466 w904492 w883580 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w196957

variable {w : w178017 L} {sc : w816080} {g : w566519} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {w743383 w700772 : Type} [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772] {N : ℕ} [NeZero N]
  {w340002 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (w340002 γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : v916385 w.toExt} {p : v921748 L}
  {S : w379801 w.tov166225 cp p} (D : w196957 w sc g c σ₀ w743383 w700772 N w340002 C S)

variable {D}

theorem w350803 : D.v932159.v201174 ≤ (D.cur.k * D.w696289.D₁ + D.cur.err) / (D.cur.k * D.w696289.w056814) := by
  have hA : 0 ≤ D.w696289.w056814 := le_trans g.w751549.le D.w696289.w163821
  have h1 := S.res.w463502 D.cur.D.v565840 D.cur.k D.w696289.w056814.toNNReal
  rw [Real.coe_toNNReal _ hA] at h1
  exact h1.trans (div_le_div_of_nonneg_right D.cur.w350803 (by positivity))

variable (D) in
theorem w732946 (q : L × L) (hq : q ≠ 0) (x : w.W.M.F)
    (hd : dist (((D.cur.k : ℝ≥0))⁻¹ • (D.cur.D.v565840.v892529 q).w219048) (D.w696289.w056814.toNNReal • x) ≤ g.β / sc.T ^ 9) :
    w225675 D.v932159 ^ 2 ≤ w225675 (S.v040221 x) ^ 2 + (w225675 (S.v040221 x) + 1) * sc.T ^ (-8 : ℤ) := by
  have hξ : w225675 D.v932159 = w225675 (D.cur.D.v565840.v892529 q) / ((D.cur.k : ℝ) * (D.w696289.w056814.toNNReal : ℝ)) := by
    rw [w196957.v932159, w507421.w103701, w507421.w596685 _ _ hq]
  have w418967 : w225675 (S.v040221 x) = w225675 x := (S.res.w194888 x).2
  rw [hξ, w418967]
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have hβ : 0 < g.β := g.w751549
  have w106705 : g.β ≤ D.w696289.w056814 := D.w696289.w163821
  have w671926 : 0 < D.w696289.w056814 := lt_of_lt_of_le hβ w106705
  have w539986 : ((D.w696289.w056814.toNNReal : ℝ)) = D.w696289.w056814 := Real.coe_toNNReal _ w671926.le
  have hk : (1 : ℝ) ≤ D.cur.k := by
    rw [D.cur.hk]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have w404670 : 0 < sc.T := by linarith
  have h1 : w225675 (((D.cur.k : ℝ≥0))⁻¹ • (D.cur.D.v565840.v892529 q).w219048) ≤ w225675 (D.w696289.w056814.toNNReal • x) + g.β / sc.T ^ 9 := by
    unfold w225675
    have h2 := dist_triangle (((D.cur.k : ℝ≥0))⁻¹ • (D.cur.D.v565840.v892529 q).w219048) (D.w696289.w056814.toNNReal • x) 0
    linarith
  rw [w903466.w889675, w903466.w889675, w539986] at h1
  push_cast at h1
  have hsq : w225675 (D.cur.D.v565840.v892529 q) ≤ w225675 (D.cur.D.v565840.v892529 q).w219048 + |(D.cur.D.v565840.v892529 q).v463997| := by
    unfold w225675
    rw [← w357961.w080701.v155653.w979750 (W := w.W) (D.cur.D.v565840.v892529 q)]
    have := dist_triangle (D.cur.D.v565840.v892529 q) (D.cur.D.v565840.v892529 q).w219048 0
    rw [dist_comm (D.cur.D.v565840.v892529 q) (D.cur.D.v565840.v892529 q).w219048] at this
    linarith
  have hF0 : 0 ≤ w225675 (D.cur.D.v565840.v892529 q) := dist_nonneg
  have hm := D.cur.mean q hq
  rw [w539986]
  have hc0 : 0 ≤ w225675 (D.cur.D.v565840.v892529 q).w219048 := dist_nonneg
  have w143865 : 0 ≤ w225675 x := dist_nonneg
  generalize w225675 (D.cur.D.v565840.v892529 q) = F at hsq hF0 ⊢
  generalize w225675 (D.cur.D.v565840.v892529 q).w219048 = c at hsq h1 hc0
  generalize (D.cur.D.v565840.v892529 q).v463997 = μ at hsq hm
  generalize w225675 x = n at h1 w143865 ⊢
  generalize (D.cur.k : ℝ) = K at hk h1 hm ⊢
  generalize D.w696289.w056814 = A at w106705 w671926 h1 ⊢
  have hK0 : 0 < K := by linarith
  have he0 : 0 < (sc.T ^ 9)⁻¹ := by positivity
  have w669172 : sc.T ^ (-8 : ℤ) = sc.T * (sc.T ^ 9)⁻¹ := by
    rw [zpow_neg, zpow_ofNat]; field_simp
  have he1 : (sc.T ^ 9)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have w531877 : g.β / sc.T ^ 9 ≤ A * (sc.T ^ 9)⁻¹ := by
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right w106705 he0.le
  have w943402 : g.β / sc.T ^ 100 ≤ A * (sc.T ^ 9)⁻¹ :=
    le_trans (div_le_div_of_nonneg_left hβ.le (by positivity)
      (pow_le_pow_right₀ (by linarith) (by norm_num))) w531877
  generalize (sc.T ^ 9)⁻¹ = e at he0 w669172 he1 w531877 w943402
  have hc1 : c ≤ K * A * (n + e) := by
    have h3 : c = K * (K⁻¹ * c) := by field_simp
    rw [h3]
    have h4 : K⁻¹ * c ≤ A * (n + e) := by nlinarith
    calc K * (K⁻¹ * c) ≤ K * (A * (n + e)) := mul_le_mul_of_nonneg_left h4 hK0.le
      _ = K * A * (n + e) := by ring
  have hμ1 : |μ| ≤ K * A * e := by
    calc |μ| ≤ K * g.β / sc.T ^ 100 := hm
      _ = K * (g.β / sc.T ^ 100) := by ring
      _ ≤ K * (A * e) := mul_le_mul_of_nonneg_left w943402 hK0.le
      _ = K * A * e := by ring
  have hS : 0 < K * A := by positivity
  rw [div_pow, div_le_iff₀ (by positivity), w669172]
  have hu : F ^ 2 ≤ (K * A) ^ 2 * (n + 2 * e) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hF0 (by nlinarith) 2
  have w036682 : (n + 2 * e) ^ 2 ≤ n ^ 2 + (n + 1) * (sc.T * e) := by
    nlinarith [mul_le_mul_of_nonneg_right hT (by positivity : 0 ≤ n * e),
      mul_le_mul_of_nonneg_right hT he0.le]
  nlinarith [mul_le_mul_of_nonneg_left w036682 (by positivity : 0 ≤ (K * A) ^ 2)]

theorem w075954 (u : 𝓞 L) (hu : ∀ v', D.w696289.τ • u ≠ (D.cur.cN v' : 𝓞 L))
    (hh : Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2) (V₀ : w131897 → 𝓞 L) (w846249 : Loc V₀)
    (hpr : v780494 (fun o => V₀ o ≠ D.w696289.V none o + u * D.w696289.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.w937997 sc D.w696289.a (fun α => α.elim V₀ fun γ => w.w623945 1 (D.w696289.U γ)) x) :
    w225675 D.v932159 ^ 2 ≤ w225675 (S.v040221 x) ^ 2 + (w225675 (S.v040221 x) + 1) * sc.T ^ (-8 : ℤ) := by
  have hq : ((((D.w696289.τ • u : 𝓞 L)) : L), (1 : L)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  exact D.w732946 _ hq x (D.cur.w414014 u hu hh V₀ w846249 hpr x hx)

theorem w008731 (x : w.W.M.F)
    (hx : w.w937997 sc (D.w696289.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.w696289.τ) (some (.inr ()), D.w696289.τ)) D.w696289.V x) :
    w225675 D.v932159 ^ 2 ≤ w225675 (S.v040221 x) ^ 2 + (w225675 (S.v040221 x) + 1) * sc.T ^ (-8 : ℤ) := by
  have hq : ((1 : L), (0 : L)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)
  exact D.w732946 _ hq x (D.cur.w937522 x hx)

end w196957

end w920300.v705012
