module
public import P.M51399
public import P.M05145
public import P.M93060
public import P.M56492
public import P.M94734

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace w883580.Field.v690086.w993584.w192334

open w357961 w357961.w080701 w903466 w904492 w883580.Field w883580.Field.v690086.w993584

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : w178017 L} {sc : w816080} {g : w566519} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {w743383 w700772 : Type} [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772] {N : ℕ} [NeZero N]
  {w340002 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (w340002 γ)] {C : Type} [Fintype C] [DecidableEq C] {p : v921748 L}
  (D : w196957 w sc g c σ₀ w743383 w700772 N w340002 C p)

theorem w140002 {K : Type} [Field K] {M : w322504.{0} K} (h : w569116 M) (q : K × K) {a : K} (ha : a ≠ 0) :
    h.v892529 (a • q) = h.v892529 q := by
  apply w560912.ext
  funext b
  simp only [w904492.w569116.v892529, w023178.w120855]
  exact w904492.w657597.w407761 _ q ha

theorem w904830 (a k n Or X : ℝ) (ha : a ≠ 0) (hk : k ≠ 0) :
    (a⁻¹ * (k⁻¹ * n)) ^ 2 + (n / (k * a)) ^ 2 - 2 * ((n ^ 2 / k - Or - 0 * X) / (k * a ^ 2)) =
      (2 * Or / k) / a ^ 2 := by
  field_simp
  ring

theorem w713504 {Or : ℝ}
    (hOr : ∀ q, 2 * w346046 sc g ≤ q → (w.res p).v166931 D.cur.D.v565840 OnePoint.infty q ≤ Or) (x : w.W.M.F)
    (hx : w.w937997 sc (D.w696289.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.w696289.τ) (some (.inr ()), D.w696289.τ))
      D.w696289.V x) :
    dist (D.v932159.v892529 OnePoint.infty) (w.w420401 p x) ≤ D.w165681 + √(2 * Or / D.cur.k) / D.w696289.w056814 := by
  set Z := w.res p with w512847
  set h := D.cur.D.v565840 with hh
  set k := D.cur.k with w082246
  set a : ℝ≥0 := D.w696289.w056814.toNNReal with w692773
  have hβ := g.w751549
  have w106705 : g.β ≤ D.w696289.w056814 := D.w696289.w163821
  have w847779 : 0 < D.w696289.w056814 := lt_of_lt_of_le hβ w106705
  have w350021 : (a : ℝ) = D.w696289.w056814 := Real.coe_toNNReal _ w847779.le
  have ha : 0 < a := by rw [← NNReal.coe_pos, w350021]; exact w847779
  have hT : 100 ≤ sc.T := sc.w487912
  have w053627 : 2 ≤ k := by
    have h1 : (2 : ℝ) ≤ sc.T ^ 60 := by
      calc (2 : ℝ) ≤ 100 := by norm_num
        _ ≤ sc.T := hT
        _ = sc.T ^ 1 := (pow_one _).symm
        _ ≤ sc.T ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h2 : (2 : ℝ) ≤ (⌈sc.T ^ 60⌉₊ : ℝ) := h1.trans (Nat.le_ceil _)
    rw [w082246, D.cur.hk]
    exact_mod_cast h2
  have w306636 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  set w285131 : Matrix (Fin 2) (Fin 2) (𝓞 L) := !![0, 1; -1, 0] with w998494
  have w837512 : w285131.det = 1 := by simp [w998494, Matrix.det_fin_two]
  have hgx : w285131.map p.1.ι = w004295 (OnePoint.infty : OnePoint (w637941 p.1.P)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [w998494, w004295]
  have w579418 : w110438 (toF w285131 : Matrix (Fin 2) (Fin 2) L) = (-1 : L) • ((1, 0) : L × L) := by
    simp [w998494, w110438, toF]
  have hoff : D.cur.D.w932892 (w110438 (toF w285131 : Matrix (Fin 2) (Fin 2) L)) := by
    rw [w579418]
    refine ⟨by simp, fun v => ?_⟩
    simp [w904492.v999155.v957874, D.cur.hg v, w025540, toF]
  have w423081 : h.v892529 (w110438 (toF w285131 : Matrix (Fin 2) (Fin 2) L)) = h.v892529 (1, 0) := by
    rw [w579418]; exact w140002 h _ (by norm_num)
  have hR : ∀ v, D.cur.D.R v ≤ D.w696289.R₀ := fun v => (D.cur.hR v).le
  have w154783 : Z.v166931 h OnePoint.infty (max (2 * (D.w696289.R₀ + 3)) (2 * w346046 sc g)) ≤ Or :=
    hOr _ (le_max_right _ _)
  set u : w.W.M.F := (k : ℝ≥0)⁻¹ • h.v892529 (1, 0) with hu
  set Φ := a⁻¹ • Z.w420401 u with hΦ
  have w382985 : a • Φ = Z.w420401 u := by rw [hΦ, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  have he : dist (Z.w420401 ((k : ℝ≥0)⁻¹ • h.v892529 (w110438 (toF w285131 : Matrix (Fin 2) (Fin 2) L)))) (a • Φ) ≤ 0 := by
    rw [w423081, w382985, dist_self]
  have key := w507421.w247868 Z D.cur.D w053627 hR ha w837512 hgx hoff (le_max_left _ _) w154783 he
  rw [w423081] at key
  have w930892 : w225675 Φ = (a : ℝ)⁻¹ * ((k : ℝ)⁻¹ * w225675 (h.v892529 (1, 0))) := by
    rw [hΦ, w903466.w889675, (w507421.w194888 Z u).2, hu, w903466.w889675]
    simp only [NNReal.coe_inv, NNReal.coe_natCast]
  have w303335 : w225675 (Z.w473205 h k a) = w225675 (h.v892529 (1, 0)) / ((k : ℝ) * a) := by
    rw [w507421.w103701, w507421.w596685 Z h (p := ((1, 0) : L × L)) (by simp)]
  rw [w930892, w303335] at key
  have w415429 : dist ((Z.w473205 h k a).v892529 OnePoint.infty) Φ ^ 2 ≤ (2 * Or / k) / (a : ℝ) ^ 2 := by
    exact key.trans (le_of_eq (w904830 (a : ℝ) (k : ℝ) (w225675 (h.v892529 (1, 0))) Or (w225675 (Z.w637387 h))
      (NNReal.coe_pos.2 ha).ne' w306636.ne'))
  have w110546 : dist ((Z.w473205 h k a).v892529 OnePoint.infty) Φ ≤ √(2 * Or / k) / a := by
    have hs : √((2 * Or / k) / (a : ℝ) ^ 2) = √(2 * Or / k) / a := by
      rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (NNReal.coe_nonneg a)]
    rw [← hs, ← abs_of_nonneg (dist_nonneg (x := (Z.w473205 h k a).v892529 OnePoint.infty) (y := Φ))]
    exact Real.abs_le_sqrt w415429
  have hfi : dist ((k : ℝ≥0)⁻¹ • (h.v892529 (1, 0)).w219048) (a • x) ≤ g.β / sc.T ^ 9 := D.cur.w937522 x hx
  have w850081 : |(h.v892529 (1, 0)).v463997| ≤ k * g.β / sc.T ^ 100 := D.cur.mean (1, 0) (by simp)
  have w829029 : dist u ((k : ℝ≥0)⁻¹ • (h.v892529 (1, 0)).w219048) = (k : ℝ)⁻¹ * |(h.v892529 (1, 0)).v463997| := by
    rw [hu, w903466.v039638, dist_comm, v155653.w979750]
    simp
  have w404670 : 0 < sc.T := by linarith
  have w102513 : 0 < sc.T ^ 9 := pow_pos w404670 9
  have w879478 : sc.T ^ 9 ≤ sc.T ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have w960908 : dist u (a • x) ≤ 2 * g.β / sc.T ^ 9 := by
    have h1 := dist_triangle u ((k : ℝ≥0)⁻¹ • (h.v892529 (1, 0)).w219048) (a • x)
    have h2 : (k : ℝ)⁻¹ * |(h.v892529 (1, 0)).v463997| ≤ g.β / sc.T ^ 9 := by
      calc (k : ℝ)⁻¹ * |(h.v892529 (1, 0)).v463997| ≤ (k : ℝ)⁻¹ * (k * g.β / sc.T ^ 100) :=
            mul_le_mul_of_nonneg_left w850081 (inv_nonneg.2 w306636.le)
        _ = g.β / sc.T ^ 100 := by field_simp
        _ ≤ g.β / sc.T ^ 9 := div_le_div_of_nonneg_left hβ.le w102513 w879478
    rw [w829029] at h1
    have : 2 * g.β / sc.T ^ 9 = g.β / sc.T ^ 9 + g.β / sc.T ^ 9 := by ring
    linarith
  have w469865 : dist Φ (Z.w420401 x) ≤ D.w165681 := by
    have h1 : (a : ℝ) * dist Φ (Z.w420401 x) ≤ 2 * g.β / sc.T ^ 9 := by
      rw [← w903466.v039638, w382985, ← w507421.w817772]
      exact (w507421.w429674 Z _ _).trans w960908
    have h2 : (a : ℝ) * dist Φ (Z.w420401 x) ≤ (a : ℝ) * (2 / sc.T ^ 9) := by
      refine h1.trans ?_
      rw [mul_div_assoc', mul_comm (a : ℝ) 2]
      exact div_le_div_of_nonneg_right (by rw [w350021]; linarith) w102513.le
    have h3 := le_of_mul_le_mul_left h2 (NNReal.coe_pos.2 ha)
    refine h3.trans (le_of_eq_of_le rfl ?_)
    unfold w196957.w165681
    have hz : sc.T ^ (-9 : ℤ) = (sc.T ^ 9)⁻¹ := by rw [zpow_neg]; norm_cast
    rw [hz]
    have : 0 < (sc.T ^ 9)⁻¹ := inv_pos.2 w102513
    rw [div_eq_mul_inv]
    linarith
  have hξ : D.v932159 = Z.w473205 h k a := rfl
  have w418967 : w.w420401 p x = Z.w420401 x := rfl
  rw [hξ, w418967, ← w350021]
  calc dist ((Z.w473205 h k a).v892529 OnePoint.infty) (Z.w420401 x)
      ≤ dist ((Z.w473205 h k a).v892529 OnePoint.infty) Φ + dist Φ (Z.w420401 x) := dist_triangle _ _ _
    _ ≤ √(2 * Or / k) / a + D.w165681 := add_le_add w110546 w469865
    _ = D.w165681 + √(2 * Or / k) / a := add_comm _ _

end w883580.Field.v690086.w993584.w192334
