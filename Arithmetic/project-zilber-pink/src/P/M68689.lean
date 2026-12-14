module
public import P.M85044
public import P.M55225
public import P.M32847
public import P.M08997
public import P.M83406
public import P.M79814
public import P.M80787
public import P.M20613
public import P.M54693
public import P.M69642

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace w883580.Field.w696189.w098341.w486722.w431407
open w357961

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

namespace w328819

theorem w719816 {k : ℕ} (E : h.w555175 k) (e : ℕ) : h.W.v968609 (E.w915440 e) := by
  unfold w904492.v999155.w915440
  exact w904492.w327440.w259242 fun v =>
    v747052.v968609.map _ (w904492.w689281.w739496 fun _ => (E.fin v).2 _)

theorem w435840 {ι κ : Type} (t : Matrix κ ι ℤ) {N : ℝ} (hN : 0 ≤ N) (ht : w027489 (w837720 ℚ t) N) :
    w027489 (v675756 h.b (toF (tov129527 t : Matrix κ ι (𝓞 L)) : Matrix κ ι L)) N := by
  intro p q
  have e1 : (toF (tov129527 t : Matrix κ ι (𝓞 L)) : Matrix κ ι L) p.1 q.1 = ((t p.1 q.1 : ℤ) : L) := by
    simp [toF, tov129527]
  simp only [v675756, e1]
  rw [← zsmul_eq_mul, map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  split_ifs
  · simpa using ht p.1 q.1
  · simpa using hN

theorem w278094 {k : ℕ} (E : h.w555175 k) (e e' : ℕ) :
    h.A.v918804 (v675756 h.ω (tov129527 (w272062.w017790 e e') : Matrix _ _ (𝓞 L)))
        (h.e _ (v747052.Sub.v361912 fun _ : Fin (e' - e + 1) => E.w915440 e)) / Fintype.card h.D ≤
      ((e' - e + 1 : ℕ) : ℝ) * -h.w445346 (E.w915440 e) +
        (2 * w894435 (e * (e' - e + 1) + e') +
          2 * (((e * (e' - e + 1) : ℕ) : ℝ) + (e' : ℝ)) * Real.log (Fintype.card h.D)) := by
  have hG := w719816 h E e
  have hS : h.W.v968609 (v747052.Sub.v361912 fun _ : Fin (e' - e + 1) => E.w915440 e) := w929122 h _ fun _ => hG
  have hN := w435840 h (w272062.w017790 e e') zero_le_one (w272062.w596688 e e')
  have w573381 := h.toExt.w101234 _ hS (tov129527 (w272062.w017790 e e') : Matrix _ _ (𝓞 L)) one_pos hN
  have hk := h.toExt.w587097 _ (v747052.v968609.inf hS (v747052.v968609.comap
    (toF (tov129527 (w272062.w017790 e e') : Matrix _ _ (𝓞 L)) : Matrix _ _ L) (v747052.v968609.bot _)))
  have hi := h.toExt.w587097 _ (v747052.v968609.map
    (toF (tov129527 (w272062.w017790 e e') : Matrix _ _ (𝓞 L)) : Matrix _ _ L) hS)
  have hpi := w718780 h (fun _ : Fin (e' - e + 1) => E.w915440 e) fun _ => hG
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hpi
  simp only [Real.log_one, mul_zero, zero_add, Fintype.card_prod, Fintype.card_fin] at w573381
  rw [hpi] at w573381
  linarith

theorem w708025 {m : ℕ} {n H : ℝ} (hm1 : 1 ≤ (m : ℝ)) (hm : (m : ℝ) ≤ 4 * n ^ 2) (hn : 1 ≤ n) (hH : 1 ≤ H) :
    w894435 m ≤ 3 * (m : ℝ) * Real.log (2 * H * n) := by
  unfold w894435
  have w271595 : 0 < 2 * (m : ℝ) := by linarith
  have hn2 : n ^ 2 ≤ n ^ 3 := by nlinarith
  have w691000 : n ≤ H * n := by nlinarith
  have w852491 : n ^ 3 ≤ (H * n) ^ 3 := pow_le_pow_left₀ (by linarith) w691000 3
  have hb : 2 * (m : ℝ) ≤ (2 * H * n) ^ 3 := by
    have : (2 * H * n) ^ 3 = 8 * (H * n) ^ 3 := by ring
    rw [this]; nlinarith
  have hl := Real.log_le_log w271595 hb
  rw [Real.log_pow] at hl
  push_cast at hl
  have hm0 : (0 : ℝ) ≤ m := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hl hm0]

theorem w379049 {x e ld S w435135 m w538682 : ℝ} (hx : 1 ≤ x) (he1 : 1 ≤ e) (w441559 : e ≤ 2 * x) (w760782 : 0 ≤ ld)
    (hS : 0 ≤ S) (w859586 : 1 / 2 ≤ w435135) (hm : m = e * (2 * x + 1) + (e + 2 * x)) (w575453 : w538682 ≤ 3 * m * w435135) :
    2 * w538682 + 2 * m * ld ≤ (24 + 16 * ld) * (x + 1) * (S + (x + 1) ^ 2 * w435135) := by
  set n := x + 1 with hn
  have hn1 : 1 ≤ n := by linarith
  have w220255 : m ≤ 4 * n ^ 2 := by rw [hm]; nlinarith
  have hm0 : 0 ≤ m := by rw [hm]; nlinarith
  have w007632 : 0 ≤ w435135 := by linarith
  have h1 : 2 * w538682 ≤ 24 * n ^ 2 * w435135 := by nlinarith [mul_le_mul_of_nonneg_right w220255 w007632]
  have h2 : 2 * m * ld ≤ 8 * n ^ 2 * ld := by nlinarith [mul_le_mul_of_nonneg_right w220255 w760782]
  have w282191 : n ^ 2 ≤ n ^ 3 := by nlinarith
  have h3 : 24 * n ^ 2 * w435135 ≤ 24 * n ^ 3 * w435135 := by nlinarith [mul_le_mul_of_nonneg_right w282191 w007632]
  have h4 : 8 * n ^ 2 * ld ≤ 16 * ld * n ^ 3 * w435135 := by
    have a : n ^ 2 * ld ≤ n ^ 3 * ld := mul_le_mul_of_nonneg_right w282191 w760782
    have b : 0 ≤ n ^ 3 * ld := by positivity
    nlinarith [mul_le_mul_of_nonneg_left w859586 b]
  have h5 : (24 + 16 * ld) * n ^ 3 * w435135 ≤ (24 + 16 * ld) * n * (S + n ^ 2 * w435135) := by
    have c0 : 0 ≤ (24 + 16 * ld) * n := by positivity
    have : (24 + 16 * ld) * n * (S + n ^ 2 * w435135) = (24 + 16 * ld) * n * S + (24 + 16 * ld) * n ^ 3 * w435135 := by
      ring
    rw [this]
    nlinarith [mul_nonneg c0 hS]
  nlinarith

end w328819

open w328819 in
theorem w198104 : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.w555175 k) (e : ℕ), 1 ≤ e → e ≤ 2 * E.w492462 →
    h.A.v918804 (v675756 h.ω (tov129527 (w272062.w017790 e (e + 2 * E.w492462)) : Matrix _ _ (𝓞 L)))
        (h.e _ (v747052.Sub.v361912 fun _ : Fin (e + 2 * E.w492462 - e + 1) => E.w915440 e)) / Fintype.card h.D ≤
      w877549 h c E 1 := by
  obtain ⟨c0, hc0, hg⟩ := w773698 h
  have w760782 : 0 ≤ Real.log (Fintype.card h.D) := Real.log_natCast_nonneg _
  refine ⟨2 * max 1 c0 + (24 + 16 * Real.log (Fintype.card h.D)), by positivity,
    fun {k} E e he1 w441559 => ?_⟩
  have w359813 := w278094 h E e (e + 2 * E.w492462)
  have hc : e + 2 * E.w492462 - e + 1 = 2 * E.w492462 + 1 := by omega
  have w513829 : ((e + 2 * E.w492462 - e + 1 : ℕ) : ℝ) = 2 * (E.w492462 : ℝ) + 1 := by rw [hc]; push_cast; ring
  have hK : (((e * (e + 2 * E.w492462 - e + 1) : ℕ) : ℝ) + ((e + 2 * E.w492462 : ℕ) : ℝ)) =
      (e : ℝ) * (2 * E.w492462 + 1) + ((e : ℝ) + 2 * E.w492462) := by rw [hc]; push_cast; ring
  have hM : ((e * (e + 2 * E.w492462 - e + 1) + (e + 2 * E.w492462) : ℕ) : ℝ) =
      (e : ℝ) * (2 * E.w492462 + 1) + ((e : ℝ) + 2 * E.w492462) := by rw [← hK]; push_cast; ring
  rw [w513829, hK] at w359813
  have hR : 1 ≤ E.w492462 := by omega
  have hx : (1 : ℝ) ≤ E.w492462 := by exact_mod_cast hR
  have w689903 : (1 : ℝ) ≤ e := by exact_mod_cast he1
  have w855628 : (e : ℝ) ≤ 2 * E.w492462 := by exact_mod_cast w441559
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have h2 : (2 : ℝ) ≤ 2 * E.H * ((E.w492462 : ℝ) + 1) := by nlinarith
  have w859586 : 1 / 2 ≤ Real.log (2 * E.H * ((E.w492462 : ℝ) + 1)) := by
    have := Real.log_le_log (by norm_num) h2
    have := Real.log_two_gt_d9
    linarith
  have hm1 : (1 : ℝ) ≤ ((e * (e + 2 * E.w492462 - e + 1) + (e + 2 * E.w492462) : ℕ) : ℝ) := by
    rw [hM]; nlinarith
  have w220255 : ((e * (e + 2 * E.w492462 - e + 1) + (e + 2 * E.w492462) : ℕ) : ℝ) ≤ 4 * ((E.w492462 : ℝ) + 1) ^ 2 := by
    rw [hM]; nlinarith
  have w575453 := w708025 hm1 w220255 (by linarith) hH
  rw [hM] at w575453
  have w592248 := w379049 hx w689903 w855628 w760782 (w293266 h E) w859586 rfl w575453
  have w152636 := hg E e he1 w441559
  have hcop := w602961 h (c := c0) E (Hp := 1) le_rfl
  have w632629 : (0 : ℝ) ≤ 2 * (E.w492462 : ℝ) + 1 := by positivity
  have hmul := mul_le_mul_of_nonneg_left w152636 w632629
  rw [← w468070]
  have hb : w877549 h (24 + 16 * Real.log (Fintype.card h.D)) E 1 =
      (24 + 16 * Real.log (Fintype.card h.D)) * ((E.w492462 : ℝ) + 1) *
        (∑ v, h.v319926 (E.z v) + ((E.w492462 : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.w492462 : ℝ) + 1))) := by
    unfold w877549; simp
  rw [hb]
  linarith

end w883580.Field.w696189.w098341.w486722.w431407
