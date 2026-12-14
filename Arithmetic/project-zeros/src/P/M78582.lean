module

public import P.M50414

@[expose] public section

namespace w920300.v850939

open w883580 w883580.Field.v690086

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem w951297 {ι β : Type} [Fintype ι] [Fintype β]
    (a w484959 w910061 w878357 W n e c : ι → ℝ) (pf em ms : β → ℝ)
    {w609625 G T lq w809109 hx CC w450218 β₀ w682469 w305158 Mf E w645653 J : ℝ}
    (hFc : 0 < w609625) (hG : 1 ≤ G) (hhx : 0 < hx) (w491196 : 0 ≤ CC) (hCB : 0 ≤ w450218)
    (w814361 : 0 ≤ β₀) (w195375 : β₀ ≤ 1)
    (ha : ∀ k, 0 ≤ a k) (w860707 : ∀ k, 0 ≤ w484959 k) (hbc : ∀ k, 0 ≤ w910061 k) (hn : ∀ k, 0 ≤ n k)
    (he : ∀ k, 0 ≤ e k) (hc : ∀ k, 0 ≤ c k)
    (w218838 : ∀ k, a k * w484959 k ≤ w609625 ^ 2) (w704109 : ∀ k, w910061 k ≤ w450218 * w484959 k)
    (hML : ∀ k, w878357 k ≤ hx * e k)
    (w982678 : ∑ b, pf b = w609625 ^ 2 * w682469) (hS : ∑ k, a k * (w878357 k * W k) = hx * ∑ b, em b)
    (w763175 : ∑ b, em b = w609625 ^ 2 * w305158 + E) (hE : E ≤ ∑ k, a k * w910061 k * n k * β₀ * e k * G)
    (w374189 : ∑ b, em b * ms b ≤
      w609625 ^ 2 * (w305158 * Mf) + ∑ k, a k * (w484959 k + G ^ 2 * w910061 k) * n k ^ 2 * β₀ ^ 2 * e k)
    (w790653 : w645653 = ∑ k, a k * (w484959 k + w910061 k) * (n k ^ 2 * e k))
    (w202375 : ∑ b, pf b ≤
      (∑ k, a k * (w878357 k * W k * lq + w484959 k * w878357 k * n k ^ 2 * c k) + w809109) / hx -
        lq * ∑ b, em b + ∑ b, (em b * ms b / G + T ^ 2 * em b) + CC * w645653 + J) :
    w682469 ≤ w305158 * Mf / G + T ^ 2 * w305158 +
      ∑ k, (n k ^ 2 * e k * (c k + (1 + w450218) * (CC + G ^ 2)) + G * w450218 * T ^ 2 * n k * e k) +
      (w809109 / hx + J) / w609625 ^ 2 := by
  have w736210 : 0 < G := by linarith
  have w392273 : 0 < w609625 ^ 2 := by positivity
  have w586052 : hx ≠ 0 := hhx.ne'
  have hN : ∑ k, a k * (w878357 k * W k * lq + w484959 k * w878357 k * n k ^ 2 * c k) =
      lq * ∑ k, a k * (w878357 k * W k) + ∑ k, a k * w484959 k * w878357 k * n k ^ 2 * c k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have w651705 : (∑ k, a k * (w878357 k * W k * lq + w484959 k * w878357 k * n k ^ 2 * c k) + w809109) / hx -
      lq * ∑ b, em b = (∑ k, a k * w484959 k * w878357 k * n k ^ 2 * c k) / hx + w809109 / hx := by
    rw [hN, hS]
    field_simp
    ring
  have hsplit : ∑ b, (em b * ms b / G + T ^ 2 * em b) =
      (∑ b, em b * ms b) / G + T ^ 2 * ∑ b, em b := by
    rw [Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]
  have habc : ∀ k, a k * w910061 k ≤ w450218 * w609625 ^ 2 := fun k => by
    linarith [mul_le_mul_of_nonneg_left (w704109 k) (ha k), mul_le_mul_of_nonneg_left (w218838 k) hCB]
  have hP : ∀ k, 0 ≤ n k ^ 2 * e k := fun k => mul_nonneg (pow_nonneg (hn k) 2) (he k)
  have hR : (∑ k, a k * w484959 k * w878357 k * n k ^ 2 * c k) / hx ≤ w609625 ^ 2 * ∑ k, n k ^ 2 * e k * c k := by
    rw [div_le_iff₀ hhx, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    have h1 : 0 ≤ a k * w484959 k := mul_nonneg (ha k) (w860707 k)
    have h2 : 0 ≤ n k ^ 2 * c k := mul_nonneg (pow_nonneg (hn k) 2) (hc k)
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hML k) h1) h2
    have h4 := mul_le_mul_of_nonneg_right (w218838 k) (mul_nonneg (mul_nonneg hhx.le (he k)) h2)
    linarith [h3, h4]
  have w626430 : 1 + G ^ 2 * w450218 ≤ (1 + w450218) * G ^ 2 * G := by
    have g2 : 1 ≤ G ^ 2 := by nlinarith
    have w731638 : G ^ 2 ≤ G ^ 2 * G := le_mul_of_one_le_right (by positivity) hG
    linarith [mul_le_mul_of_nonneg_left w731638 hCB]
  have w115858 : (∑ k, a k * (w484959 k + G ^ 2 * w910061 k) * n k ^ 2 * β₀ ^ 2 * e k) / G ≤
      w609625 ^ 2 * ∑ k, (1 + w450218) * G ^ 2 * (n k ^ 2 * e k) := by
    rw [div_le_iff₀ w736210, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    have hX : a k * (w484959 k + G ^ 2 * w910061 k) ≤ w609625 ^ 2 * (1 + G ^ 2 * w450218) := by
      linarith [w218838 k, mul_le_mul_of_nonneg_left (habc k) (sq_nonneg G)]
    have w966046 : 0 ≤ a k * (w484959 k + G ^ 2 * w910061 k) :=
      mul_nonneg (ha k) (add_nonneg (w860707 k) (mul_nonneg (sq_nonneg G) (hbc k)))
    have w117257 : β₀ ^ 2 ≤ 1 := by nlinarith
    have s1 := mul_le_mul_of_nonneg_left w117257 (mul_nonneg w966046 (hP k))
    have s2 := mul_le_mul_of_nonneg_right hX (hP k)
    have w624511 := mul_le_mul_of_nonneg_left w626430 (mul_nonneg w392273.le (hP k))
    linarith [s1, s2, w624511]
  have w745764 : T ^ 2 * E ≤ w609625 ^ 2 * ∑ k, G * w450218 * T ^ 2 * n k * e k := by
    refine (mul_le_mul_of_nonneg_left hE (sq_nonneg T)).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hQ : 0 ≤ T ^ 2 * n k * e k * G :=
      mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg T) (hn k)) (he k)) w736210.le
    have q := mul_le_mul_of_nonneg_right (habc k) hQ
    have r := mul_le_mul_of_nonneg_left w195375 (mul_nonneg (mul_nonneg (ha k) (hbc k)) hQ)
    linarith [q, r]
  have w473917 : CC * w645653 ≤ w609625 ^ 2 * ∑ k, CC * (1 + w450218) * (n k ^ 2 * e k) := by
    rw [w790653, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hY : a k * (w484959 k + w910061 k) ≤ w609625 ^ 2 * (1 + w450218) := by linarith [w218838 k, habc k]
    have := mul_le_mul_of_nonneg_right hY (mul_nonneg w491196 (hP k))
    linarith [this]
  have w055178 : (∑ b, em b * ms b) / G ≤ w609625 ^ 2 * (w305158 * Mf / G) +
      (∑ k, a k * (w484959 k + G ^ 2 * w910061 k) * n k ^ 2 * β₀ ^ 2 * e k) / G := by
    calc (∑ b, em b * ms b) / G
        ≤ (w609625 ^ 2 * (w305158 * Mf) + ∑ k, a k * (w484959 k + G ^ 2 * w910061 k) * n k ^ 2 * β₀ ^ 2 * e k) / G :=
          (div_le_div_iff_of_pos_right w736210).mpr w374189
      _ = _ := by ring
  have hsum : ∑ k, n k ^ 2 * e k * c k + ∑ k, (1 + w450218) * G ^ 2 * (n k ^ 2 * e k) +
      ∑ k, G * w450218 * T ^ 2 * n k * e k + ∑ k, CC * (1 + w450218) * (n k ^ 2 * e k) =
      ∑ k, (n k ^ 2 * e k * (c k + (1 + w450218) * (CC + G ^ 2)) + G * w450218 * T ^ 2 * n k * e k) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have w182475 := congrArg (fun s => w609625 ^ 2 * s) hsum
  have hl := w202375
  rw [w651705, hsplit, w763175] at hl
  have w137697 : w609625 ^ 2 * w682469 ≤ w609625 ^ 2 * (w305158 * Mf / G + T ^ 2 * w305158 +
      ∑ k, (n k ^ 2 * e k * (c k + (1 + w450218) * (CC + G ^ 2)) + G * w450218 * T ^ 2 * n k * e k)) +
      (w809109 / hx + J) := by
    rw [← w982678]
    linarith [hl, hR, w055178, w115858, w745764, w473917, w182475]
  rw [← sub_le_iff_le_add', le_div_iff₀ w392273]
  linarith [w137697]

theorem w956183 (D : w939313 F) (e : ι → F) (he : Function.Injective e)
    (w501155 : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ) {w162143 K0 K : ℕ} {η β₀ x h lq w473844 CC w450218 δ w809109 : ℝ}
    (w112801 : w929261 D w162143 K0 η β₀) (hx : 1 < x) (hK : (K : ℝ) * η = Real.log x)
    (hs : ∀ k, start k + w162143 ≤ K) (hh : 0 < h) (w686387 : 0 ≤ w473844) (w491196 : 0 ≤ CC) (hCB : 0 ≤ w450218)
    (hδ : 0 ≤ δ) (hnum : ∀ k, 1 ≤ num k)
    (w375737 : ∀ k, D.Q (num k) * D.w176945 (num k) ≤ Fintype.card F)
    (hB : ∀ k, (D.w708367 (num k) : ℝ) ≤ w450218 * D.w176945 (num k))
    (w202375 : ∑ b, w417772 (w761053 L) K0 (Real.log x)
             (w986280 L η (w275428 D e num) (fun n => start n.1) (w464526 L D num w501155 w162143) b) ≤
        (∑ k, (Fintype.card F * D.Q (num k) : ℕ) *
            (w443879 h η K (start k) w162143 *
                (∑ ν : Fin (D.w176945 (num k)) ⊕ Fin (D.w708367 (num k)), ∑ τ' : L ≃ₐ[ℚ] L,
                  w189047.wt (w189047.w225257 (w154273 L (D.g (num k)) (D.g' (num k)) (w501155 k) ν τ'))
                    η (num k) 0 w162143) * lq +
              D.w176945 (num k) * w443879 h η K (start k) w162143 * (num k : ℝ) ^ 2 *
                (w473844 * Real.log (num k) + δ * Real.log x)) + w809109) / (h * x) -
          lq * ∑ b, w917169 (Real.log x)
            (w986280 L η (w275428 D e num) (fun n => start n.1) (w464526 L D num w501155 w162143) b) +
          ∑ b, (w917169 (Real.log x)
              (w986280 L η (w275428 D e num) (fun n => start n.1) (w464526 L D num w501155 w162143) b) *
              v296260 (Real.log x)
                (w986280 L η (w275428 D e num) (fun n => start n.1) (w464526 L D num w501155 w162143) b) /
                Fintype.card (L ≃ₐ[ℚ] L) +
            Real.log x ^ 2 * w917169 (Real.log x)
              (w986280 L η (w275428 D e num) (fun n => start n.1) (w464526 L D num w501155 w162143) b)) +
          CC * ∑ n : w351597 D num, (num n.1 : ℝ) ^ 2 * Real.exp (-((start n.1 : ℝ) * η)) +
          Fintype.card (w544783 D num) / Real.sqrt x) :
    w417772 (w761053 L) K0 (Real.log x) (w521461 L D w162143 η w501155 num start) ≤
      w917169 (Real.log x) (w521461 L D w162143 η w501155 num start) *
          v296260 (Real.log x) (w521461 L D w162143 η w501155 num start) / Fintype.card (L ≃ₐ[ℚ] L) +
        Real.log x ^ 2 * w917169 (Real.log x) (w521461 L D w162143 η w501155 num start) +
        ∑ k, ((num k : ℝ) ^ 2 * Real.exp (-((start k : ℝ) * η)) *
            (w473844 * Real.log (num k) + δ * Real.log x +
              (1 + w450218) * (CC + Fintype.card (L ≃ₐ[ℚ] L) ^ 2)) +
          Fintype.card (L ≃ₐ[ℚ] L) * w450218 * Real.log x ^ 2 * num k *
            Real.exp (-((start k : ℝ) * η))) +
        (w809109 / (h * x) + Fintype.card (w544783 D num) / Real.sqrt x) / (Fintype.card F : ℝ) ^ 2 := by
  have hxpos : 0 < x := by linarith
  have hT : 0 ≤ Real.log x := (Real.log_pos hx).le
  have w814361 : 0 ≤ β₀ := le_trans (mul_nonneg (Nat.cast_nonneg _) w112801.w890138.le) w112801.w599225
  have hFc : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hG : (1 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := Nat.one_le_cast.mpr Fintype.card_pos
  obtain ⟨E, -, w525367, w507802⟩ := w690123 L D e he w501155 num start w112801 hT
  refine w951297
    (fun k => ((Fintype.card F * D.Q (num k) : ℕ) : ℝ)) (fun k => (D.w176945 (num k) : ℝ))
    (fun k => (D.w708367 (num k) : ℝ)) (fun k => w443879 h η K (start k) w162143)
    (fun k => ∑ ν : Fin (D.w176945 (num k)) ⊕ Fin (D.w708367 (num k)), ∑ τ' : L ≃ₐ[ℚ] L,
      w189047.wt (w189047.w225257 (w154273 L (D.g (num k)) (D.g' (num k)) (w501155 k) ν τ')) η (num k) 0 w162143)
    (fun k => (num k : ℝ)) (fun k => Real.exp (-((start k : ℝ) * η)))
    (fun k => w473844 * Real.log (num k) + δ * Real.log x)
    (fun b => w417772 (w761053 L) K0 (Real.log x) (w986280 L η (w275428 D e num) (fun n => start n.1) (w464526 L D num w501155 w162143) b))
    (fun b => w917169 (Real.log x) (w986280 L η (w275428 D e num) (fun n => start n.1) (w464526 L D num w501155 w162143) b)) (fun b => v296260 (Real.log x) (w986280 L η (w275428 D e num) (fun n => start n.1) (w464526 L D num w501155 w162143) b))
    (E := E) hFc hG (mul_pos hh hxpos) w491196 hCB w814361 w112801.w254236
    (fun k => Nat.cast_nonneg _) (fun k => Nat.cast_nonneg _) (fun k => Nat.cast_nonneg _)
    (fun k => Nat.cast_nonneg _) (fun k => (Real.exp_pos _).le) ?_ ?_ hB ?_
    (w137659 L D e he w501155 num start w112801 (w761053 L)) ?_ w507802 ?_ ?_ ?_ w202375
  · intro k
    exact add_nonneg (mul_nonneg w686387 (Real.log_nonneg (Nat.one_le_cast.mpr (hnum k))))
      (mul_nonneg hδ hT)
  · intro k
    have h1 : Fintype.card F * D.Q (num k) * D.w176945 (num k) ≤ Fintype.card F ^ 2 := by
      rw [mul_assoc, sq]
      exact Nat.mul_le_mul_left _ (w375737 k)
    exact_mod_cast h1
  · intro k
    unfold w443879
    have hxe : x = Real.exp ((K : ℝ) * η) := by rw [hK, Real.exp_log hxpos]
    rw [hxe, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hh.le
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) w162143) w112801.w890138.le]
  · rw [w832494 L D e w501155 num start w112801 (T := Real.log x), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hw := fun (a : F) (r : Fin (D.Q (num k))) =>
      w436598 L D w501155 num start (h := h) w112801 hxpos hK hs k a r
    conv_rhs => rw [Finset.mul_sum]; enter [2, a]; rw [Finset.mul_sum]
    simp only [← hw, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  · refine w525367.trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
    push_cast
    ring
  · refine (w904592 L D e he w501155 num start w112801 hT).trans (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring
  · rw [w380038 D num start η]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring

end w920300.v850939
