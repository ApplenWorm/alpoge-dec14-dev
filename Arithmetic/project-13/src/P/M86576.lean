import P.M34000
import P.M87814

section

noncomputable section
namespace w439130.v274497
open Polynomial w439130.One w439130.v262029.w988133.v625783

namespace w986796

section Values
variable {L : Type} [Field L] (w : AbsoluteValue L ℝ) {q : ℕ}

theorem w296730 [CharZero L] (hC : w317294) (hw : IsNonarchimedean w) (hq : q.Prime)
    (hwq : w (q : L) < 1) {r : ℚ} (hr : ¬ q ∣ r.den) : w (r : L) ≤ 1 := by
  rw [Rat.cast_def, map_div₀, hC L w q r.den hq hw hwq hr, div_one]
  exact hw.apply_intCast_le_one (by simp) (by simp) (fun a => w.map_neg a)

theorem v598451 (hC : w317294) (hw : IsNonarchimedean w) (hq : q.Prime)
    (hwq : w (q : L) < 1)
    {m : ℕ} (hm : m < q) : w (m.factorial : L) = 1 :=
  hC L w q _ hq hw hwq fun h => absurd (hq.dvd_factorial.mp h) (by omega)

theorem w722693 [CharZero L] (hC : w317294) (hw : IsNonarchimedean w)
    (hq : q.Prime)
    (hwq : w (q : L) < 1) {N : ℝ} (hN : 1 < N) {ρ : L} (hρ : w ρ ≤ 1) {a₀ y₀ a₁ y₁ : L} {w986238 f : ℚ}
    (w284325 : ¬ q ∣ w986238.den) (hf : ¬ q ∣ f.den) (hyx : w y₀ ≤ w (a₀ + y₀)) (ha : w a₀ = N ^ (-(w986238 : ℝ)))
    (hy : w y₀ = N ^ (-(f : ℝ))) (w110581 : w (a₁ / a₀ - ρ * w986238) < 1) (w403120 : w (y₁ / y₀ - ρ * f) < 1) :
    ∃ e : ℚ, ¬ q ∣ e.den ∧ w (a₀ + y₀) = N ^ (-(e : ℝ)) ∧
        w ((a₁ + y₁) / (a₀ + y₀) - ρ * e) < 1 := by
  have w595136 : (0 : ℝ) < N := one_pos.trans hN
  have ha0 : a₀ ≠ 0 := fun h => by
    rw [h, map_zero] at ha; exact (Real.rpow_pos_of_pos w595136 _).ne' ha.symm
  have hy0 : y₀ ≠ 0 := fun h => by
    rw [h, map_zero] at hy; exact (Real.rpow_pos_of_pos w595136 _).ne' hy.symm
  have hx0 : a₀ + y₀ ≠ 0 := fun h => by
    rw [h, map_zero] at hyx; exact (w.pos hy0).not_ge hyx
  have hax : w a₀ ≤ w (a₀ + y₀) := by
    have h := hw (a₀ + y₀) (-y₀)
    rw [add_neg_cancel_right, w.map_neg] at h
    exact h.trans (max_le le_rfl hyx)
  have key : ∀ e : L, (a₁ + y₁) / (a₀ + y₀) - ρ * e =
      a₀ / (a₀ + y₀) * (a₁ / a₀ - ρ * w986238) + y₀ / (a₀ + y₀) * (y₁ / y₀ - ρ * f) +
        ρ * (a₀ / (a₀ + y₀) * (w986238 - e) + y₀ / (a₀ + y₀) * (f - e)) := by
    intro e
    field_simp
    ring
  have hu : w (a₀ / (a₀ + y₀)) ≤ 1 := by rw [map_div₀]; exact div_le_one_of_le₀ hax (w.nonneg _)
  have w573381 : w (y₀ / (a₀ + y₀)) ≤ 1 := by rw [map_div₀]; exact div_le_one_of_le₀ hyx (w.nonneg _)
  have hdiff : ∀ r s : ℚ, ¬ q ∣ r.den → ¬ q ∣ s.den → w ((r : L) - s) ≤ 1 := fun r s hr hs => by
    rw [sub_eq_add_neg]
    exact (hw _ _).trans (max_le (w296730 w hC hw hq hwq hr)
      (by rw [w.map_neg]; exact w296730 w hC hw hq hwq hs))
  have three : ∀ s t u : L, w s < 1 → w t < 1 → w u < 1 → w (s + t + u) < 1 := fun s t u hs ht hu =>
    (hw _ _).trans_lt (max_lt ((hw _ _).trans_lt (max_lt hs ht)) hu)
  rcases hax.lt_or_eq with hlt | heq
  · have w754174 : w y₀ = w (a₀ + y₀) := le_antisymm hyx (by
      rcases le_max_iff.mp (hw a₀ y₀) with h | h
      exacts [absurd h hlt.not_ge, h])
    have hu' : w (a₀ / (a₀ + y₀)) < 1 := by rw [map_div₀]; exact (div_lt_one (w.pos hx0)).mpr hlt
    refine ⟨f, hf, by rw [← w754174]; exact hy, ?_⟩
    rw [key, sub_self, mul_zero, add_zero]
    refine three _ _ _ (w149502.v724632 w hu w110581) (w149502.v724632 w w573381 w403120)
      (w149502.v724632 w hρ ?_)
    rw [mul_comm]
    exact w149502.v724632 w (hdiff w986238 f w284325 hf) hu'
  · refine ⟨w986238, w284325, by rw [← heq]; exact ha, ?_⟩
    rw [key, sub_self, mul_zero, zero_add]
    refine three _ _ _ (w149502.v724632 w hu w110581) (w149502.v724632 w w573381 w403120)
      (w149502.v724632 w hρ ?_)
    rcases hyx.lt_or_eq with hylt | w754174
    · have hv' : w (y₀ / (a₀ + y₀)) < 1 := by rw [map_div₀]; exact (div_lt_one (w.pos hx0)).mpr hylt
      rw [mul_comm]
      exact w149502.v724632 w (hdiff f w986238 hf w284325) hv'
    · have hfe : N ^ (-(f : ℝ)) = N ^ (-(w986238 : ℝ)) := by rw [← hy, ← ha, w754174, heq]
      have h := congrArg (Real.logb N) hfe
      rw [Real.logb_rpow w595136 hN.ne', Real.logb_rpow w595136 hN.ne', neg_inj] at h
      have h' : f = w986238 := by exact_mod_cast h
      rw [h', sub_self, mul_zero, map_zero]
      exact one_pos

end Values

end w986796

open w986796 w149502 in
theorem w930935 : w986796 := by
  intro hC hB hU hT w415848 hP h2 w513829 L _ _ _ w q n N ρ hq hnq hw hwq hN hρ ih g hg hd w718680 w890153 x hx hx0
  have w595136 : (0 : ℝ) < N := one_pos.trans hN
  have w240261 : ∀ s ∈ v446644 (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0 := fun s hs => (w718680 s hs).1
  obtain ⟨a, ha, hy, hyx, hyb, hcz, w144612⟩ := hP L w n g x hg hd w240261 hx
  have w960052 := w777681 hg hd
  have hA : a ≠ 0 → ∃ e : ℚ, ¬ q ∣ e.den ∧ w (PowerSeries.coeff 0 a) = N ^ (-(e : ℝ)) ∧
      w (w285178 a - ρ * e) < 1 := fun ha0 =>
    ih _ w960052.1 w960052.2 (fun s hs => w718680 s (w992315 hs))
      (fun s hs => w890153 s (w992315 hs)) a (ha.resolve_left ha0) ha0
  have w076856 : ∀ k ≤ n + 1, (hasseDeriv k g).eval a ≠ 0 → ∃ e : ℚ, ¬ q ∣ e.den ∧
      w (PowerSeries.coeff 0 ((hasseDeriv k g).eval a)) = N ^ (-(e : ℝ)) ∧
      w (w285178 ((hasseDeriv k g).eval a) - ρ * e) < 1 := by
    intro k hk hc0
    rcases hk.lt_or_eq with hk | rfl
    · by_cases ha0 : a = 0
      · rw [ha0, w750153] at hc0 ⊢
        obtain ⟨e, he1, w441559⟩ := w890153 _ (w632130 g (by omega)) hc0
        refine ⟨e, by simpa using hq.ne_one, ?_, by simpa using w441559⟩
        rw [he1, ← Real.rpow_intCast]
        push_cast
        rfl
      · have w171211 := w991546 n k g
        exact ih _ w171211.1 w171211.2 (fun s hs => w718680 s (w682891 (by omega) hs))
          (fun s hs => w890153 s (w682891 (by omega) hs)) _
              (w144612 ha0 k (by omega)) hc0
    · refine ⟨0, by simpa using hq.ne_one, ?_, ?_⟩ <;> simp [w150434 hg hd, w285178]
  rcases hy with hy0 | hy1
  · rw [sub_eq_zero.mp hy0] at hx0 ⊢
    exact hA hx0
  set y := x - a with w198322
  have w974775 : x = a + y := by rw [w198322]; ring
  obtain ⟨hsum, w560890⟩ := hT L g a y (by rw [← w974775]; exact hx) hy1 hcz
  rw [hd] at hsum w560890
  have w000881 : ∀ (p : (PowerSeries L)[X]) (b : PowerSeries L),
      (p.map PowerSeries.constantCoeff).eval (PowerSeries.coeff 0 b) =
          PowerSeries.coeff 0 (p.eval b) := by
    intro p b
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, eval_map,
      eval₂_at_apply]
  have hy₀ : PowerSeries.coeff 0 y = PowerSeries.coeff 0 x - PowerSeries.coeff 0 a := map_sub _ _ _
  obtain ⟨w417284, w779249, hgx, w965006, w568790⟩ := w415848 L w (g.map PowerSeries.constantCoeff)
      (PowerSeries.coeff 0 x)
    (PowerSeries.coeff 0 a) (by rw [w000881, hx, map_zero]) (fun h => hy1 (by rw [hy₀, h, sub_self]))
    (fun b hb => by rw [← hy₀]; exact hyb b hb)
  set G := (g.map PowerSeries.constantCoeff).comp
    (C (PowerSeries.coeff 0 a) + C (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) * X) with hG
  have w944467 : G.natDegree ≤ n + 1 := by
    refine natDegree_comp_le.trans ?_
    have h1 : (g.map PowerSeries.constantCoeff).natDegree ≤ n + 1 := natDegree_map_le.trans hd.le
    have h2 : (C (PowerSeries.coeff 0 a) + C
        (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) * X).natDegree ≤ 1 := by
      compute_degree
    simpa using Nat.mul_le_mul h1 h2
  have w418823 : ∀ k, G.coeff k = PowerSeries.coeff 0
      ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k := by
    intro k
    rw [w568790 k, hasseDeriv_map, w000881, hy₀]
  have hG' : (derivative G).eval 1 = ∑ i ∈ Finset.range (n + 1 + 1),
      (i : L) * (PowerSeries.coeff 0 ((hasseDeriv i g).eval a) * PowerSeries.coeff 0 y ^ i) := by
    rw [w282303 w944467]
    simp_rw [w418823]
  have w651327 : ∑ i ∈ Finset.range (n + 1 + 1),
      (i : L) * (PowerSeries.coeff 0 ((hasseDeriv i g).eval a) * PowerSeries.coeff 0
          y ^ i) ≠ 0 := by
    rw [← hG', w779249]
    exact mul_ne_zero (fun h => hy1 (by rw [hy₀, h])) hgx
  have w706942 : ∀ k ≤ n + 1, w (PowerSeries.coeff 0
      ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k) ≤
      w (∑ i ∈ Finset.range (n + 1 + 1),
        (i : L) * (PowerSeries.coeff 0 ((hasseDeriv i g).eval a) * PowerSeries.coeff 0 y ^ i)) := by
    intro k _
    have h := (hB L w G (n + 1) k w944467 w417284 w965006).2 hw
    rwa [v598451 w hC hw hq hwq hnq, inv_one, one_mul, w418823, hG'] at h
  have hE : ∀ k, ∃ e : ℚ, k ≤ n + 1 → PowerSeries.coeff 0 ((hasseDeriv k g).eval a) ≠ 0 →
      ¬ q ∣ e.den ∧
      w (PowerSeries.coeff 0 ((hasseDeriv k g).eval a)) = N ^ (-(e : ℝ)) ∧
      w (w285178 ((hasseDeriv k g).eval a) - ρ * e) < 1 := by
    intro k
    by_cases h : k ≤ n + 1 ∧ PowerSeries.coeff 0 ((hasseDeriv k g).eval a) ≠ 0
    · obtain ⟨e, he⟩ := w076856 k h.1 (fun h0 => h.2 (by rw [h0, map_zero]))
      exact ⟨e, fun _ _ => he⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose e he using hE
  have htop : PowerSeries.coeff 0 ((hasseDeriv (n + 1) g).eval a) = 1 := by
    simp [w150434 hg hd]
  obtain ⟨f, hf1, hf2⟩ := h2 L w q (n + 1) N
      (fun k => PowerSeries.coeff 0 ((hasseDeriv k g).eval a)) e
    (PowerSeries.coeff 0 y) hq hnq hw hN hy1 (by rw [htop]; exact one_ne_zero) hsum
    (fun k hk w532320 => ⟨(he k hk w532320).1, (he k hk w532320).2.1⟩)
  have w157770 : ∀ k ≤ n + 1, PowerSeries.coeff 0
      ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k ≠ 0 →
      ¬ q ∣ (e k).den ∧ w (PowerSeries.coeff 0
          ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k) =
        N ^ (-((e k + k * f : ℚ) : ℝ)) ∧
            w (w285178 ((hasseDeriv k g).eval a) - ρ * (e k : L)) < 1 := by
    intro k hk w333658
    obtain ⟨h1, h2, h3⟩ := he k hk (left_ne_zero_of_mul w333658)
    refine ⟨h1, ?_, h3⟩
    rw [map_mul, map_pow, h2, hf2, ← Real.rpow_natCast, ← Real.rpow_mul w595136.le, ← Real.rpow_add w595136]
    congr 1
    push_cast
    ring
  have w403120 := w513829 L w q (n + 1) N ρ (w285178 y)
    (fun k => PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k)
    (fun k => w285178 ((hasseDeriv k g).eval a)) e f hq hw hwq hN hρ hf1 hsum w651327 w706942 w157770 w560890
  by_cases ha0 : a = 0
  · rw [w974775, ha0, zero_add]
    exact ⟨f, hf1, hf2, w403120⟩
  obtain ⟨w986238, w117360, w851269, w728570⟩ := hA ha0
  have hyx' : w (PowerSeries.coeff 0 y) ≤ w (PowerSeries.coeff 0 a + PowerSeries.coeff 0 y) := by
    rw [← map_add, ← w974775]; exact hyx
  obtain ⟨ex, h1, h2, h3⟩ := w722693 w hC hw hq hwq hN hρ (a₁ := PowerSeries.coeff 1 a)
    (y₁ := PowerSeries.coeff 1 y) w117360 hf1 hyx' w851269 hf2 w728570 w403120
  refine ⟨ex, h1, by rw [w974775, map_add]; exact h2, ?_⟩
  rw [w285178, w974775, map_add, map_add]
  exact h3

end w439130.v274497
