module

public import P.M88703
public import P.M23067
import P.M67432
import P.M67128
import P.M07097
import P.M88122
import P.M99878
import P.M59505
import P.M10674
import P.M89781
import P.M26091
import P.M54562

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300

open w883580 w357961 w357961.w080701 w903466

variable {w : w883580.w178017}

namespace v477383

variable {Γ : Type} [Fintype Γ]

theorem w228739 (y : w889322 w Γ) (X₀ : w131897 → Γ) (w640087 : w369767 X₀) {R D o : ℝ}
    (h : w.v090508 (y.Y X₀) R D o) : v542217 y R D o := by
  intro X hX
  obtain ⟨g, rfl⟩ := w369767.conj w640087 hX
  obtain ⟨u, hu, hd⟩ := h
  rw [← y.eqv g X₀ w640087]
  refine ⟨g • u, IsRat.g w.w727006 hu g, ?_⟩
  rw [_root_.dist_smul]
  exact hd

theorem w083436 {k : ℕ} (hk : 0 < k) {ν : Fin k → ℤ} (hν : Function.Injective ν) {t : ℝ≥0}
    (ht : 1 ≤ t) {R₀ : ℕ} {z : Fin k → w889322 w Γ} {R D o : ℝ} (h : ∀ v, v542217 (z v) R D o)
    (hR : t * (R + o) + 4 ≤ R₀) (X₀ : w131897 → Γ) (w640087 : w369767 X₀) :
    ∃ (w882505 : Fin k → w.A.M.F) (hz : ∀ v, w904492.w327685 (w882505 v) R₀),
      (∀ v, w.A.w152852 (w882505 v)) ∧ (∀ v, w.d.D (w882505 v) ≤ t * D) ∧
      (∀ v, dist (w882505 v) (t • (z v).Y X₀) ≤ t * o + 4) ∧
      ∀ pt : ℤ × ℤ, w318935 ν pt →
        v542217 (w482450 hν pt t R₀ z) (R₀ / t + o + 5 / t)
          (w.d.D ((w480057 hν w882505 R₀ hz).v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ))) / (k * t)) (o + 10 / t) := by
  classical
  have hm : v296260 (w.A.M.Sub Unit) = 1 := w280452 w.A
  have w038255 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have w846707 : (0 : ℝ) < t := lt_of_lt_of_le one_pos w038255
  have w532320 : (0 : ℝ) < k := by exact_mod_cast hk
  have w666504 : (0 : ℝ) < k * t := mul_pos w532320 w846707
  have hu0 : ∀ v, ∃ u : w.A.M.F, IsRat w.d u R D ∧ dist u ((z v).Y X₀) ≤ o := fun v => h v X₀ w640087
  choose u hu hud using hu0
  have ho : 0 ≤ o := le_trans dist_nonneg (hud ⟨0, hk⟩)
  have hto : (0 : ℝ) ≤ t * o := mul_nonneg t.2 ho
  have w307251 : (t : ℝ) * R + 2 * 1 ≤ R₀ := by nlinarith
  have hr : ∀ v, ∃ y' : w.A.M.F, w.A.w152852 y' ∧ w510657 y' 1 (t * R + 2 * 1) ∧ w.d.D y' ≤ t * D ∧
      dist y' (t • u v) ≤ 2 * 1 ∧ |y'.v463997| ≤ 2 * 1 := by
    intro v
    obtain ⟨y', h1, h2, h3, h4, h5, -, -⟩ := w483996.w905795 w.w727006 ((hu v).smul w.w727006 t) one_pos
    exact ⟨y', h1, h2, h3, h4, h5⟩
  choose w882505 hfin w113729 hD hdu w850081 using hr
  have w833458 : ∀ v, w904492.w327685 (w882505 v) R₀ := by
    intro v
    obtain ⟨m1, w066881, w894543⟩ := w113729 v
    refine ⟨fun a => by simpa using m1 a, ?_, ?_⟩
    · apply top_unique
      rw [← w066881]
      exact (w882505 v).anti (by linarith)
    · apply w894543
      push_cast
      linarith
  have w409173 : ∀ v, (w882505 v).v311397 (R₀ : ℝ≥0) = w882505 v := by
    intro v
    obtain ⟨m1, w066881, w894543⟩ := w113729 v
    apply w560912.ext
    funext a
    rw [w560912.w664324]
    split_ifs with h1 h2
    · symm
      apply top_unique
      rw [← w066881]
      exact (w882505 v).anti (by push_cast at h1; linarith)
    · rfl
    · symm
      apply w894543
      push_cast at h2
      linarith
  have w441784 : ∀ v, dist (w882505 v) (t • (z v).Y X₀) ≤ t * o + 2 := by
    intro v
    calc dist (w882505 v) (t • (z v).Y X₀) ≤ dist (w882505 v) (t • u v) + dist (t • u v) (t • (z v).Y X₀) :=
          dist_triangle _ _ _
      _ ≤ 2 * 1 + t * o := by
          rw [w357961.w903466.v039638]
          exact add_le_add (hdu v) (mul_le_mul_of_nonneg_left (hud v) t.2)
      _ = t * o + 2 := by ring
  have w000056 : ∀ v, dist (w882505 v) (w904492.w381057 R₀ (t • (z v).Y X₀)) ≤ t * o + 3 := by
    intro v
    set x := t • (z v).Y X₀ with hx
    have e1 : dist (x.v311397 (R₀ : ℝ≥0)) (w904492.w381057 R₀ x) ≤ 1 := by
      have h1 := w560912.w756577 (δ := 1) (θ := 0) one_pos (x.v311397 (R₀ : ℝ≥0))
      rw [hm, Real.sqrt_one, mul_one] at h1
      exact h1
    have e2 : dist (w882505 v) (x.v311397 (R₀ : ℝ≥0)) ≤ dist (w882505 v) x := by
      calc dist (w882505 v) (x.v311397 (R₀ : ℝ≥0)) = dist ((w882505 v).v311397 (R₀ : ℝ≥0)) (x.v311397 (R₀ : ℝ≥0)) := by
            rw [w409173 v]
        _ ≤ dist (w882505 v) x := by simpa using (w560912.w743507 (R₀ : ℝ≥0)).dist_le_mul (w882505 v) x
    calc dist (w882505 v) (w904492.w381057 R₀ x) ≤ dist (w882505 v) (x.v311397 (R₀ : ℝ≥0)) + dist (x.v311397 (R₀ : ℝ≥0)) (w904492.w381057 R₀ x) :=
          dist_triangle _ _ _
      _ ≤ (t * o + 2) + 1 := add_le_add (e2.trans (w441784 v)) e1
      _ = t * o + 3 := by ring
  refine ⟨w882505, w833458, hfin, hD, fun v => (w441784 v).trans (by linarith), fun pt w167635 => ?_⟩
  obtain ⟨hg, hoff⟩ := w167635
  have hcop : IsCoprime pt.1 pt.2 := Int.isCoprime_iff_gcd_eq_one.mpr hg
  have w325487 : ∀ v, w004295 (ν v) 0 0 * pt.1 + w004295 (ν v) 0 1 * pt.2 ≠ 0 := by
    intro v h'
    apply hoff v
    simp [w004295] at h'
    linarith
  set E := w480057 hν w882505 R₀ w833458 with hE
  have w114994 : E.w932892 (v385319 pt) :=
    w192740 (fun v => w734484 (ν v)) (w318072 hν) hcop w325487 w882505 R₀ w833458
  have w190203 : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := w114994.1
  have hF : E.v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ)) = E.v892529 ((pt.1 : ℚ), (pt.2 : ℚ)) := w904492.v999155.w775319 E w114994
  have w549770 : w.A.w152852 (E.v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ))) := by
    rw [hF]
    exact v746865.w893040 E hfin _
  have w181890 : (E.w492462 : ℝ) = k * R₀ := w101984 _ _ _ w882505 R₀ w833458
  have w617340 : w032032 (E.v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ))) (k * R₀) := by
    rw [← w181890]
    exact w165265 (w904492.v999155.w093978 E w190203)
  have w375760 : |(E.v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ))).v463997| ≤ 2 * k := by
    rw [w904492.v999155.w818702 E w190203]
    calc |∑ v, (E.z v).v463997| ≤ ∑ v, |(E.z v).v463997| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v : Fin k, (2 : ℝ) := Finset.sum_le_sum fun v _ => by
          have := w850081 v
          exact le_trans this (by norm_num)
      _ = 2 * k := by simp [mul_comm]
  set ξ : ℝ≥0 := ((k : ℝ≥0) * t)⁻¹ with hξ
  have w577141 : (ξ : ℝ) = ((k : ℝ) * t)⁻¹ := by
    rw [hξ]
    push_cast
    ring
  have w775088 := (IsRat.w219048 w.w727006 w549770 w617340).smul w.w727006 ξ
  apply w228739 _ X₀ w640087
  refine ⟨ξ • (E.v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ))).w219048, w775088.mono ?_ ?_, ?_⟩
  · rw [w577141]
    have h1 : ((k : ℝ) * t)⁻¹ * (k * R₀ + |(E.v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ))).v463997|) ≤
        ((k : ℝ) * t)⁻¹ * (k * R₀ + 2 * k) :=
      mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr w666504.le)
    have h2 : ((k : ℝ) * t)⁻¹ * (k * R₀ + 2 * k) = R₀ / t + 2 / t := by
      field_simp
    have h3 : (0 : ℝ) ≤ 3 / t := by positivity
    have h4 : (R₀ : ℝ) / t + o + 5 / t = R₀ / t + 2 / t + (o + 3 / t) := by ring
    rw [h4]
    linarith
  · apply le_of_eq
    rw [w577141, div_eq_inv_mul]
  · show dist (ξ • (E.v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ))).w219048)
      (ξ • ((w143472 hν t R₀ z X₀).v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ))).w219048) ≤ o + 10 / t
    rw [w357961.w903466.v039638]
    have w110546 := w904492.w477901 E (w143472 hν t R₀ z X₀) rfl ((pt.1 : ℚ), (pt.2 : ℚ)) w190203
    have w469865 : ∑ v, dist (E.z v) ((w143472 hν t R₀ z X₀).z v) ≤ k * (t * o + 3) := by
      calc _ ≤ ∑ _v : Fin k, ((t : ℝ) * o + 3) := Finset.sum_le_sum fun v _ => w000056 v
        _ = k * (t * o + 3) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have w999239 := w560912.w473092 hm (E.v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ)))
      ((w143472 hν t R₀ z X₀).v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ)))
    have h5 : ((k : ℝ) * t)⁻¹ * (k * (t * o + 3)) = o + 3 / t := by
      field_simp
    have w911673 : (3 : ℝ) / t ≤ 10 / t := div_le_div_of_nonneg_right (by norm_num) w846707.le
    calc (ξ : ℝ) * dist _ _ ≤ ((k : ℝ) * t)⁻¹ * (k * (t * o + 3)) := by
          rw [w577141]
          exact mul_le_mul_of_nonneg_left (w999239.trans (w110546.trans w469865)) (inv_nonneg.mpr w666504.le)
      _ ≤ o + 10 / t := by rw [h5]; linarith

end v477383

end w920300
