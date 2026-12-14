module

public import P.M59365
import P.M67128
import P.M07097
import P.M88122
import P.M99878
import P.M59505
import P.M10674
import P.M89781

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w121671

open w883580 w357961 w357961.w080701 w903466
open v477383

variable {w : w883580.w178017}

theorem w133277 {u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R A : ℕ} (hA : R ≤ A)
    (hu : w032032 u (R / t)) : (t • u).v311397 (A : ℝ≥0) = t • u := by
  have w846707 : (0 : ℝ) < t := by exact_mod_cast ht
  have hRA : (R : ℝ) ≤ A := by exact_mod_cast hA
  obtain ⟨h1, h2⟩ := hu
  apply w560912.ext
  funext a
  rw [w560912.w664324, w560912.w927538 (ne_of_gt ht)]
  split_ifs with c1 c2
  · symm
    apply top_unique
    rw [← h1]
    apply u.anti
    push_cast at c1
    rw [div_le_iff₀ w846707, neg_mul, div_mul_cancel₀ _ w846707.ne']
    linarith
  · rfl
  · symm
    apply h2
    push_cast at c2
    exact div_lt_div_of_pos_right (by linarith) w846707

theorem w891106 {y u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R R' : ℕ} (w181890 : R ≤ R') {o : ℝ}
    (hu : w032032 u (R / t)) (hud : dist u y ≤ o) :
    dist (w904492.w381057 R (t • y)) (w904492.w381057 R' (t • y)) ≤ 2 * (t * o) + 2 := by
  have hm : v296260 (w.A.M.Sub Unit) = 1 := w280452 w.A
  have hxu : dist (t • y) (t • u) ≤ t * o := by
    rw [w357961.w903466.v039638, dist_comm]
    exact mul_le_mul_of_nonneg_left hud t.2
  have w316332 : dist ((t • y).v311397 (R : ℝ≥0)) (w904492.w381057 R (t • y)) ≤ 1 := by
    have h1 := w560912.w756577 (δ := 1) (θ := 0) one_pos ((t • y).v311397 (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have w279555 : dist ((t • y).v311397 (R' : ℝ≥0)) (w904492.w381057 R' (t • y)) ≤ 1 := by
    have h1 := w560912.w756577 (δ := 1) (θ := 0) one_pos ((t • y).v311397 (R' : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c1 : dist ((t • y).v311397 (R : ℝ≥0)) (t • u) ≤ t * o := by
    have h := (w560912.w743507 (R : ℝ≥0)).dist_le_mul (t • y) (t • u)
    rw [w133277 ht le_rfl hu] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hxu
  have c2 : dist ((t • y).v311397 (R' : ℝ≥0)) (t • u) ≤ t * o := by
    have h := (w560912.w743507 (R' : ℝ≥0)).dist_le_mul (t • y) (t • u)
    rw [w133277 ht w181890 hu] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hxu
  have cc : dist ((t • y).v311397 (R : ℝ≥0)) ((t • y).v311397 (R' : ℝ≥0)) ≤ 2 * (t * o) := by
    have := dist_triangle ((t • y).v311397 (R : ℝ≥0)) (t • u) ((t • y).v311397 (R' : ℝ≥0))
    rw [dist_comm (t • u)] at this
    linarith
  have h4 := dist_triangle4 (w904492.w381057 R (t • y)) ((t • y).v311397 (R : ℝ≥0)) ((t • y).v311397 (R' : ℝ≥0))
    (w904492.w381057 R' (t • y))
  linarith [dist_comm (w904492.w381057 R (t • y)) ((t • y).v311397 (R : ℝ≥0))]

theorem w218889 {Γ : Type} [Fintype Γ] {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    {pt : ℤ × ℤ} (w167635 : w318935 ν pt) (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) {R R' : ℕ} (w181890 : R ≤ R')
    (z : Fin k → w889322 w Γ) {o : ℝ} (hz : ∀ v, w790130 (z v) (R / t) o) :
    w623087 (w482450 hν pt t R z) (w482450 hν pt t R' z) (4 * o + 4 / t) := by
  classical
  intro X hX
  have hm : v296260 (w.A.M.Sub Unit) = 1 := w280452 w.A
  have w846707 : (0 : ℝ) < t := by exact_mod_cast ht
  have w532320 : (0 : ℝ) < k := by exact_mod_cast hk
  have w666504 : (0 : ℝ) < k * t := mul_pos w532320 w846707
  have hu0 : ∀ v, ∃ u : w.A.M.F, w032032 u (R / t) ∧ dist u ((z v).Y X) ≤ o := fun v => hz v X hX
  choose u hu hud using hu0
  have ho : 0 ≤ o := le_trans dist_nonneg (hud ⟨0, hk⟩)
  have w833458 : ∀ v, dist (w904492.w381057 R (t • (z v).Y X)) (w904492.w381057 R' (t • (z v).Y X)) ≤
      2 * (t * o) + 2 := fun v => w891106 ht w181890 (hu v) (hud v)
  obtain ⟨hg, -⟩ := w167635
  have w190203 : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    rw [e1, e2] at hg
    norm_num at hg
  obtain ⟨D, hD⟩ : ∃ D, D = w143472 hν t R z X := ⟨_, rfl⟩
  obtain ⟨D', hD'⟩ : ∃ D', D' = w143472 hν t R' z X := ⟨_, rfl⟩
  have hgg : D.g = D'.g := by rw [hD, hD']; rfl
  have w201816 : ∀ v, D.z v = w904492.w381057 R (t • (z v).Y X) := fun v => by rw [hD]; rfl
  have w737349 : ∀ v, D'.z v = w904492.w381057 R' (t • (z v).Y X) := fun v => by rw [hD']; rfl
  have w110546 := w904492.w477901 D D' hgg _ w190203
  have w469865 : ∑ v, dist (D.z v) (D'.z v) ≤ k * (2 * (t * o) + 2) := by
    calc _ ≤ ∑ _v : Fin k, (2 * ((t : ℝ) * o) + 2) :=
          Finset.sum_le_sum fun v _ => by rw [w201816, w737349]; exact w833458 v
      _ = k * (2 * (t * o) + 2) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have w999239 := w560912.w473092 hm (D.v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ))) (D'.v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ)))
  have hY : ∀ (Rx : ℕ) (w218667 : w904492.v999155 w.A.M k), w218667 = w143472 hν t Rx z X →
      (w482450 hν pt t Rx z).Y X = ((k : ℝ≥0) * t)⁻¹ • (w218667.v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ))).w219048 := by
    intro Rx w218667 h
    rw [h]
    rfl
  rw [hY R D hD, hY R' D' hD', w357961.w903466.v039638]
  have w577141 : ((((k : ℝ≥0) * t)⁻¹ : ℝ≥0) : ℝ) = ((k : ℝ) * t)⁻¹ := by
    push_cast
    ring
  have h5 : ((k : ℝ) * t)⁻¹ * (k * (2 * (t * o) + 2)) = 2 * o + 2 / t := by
    field_simp
  have w911673 : (2 : ℝ) / t ≤ 4 / t := div_le_div_of_nonneg_right (by norm_num) w846707.le
  rw [w577141]
  calc ((k : ℝ) * t)⁻¹ * dist _ _ ≤ ((k : ℝ) * t)⁻¹ * (k * (2 * (t * o) + 2)) :=
        mul_le_mul_of_nonneg_left (w999239.trans (w110546.trans w469865)) (inv_nonneg.mpr w666504.le)
    _ ≤ 4 * o + 4 / t := by rw [h5]; linarith

end w920300.w121671
