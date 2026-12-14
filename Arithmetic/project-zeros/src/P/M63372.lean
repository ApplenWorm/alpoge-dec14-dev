module

public import P.M88703
public import P.M11073
import P.M26028
import P.M07097
import P.M19127
import P.M88122
import P.M65838
import P.M99878
import P.M49636
import P.M10674
import P.M73340
import P.M89781

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w306821

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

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

theorem w975970 {y u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ}
    (hu : w032032 u (R / t)) (hud : dist u y ≤ o) :
    dist (w904492.w381057 R (t • y)) (t • y) ≤ 2 * (t * o) + 1 := by
  have hm : v296260 (w.A.M.Sub Unit) = 1 := w280452 w.A
  have hxu : dist (t • y) (t • u) ≤ t * o := by
    rw [w357961.w903466.v039638, dist_comm]
    exact mul_le_mul_of_nonneg_left hud t.2
  have w316332 : dist ((t • y).v311397 (R : ℝ≥0)) (w904492.w381057 R (t • y)) ≤ 1 := by
    have h1 := w560912.w756577 (δ := 1) (θ := 0) one_pos ((t • y).v311397 (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c1 : dist ((t • y).v311397 (R : ℝ≥0)) (t • u) ≤ t * o := by
    have h := (w560912.w743507 (R : ℝ≥0)).dist_le_mul (t • y) (t • u)
    rw [w133277 ht le_rfl hu] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hxu
  have h4 := dist_triangle4 (w904492.w381057 R (t • y)) ((t • y).v311397 (R : ℝ≥0)) (t • u) (t • y)
  linarith [dist_comm (w904492.w381057 R (t • y)) ((t • y).v311397 (R : ℝ≥0)), dist_comm (t • u) (t • y)]

theorem w145630 {x y : w.A.M.F} (hy : y.v463997 = 0) : (x ⊞₂ y).w219048 = x.w219048 ⊞₂ y := by
  unfold w560912.w219048
  rw [w560912.w861523, w560912.w115079, hy, add_zero]

end w920300.w306821

namespace w920300.v173046

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w306821

variable {w : w883580.w178017}

variable {Γ : Type} [Fintype Γ] {k : ℕ}

theorem w614230 {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (w167635 : w318935 ν pt)
    (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) {R R₀ : ℕ} (ρ : Fin k → ℕ) (z : Fin k → w889322 w Γ) {o : ℝ}
    (hz : ∀ v, w790130 (z v) (R / t) o) (w191572 : ∀ v, w790130 (w062687 (ρ v : ℝ≥0) id (z v)) (R / t) o)
    (hF : w790130 (w889322.w780036 (w := w) (Γ := Γ) 1) (R₀ / t) o) :
    w623087 (w482450 hν pt t R fun v => w062687 (ρ v : ℝ≥0) id (z v))
      (w062687 (((∑ v, ρ v : ℕ) : ℝ≥0) / k) id (w482450 hν pt t R z))
      (10 * (1 + ∑ v, (ρ v : ℝ)) * o + 100 * (1 + ∑ v, (ρ v : ℝ)) / t) := by
  classical
  intro X hX
  have hm : v296260 (w.A.M.Sub Unit) = 1 := w280452 w.A
  have w846707 : (0 : ℝ) < t := by exact_mod_cast ht
  have w532320 : (0 : ℝ) < k := by exact_mod_cast hk
  have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have w666504 : (0 : ℝ) < k * t := mul_pos w532320 w846707
  set F : w.A.M.F := w851296 w.A.tow058570 X with w517647
  set S : ℝ := ∑ v, (ρ v : ℝ) with w677583
  set w116281 : ℝ≥0 := ((∑ v, ρ v : ℕ) : ℝ≥0) with w819430
  have hS : 0 ≤ S := Finset.sum_nonneg fun v _ => Nat.cast_nonneg _
  have hSn : (w116281 : ℝ) = S := by rw [w819430, w677583]; push_cast; rfl
  have hρ : ∀ v, ((ρ v : ℝ≥0) : ℝ) = (ρ v : ℝ) := fun v => NNReal.coe_natCast _
  choose u hu hud using fun v => hz v X hX
  choose u' hu' w162899 using fun v => w191572 v X hX
  obtain ⟨u₀, w407711, w636736⟩ := hF X hX
  have ho : 0 ≤ o := le_trans dist_nonneg (hud ⟨0, hk⟩)
  have w727232 : (w889322.w780036 (w := w) (Γ := Γ) 1).Y X = F := by
    rw [show (w889322.w780036 (w := w) (Γ := Γ) 1).Y X = (1 : ℝ≥0) • w851296 w.A.tow058570 X from rfl, one_smul]
  have w124189 : ∀ v, (w062687 (ρ v : ℝ≥0) id (z v)).Y X = (z v).Y X ⊞₂ (ρ v : ℝ≥0) • F := fun v => rfl
  have w118301 : F.v463997 = 0 := by
    have h := w889322.w187570 (w := w) (Γ := Γ) 1 X hX
    rwa [one_smul] at h
  have w694113 : dist (w904492.w381057 R₀ (t • F)) (t • F) ≤ 2 * (t * o) + 1 := by
    have h := w975970 ht w407711 w636736
    rwa [w727232] at h
  obtain ⟨c, hcz, w960916⟩ := w920300.w972524.w626818 (w := w) X hX ht R₀
  obtain ⟨D, hD⟩ : ∃ D, D = w143472 hν t R z X := ⟨_, rfl⟩
  obtain ⟨D'', w431364⟩ : ∃ D, D = w143472 hν t R (fun v => w062687 (ρ v : ℝ≥0) id (z v)) X := ⟨_, rfl⟩
  have w201816 : ∀ v, D.z v = w904492.w381057 R (t • (z v).Y X) := fun v => by rw [hD]; rfl
  have w397019 : ∀ v, D''.z v = w904492.w381057 R (t • ((z v).Y X ⊞₂ (ρ v : ℝ≥0) • F)) := fun v => by
    rw [w431364]; rfl
  have w988809 : D''.g = D.g := by rw [hD, w431364]; rfl
  have hint : ∀ v, w904492.w327685 (D.z v ⊞₂ (ρ v : ℝ≥0) • c.z) (D.R v + ρ v * c.R) := by
    intro v
    have h1 := (w438137).2 (D.int v)
    have h2 := (w438137).2 (c.int.smul (ρ v))
    have h3 := w510657.box one_pos h1 h2
    rw [← Nat.cast_add] at h3
    exact (w438137).1 h3
  let D' : w904492.v999155 w.A.M k :=
    { D with z := fun v => D.z v ⊞₂ (ρ v : ℝ≥0) • c.z, R := fun v => D.R v + ρ v * c.R, int := hint }
  have w028350 : ∀ v, w560912.w746031 c.z c.z' (D.z v) := fun v => by
    rw [w201816]; exact w960916 _ ((z v).fix X hX) R
  have w833458 : ∀ v, dist (D''.z v) (D'.z v) ≤ (2 + (ρ v : ℝ)) * (2 * (t * o) + 1) := by
    intro v
    have e1 := w975970 ht (hu' v) (w162899 v)
    have e2 := w975970 ht (hu v) (hud v)
    rw [w124189 v] at e1
    have hs : t • ((z v).Y X ⊞₂ (ρ v : ℝ≥0) • F) = t • (z v).Y X ⊞₂ (ρ v : ℝ≥0) • (t • F) := by
      rw [w357961.w903466.w658576, smul_smul, smul_smul, mul_comm]
    have w033666 : dist (t • (z v).Y X ⊞₂ (ρ v : ℝ≥0) • (t • F)) (D'.z v) ≤
        (2 * (t * o) + 1) + (ρ v : ℝ) * (2 * (t * o) + 1) := by
      show dist _ (D.z v ⊞₂ (ρ v : ℝ≥0) • c.z) ≤ _
      rw [w201816, hcz]
      refine (w357961.w903466.w933315 _ _ _ _).trans (add_le_add ?_ ?_)
      · rw [dist_comm]; exact e2
      · rw [w357961.w903466.v039638, dist_comm, hρ]
        exact mul_le_mul_of_nonneg_left w694113 (Nat.cast_nonneg _)
    rw [w397019]
    calc _ ≤ dist (w904492.w381057 R (t • ((z v).Y X ⊞₂ (ρ v : ℝ≥0) • F))) (t • ((z v).Y X ⊞₂ (ρ v : ℝ≥0) • F)) +
          dist (t • ((z v).Y X ⊞₂ (ρ v : ℝ≥0) • F)) (D'.z v) := dist_triangle _ _ _
      _ ≤ (2 * (t * o) + 1) + ((2 * (t * o) + 1) + (ρ v : ℝ) * (2 * (t * o) + 1)) :=
          add_le_add e1 (by rw [hs]; exact w033666)
      _ = (2 + (ρ v : ℝ)) * (2 * (t * o) + 1) := by ring
  have hsum : ∑ v, dist (D''.z v) (D'.z v) ≤ (2 * k + S) * (2 * (t * o) + 1) := by
    calc _ ≤ ∑ v, (2 + (ρ v : ℝ)) * (2 * (t * o) + 1) := Finset.sum_le_sum fun v _ => w833458 v
      _ = (2 * k + S) * (2 * (t * o) + 1) := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  obtain ⟨hgcd, -⟩ := w167635
  have w190203 : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    rw [e1, e2] at hgcd
    norm_num at hgcd
  have w110546 := w904492.w477901 D'' D' w988809 _ w190203
  have w046396 := w904492.w095113 c D D' rfl w028350 ρ (fun v => rfl) _ w190203
  have hA : dist (D''.v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ))) (D.v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ)) ⊞₂ w116281 • (t • F)) ≤
      (2 * k + 2 * S) * (2 * (t * o) + 1) := by
    have e2 : dist (D'.v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ))) (D.v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ)) ⊞₂ w116281 • (t • F)) ≤
        S * (2 * (t * o) + 1) := by
      rw [w046396]
      refine (w357961.w903466.w933315 _ _ _ _).trans ?_
      rw [dist_self, zero_add, w357961.w903466.v039638, hcz, hSn]
      exact mul_le_mul_of_nonneg_left w694113 hS
    have w574061 := dist_triangle (D''.v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ))) (D'.v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ)))
      (D.v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ)) ⊞₂ w116281 • (t • F))
    nlinarith [w110546.trans hsum]
  have w850081 : (w116281 • (t • F)).v463997 = 0 := by rw [w560912.w064075, w560912.w064075, w118301, mul_zero, mul_zero]
  have w890153 : (w116281 / k) • F = ((k : ℝ≥0) * t)⁻¹ • (w116281 • (t • F)) := by
    rw [smul_smul, smul_smul]
    congr 1
    have w147913 : (t : ℝ≥0) ≠ 0 := ht.ne'
    have w999132 : (k : ℝ≥0) ≠ 0 := by exact_mod_cast hk.ne'
    field_simp
  have hL : (w482450 hν pt t R fun v => w062687 (ρ v : ℝ≥0) id (z v)).Y X =
      ((k : ℝ≥0) * t)⁻¹ • (D''.v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ))).w219048 := by rw [w431364]; rfl
  have hR : (w062687 (w116281 / k) id (w482450 hν pt t R z)).Y X =
      ((k : ℝ≥0) * t)⁻¹ • (D.v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ))).w219048 ⊞₂ (w116281 / k) • F := by rw [hD]; rfl
  rw [hL, hR, w890153, ← w357961.w903466.w658576, ← w145630 w850081, w357961.w903466.v039638]
  have hξ : ((((k : ℝ≥0) * t)⁻¹ : ℝ≥0) : ℝ) = ((k : ℝ) * t)⁻¹ := by push_cast; ring
  rw [hξ]
  have key : ((k : ℝ) * t)⁻¹ * ((2 * k + 2 * S) * (2 * (t * o) + 1)) ≤
      10 * (1 + S) * o + 100 * (1 + S) / t := by
    rw [inv_mul_le_iff₀ w666504]
    have hx : (k : ℝ) * t * (10 * (1 + S) * o + 100 * (1 + S) / t) =
        10 * k * t * (1 + S) * o + 100 * k * (1 + S) := by field_simp
    rw [hx]
    have w087246 : 0 ≤ (t : ℝ) * o := mul_nonneg w846707.le ho
    have w105579 : 0 ≤ S * ((t : ℝ) * o) := mul_nonneg hS w087246
    nlinarith [mul_nonneg (sub_nonneg.2 w578897) w105579, mul_nonneg (sub_nonneg.2 w578897) w087246,
      mul_nonneg (sub_nonneg.2 w578897) hS, mul_nonneg w532320.le w087246]
  calc ((k : ℝ) * t)⁻¹ * dist _ _ ≤ ((k : ℝ) * t)⁻¹ * ((2 * k + 2 * S) * (2 * (t * o) + 1)) :=
        mul_le_mul_of_nonneg_left ((w560912.w473092 hm _ _).trans hA) (inv_nonneg.2 w666504.le)
    _ ≤ _ := key

end w920300.v173046
