module

public import P.M59365
public import P.M87152
import P.M07097
import P.M84051
import P.M02445
import P.M10674
import P.M88122
import P.M07387
import P.M71103
import P.M78171
import P.M89781
import P.M99878
import P.M59505

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w121671

open w883580 w357961 w357961.w080701 w903466
open v477383

variable {w : w883580.w178017}

private theorem w814101 {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (L : w.A.M.F) (R : ℕ)
    (hL : w904492.w327685 L R) {p : ℚ × ℚ} (hp : p ≠ 0) :
    (w348812 (fun v => w004295 (ν v)) (fun v => w734484 (ν v)) (w318072 hν)
      (fun _ => L) R (fun _ => hL)).v565840.v892529 p = (k : ℝ≥0) • L := by
  set D := w348812 (A := w.A) (fun v => w004295 (ν v)) (fun v => w734484 (ν v)) (w318072 hν)
    (fun _ => L) R (fun _ => hL) with hD
  have hM : w.A.M.v296260 = 1 := w280452 w.A
  set N : Fin k → OnePoint ℚ := fun v => ((ν v : ℚ) : OnePoint ℚ) with w902749
  have hN : Function.Injective N := by
    intro a b h
    apply hν
    have h' : ((ν a : ℚ)) = (ν b : ℚ) := OnePoint.coe_injective h
    exact_mod_cast h'
  have hg : ∀ v, D.g v = w904492.w004295 (N v) := by
    intro v
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, w348812, w004295, w904492.w004295, N, ]
  have w254702 : w225675 (D.v565840.v892529 p) ≤ k * w225675 L := by
    have h1 := (w075803.w621401 hM hN (z := D.z) (z' := D.z) (fun _ => ⟨R, hL⟩) (fun _ => ⟨R, hL⟩) hp).2
    rw [w075803.w942439 hM D hg hp] at h1
    have hz : ∀ v, D.z v = L := fun _ => rfl
    simpa [hz, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h1
  have hpos : ∑ v, w530770 (D.z v) L ≤ w530770 (D.v565840.v892529 p) L := w904492.v585129 D p hp L
  have hsum : ∑ v, w530770 (D.z v) L = k * w225675 L ^ 2 := by
    have hz : ∀ v, w530770 (D.z v) L = w225675 L ^ 2 := fun _ => w206583 L
    simp [hz, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd := v758105 (D.v565840.v892529 p) ((k : ℝ≥0) • L)
  rw [w889675, w659468] at hd
  have hF0 := w603083 (D.v565840.v892529 p)
  have w262360 := w603083 L
  have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hsq : w225675 (D.v565840.v892529 p) ^ 2 ≤ (k * w225675 L) ^ 2 := pow_le_pow_left₀ hF0 w254702 2
  have hle : dist (D.v565840.v892529 p) ((k : ℝ≥0) • L) ^ 2 ≤ 0 := by
    rw [hd]
    push_cast
    nlinarith [hpos, hsum, hsq]
  have h0 : dist (D.v565840.v892529 p) ((k : ℝ≥0) • L) = 0 := by
    have := dist_nonneg (x := D.v565840.v892529 p) (y := (k : ℝ≥0) • L)
    nlinarith
  exact dist_eq_zero.1 h0

private theorem w133277 {u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
    (hu : w032032 u (R / t)) : (t • u).v311397 (R : ℝ≥0) = t • u := by
  have w846707 : (0 : ℝ) < t := by exact_mod_cast ht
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

private theorem w632172 {x u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ}
    (hu : w032032 u (R / t)) (hud : dist u x ≤ o) :
    dist (w904492.w381057 R (t • x)) (t • x) ≤ 2 * (t * o) + 1 := by
  have hm : v296260 (w.A.M.Sub Unit) = 1 := w280452 w.A
  have hxu : dist (t • x) (t • u) ≤ t * o := by
    rw [w357961.w903466.v039638, dist_comm]
    exact mul_le_mul_of_nonneg_left hud t.2
  have w316332 : dist ((t • x).v311397 (R : ℝ≥0)) (w904492.w381057 R (t • x)) ≤ 1 := by
    have h1 := w560912.w756577 (δ := 1) (θ := 0) one_pos ((t • x).v311397 (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c1 : dist ((t • x).v311397 (R : ℝ≥0)) (t • u) ≤ t * o := by
    have h := (w560912.w743507 (R : ℝ≥0)).dist_le_mul (t • x) (t • u)
    rw [w133277 ht hu] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hxu
  have h3 := dist_triangle4 (w904492.w381057 R (t • x)) ((t • x).v311397 (R : ℝ≥0)) (t • u) (t • x)
  linarith [dist_comm (w904492.w381057 R (t • x)) ((t • x).v311397 (R : ℝ≥0)), dist_comm (t • u) (t • x)]

theorem w587091 {Γ : Type} [Fintype Γ] {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    {pt : ℤ × ℤ} (w167635 : w318935 ν pt) (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) {R : ℕ} (y : w889322 w Γ) {o : ℝ}
    (hR : w790130 y (R / t) o) :
    w623087 (w482450 hν pt t R fun _ => y) y (2 * o + 22 / t) := by
  intro X hX
  have hm : v296260 (w.A.M.Sub Unit) = 1 := w280452 w.A
  have w846707 : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨u, hu, hud⟩ := hR X hX
  have ho : 0 ≤ o := le_trans dist_nonneg hud
  have w190203 : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    have hg := w167635.1
    rw [e1, e2] at hg
    norm_num at hg
  set L := w904492.w381057 R (t • y.Y X) with w842274
  have hL : w904492.w327685 L R := w904492.w179018 R _
  have w423081 := w814101 hν L R hL w190203
  have hY : (w482450 hν pt t R fun _ => y).Y X = ((k : ℝ≥0) * t)⁻¹ • ((k : ℝ≥0) • L).w219048 := by
    rw [← w423081]
    rfl
  have w850081 : (t • y.Y X).v463997 = 0 := by
    rw [w560912.w064075, y.mean X hX, mul_zero]
  have w829029 : (t • y.Y X).w219048 = t • y.Y X := by
    have h := w080701.v645675.w979750 hm (t • y.Y X)
    rw [w850081, abs_zero] at h
    exact dist_eq_zero.1 h
  have w666504 : ((k : ℝ≥0) * t) ≠ 0 := mul_ne_zero (by exact_mod_cast hk.ne') ht.ne'
  have w793224 : y.Y X = ((k : ℝ≥0) * t)⁻¹ • ((k : ℝ≥0) • (t • y.Y X).w219048) := by
    rw [w829029, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ w666504, one_smul]
  rw [hY, w560912.w500733]
  calc dist (((k : ℝ≥0) * t)⁻¹ • ((k : ℝ≥0) • L.w219048)) (y.Y X)
      = dist (((k : ℝ≥0) * t)⁻¹ • ((k : ℝ≥0) • L.w219048))
          (((k : ℝ≥0) * t)⁻¹ • ((k : ℝ≥0) • (t • y.Y X).w219048)) := by rw [← w793224]
    _ = (((k : ℝ≥0) * t)⁻¹ : ℝ≥0) * ((k : ℝ≥0) * dist L.w219048 (t • y.Y X).w219048) := by
        rw [w357961.w903466.v039638, w357961.w903466.v039638]
    _ ≤ (((k : ℝ≥0) * t)⁻¹ : ℝ≥0) * ((k : ℝ≥0) * (2 * (t * o) + 1)) := by
        gcongr
        exact (w560912.w473092 hm L (t • y.Y X)).trans (w632172 ht hu hud)
    _ = 2 * o + 1 / t := by
        have w532320 : (0 : ℝ) < k := by exact_mod_cast hk
        push_cast
        field_simp
    _ ≤ 2 * o + 22 / t := by
        have : (1 : ℝ) / t ≤ 22 / t := div_le_div_of_nonneg_right (by norm_num) w846707.le
        linarith

end w920300.w121671
