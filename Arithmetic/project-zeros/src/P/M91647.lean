module

public import P.M88703
import P.M67128
import P.M07097
import P.M65294
import P.M34102
import P.M88122
import P.M65838
import P.M99878
import P.M59505
import P.M10674
import P.M89781
import P.M52114

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w966623

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017}

namespace w907917

theorem w441867 {Γ : Type} {Z : w131897 → Γ} {y : w.A.M.F} (h : v050344 Z y) (A : ℕ) (c : ℝ≥0) :
    v050344 Z (w904492.w381057 A (c • y)) := by
  intro g hg
  have e : g • y = y := h g hg
  rw [w058570.v050755] at e ⊢
  have e2 : w.A.tow058570.v481252 g (c • y) = c • y := by rw [w058570.w527087, e]
  calc w.A.tow058570.v481252 g (w904492.w381057 A (c • y))
      = w904492.w381057 A (w.A.tow058570.v481252 g (c • y)) := w194274.w445771 _ _ A _
    _ = w904492.w381057 A (c • y) := by rw [e2]

theorem w199743 {x p : w.A.M.F} {A : ℕ} (hp : w032032 p (A : ℝ)) {e : ℝ}
    (h : dist x p ≤ e) : dist (w904492.w381057 A x) p ≤ e + 1 := by
  have hm : v296260 (w.A.M.Sub Unit) = 1 := w280452 w.A
  have h1 : dist (x.v311397 (A : ℝ≥0)) (w904492.w381057 A x) ≤ 1 := by
    have h1 := w560912.w756577 (δ := 1) (θ := 0) one_pos (x.v311397 (A : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have hp' : w032032 p ((A : ℝ≥0) : ℝ) := by simpa using hp
  have hc : p.v311397 (A : ℝ≥0) = p := w032032.w630759 hp'
  have h2 : dist (x.v311397 (A : ℝ≥0)) p ≤ dist x p := by
    calc dist (x.v311397 (A : ℝ≥0)) p = dist (x.v311397 (A : ℝ≥0)) (p.v311397 (A : ℝ≥0)) := by rw [hc]
      _ ≤ dist x p := by simpa using (w560912.w743507 (A : ℝ≥0)).dist_le_mul x p
  calc dist (w904492.w381057 A x) p ≤ dist (w904492.w381057 A x) (x.v311397 (A : ℝ≥0)) + dist (x.v311397 (A : ℝ≥0)) p :=
        dist_triangle _ _ _
    _ ≤ e + 1 := by rw [dist_comm (w904492.w381057 A x)]; linarith

theorem w235173 (x y : w.A.M.F) : (x ⊞₂ y).w219048 = x.w219048 ⊞₂ y.w219048 := by
  show (x ⊞₂ y).v933416 (-(x ⊞₂ y).v463997) = x.v933416 (-x.v463997) ⊞₂ y.v933416 (-y.v463997)
  rw [w560912.w861523, w903466.w661912 x (y.v933416 _), w560912.w861523, w903466.w661912 y x,
    w560912.w028171, w560912.w115079]
  congr 1
  ring

end w907917

theorem w083113 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {k : ℕ} {ν : Fin k → ℤ}
    (hν : Function.Injective ν) {pt : ℤ × ℤ} (w167635 : w318935 ν pt) (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t)
    {R R' : ℕ} {ξ : Fin k → w889322 w Γ} {y : Fin k → w889322 w Δ} {o : ℝ} (hξ : ∀ v, w790130 (ξ v) (R / t) o)
    (hy : ∀ v, w790130 (y v) (R' / t) o) {B : w131897 → Γ} {X : w131897 → Δ} (hBX : w369767 (v908891 B X)) :
    dist ((w482450 hν pt t R ξ).Y B ⊞₂ (w482450 hν pt t R' y).Y X)
      ((w482450 hν pt t (R + R') fun v =>
        add (v663963 Prod.fst w668252 (ξ v)) (v663963 Prod.snd w650351 (y v))).Y (v908891 B X)) ≤
      4 * o + 44 / t := by
  classical
  have hm : v296260 (w.A.M.Sub Unit) = 1 := w280452 w.A
  have w846707 : (0 : ℝ) < t := by exact_mod_cast ht
  have w842969 : (t : ℝ) ≠ 0 := w846707.ne'
  have w532320 : (0 : ℝ) < k := by exact_mod_cast hk
  have w037248 : (k : ℝ) ≠ 0 := w532320.ne'
  have w666504 : (0 : ℝ) < k * t := mul_pos w532320 w846707
  have hB : w369767 B := w369767.comp hBX (w668252 (Γ := Γ) (Φ := Δ))
  have hX : w369767 X := w369767.comp hBX (w650351 (Φ := Γ) (Γ := Δ))
  choose u hu hud using fun v => hξ v B hB
  choose u' hu' w162899 using fun v => hy v X hX
  have e1 : ∀ A : ℕ, (t : ℝ) * ((A : ℝ) / t) = A := fun A => by field_simp
  have hp : ∀ v, w032032 (t • u v) (R : ℝ) := fun v => by
    have h := (hu v).smul t
    rwa [e1] at h
  have hp' : ∀ v, w032032 (t • u' v) (R' : ℝ) := fun v => by
    have h := (hu' v).smul t
    rwa [e1] at h
  have hpp : ∀ v, w032032 (t • u v ⊞₂ t • u' v) ((R + R' : ℕ) : ℝ) := fun v => by
    push_cast
    exact (hp v).box (hp' v)
  have hx : ∀ v, dist (t • (ξ v).Y B) (t • u v) ≤ t * o := fun v => by
    rw [w903466.v039638, dist_comm]
    exact mul_le_mul_of_nonneg_left (hud v) t.2
  have hx' : ∀ v, dist (t • (y v).Y X) (t • u' v) ≤ t * o := fun v => by
    rw [w903466.v039638, dist_comm]
    exact mul_le_mul_of_nonneg_left (w162899 v) t.2
  have ha : ∀ v, dist (w904492.w381057 R (t • (ξ v).Y B)) (t • u v) ≤ t * o + 1 := fun v =>
    w907917.w199743 (hp v) (hx v)
  have hb : ∀ v, dist (w904492.w381057 R' (t • (y v).Y X)) (t • u' v) ≤ t * o + 1 := fun v =>
    w907917.w199743 (hp' v) (hx' v)
  have hc : ∀ v, dist (w904492.w381057 (R + R') (t • ((ξ v).Y B ⊞₂ (y v).Y X))) (t • u v ⊞₂ t • u' v) ≤
      2 * (t * o) + 1 := fun v => by
    apply w907917.w199743 (hpp v)
    rw [w903466.w658576]
    calc _ ≤ dist (t • (ξ v).Y B) (t • u v) + dist (t • (y v).Y X) (t • u' v) := w903466.w933315 _ _ _ _
      _ ≤ 2 * (t * o) := by linarith [hx v, hx' v]
  have w833458 : ∀ v, dist (w904492.w381057 R (t • (ξ v).Y B) ⊞₂ w904492.w381057 R' (t • (y v).Y X))
      (w904492.w381057 (R + R') (t • ((ξ v).Y B ⊞₂ (y v).Y X))) ≤ 4 * (t * o) + 3 := fun v => by
    have h1 := w903466.w933315 (w904492.w381057 R (t • (ξ v).Y B)) (w904492.w381057 R' (t • (y v).Y X))
      (t • u v) (t • u' v)
    have h2 := dist_triangle (w904492.w381057 R (t • (ξ v).Y B) ⊞₂ w904492.w381057 R' (t • (y v).Y X))
      (t • u v ⊞₂ t • u' v) (w904492.w381057 (R + R') (t • ((ξ v).Y B ⊞₂ (y v).Y X)))
    rw [dist_comm (t • u v ⊞₂ t • u' v)] at h2
    linarith [ha v, hb v, hc v]
  have hA : ∀ v, v050344 B (w904492.w381057 R (t • (ξ v).Y B)) := fun v =>
    w907917.w441867 ((ξ v).fix B hB) R t
  have w636690 : ∀ v, v050344 X (w904492.w381057 R' (t • (y v).Y X)) := fun v =>
    w907917.w441867 ((y v).fix X hX) R' t
  have hs : ∀ v, w904492.w327685 (w904492.w381057 R (t • (ξ v).Y B) ⊞₂ w904492.w381057 R' (t • (y v).Y X)) (R + R') :=
    fun v => w904492.w327685.w789712 (w904492.w179018 R _) (w904492.w179018 R' _)
  have w190203 : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have f1 : pt.1 = 0 := by exact_mod_cast h1
    have f2 : pt.2 = 0 := by exact_mod_cast h2
    have hg := w167635.1
    rw [f1, f2] at hg
    simp at hg
  set w846178 : Fin k → w889322 w (Γ × Δ) := fun v =>
    add (v663963 Prod.fst w668252 (ξ v)) (v663963 Prod.snd w650351 (y v))
  have w754179 : dist ((w348812 (fun v => w004295 (ν v)) (fun v => w734484 (ν v)) (w318072 hν)
        (fun v => w904492.w381057 R (t • (ξ v).Y B) ⊞₂ w904492.w381057 R' (t • (y v).Y X)) (R + R') hs).v565840.v892529
          ((pt.1 : ℚ), (pt.2 : ℚ)))
      ((w143472 hν t R ξ B).v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ)) ⊞₂
        (w143472 hν t R' y X).v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ))) ≤ 10 * k :=
    v477383.w259364 hν w167635 hBX (fun v => w904492.w179018 R _) (fun v => w904492.w179018 R' _) hs
      hA w636690
  have w110546 := w904492.w477901 (w348812 (fun v => w004295 (ν v)) (fun v => w734484 (ν v))
    (w318072 hν) (fun v => w904492.w381057 R (t • (ξ v).Y B) ⊞₂ w904492.w381057 R' (t • (y v).Y X)) (R + R') hs)
    (w143472 hν t (R + R') w846178 (v908891 B X)) rfl ((pt.1 : ℚ), (pt.2 : ℚ)) w190203
  have hz : ∀ v, (w143472 hν t (R + R') w846178 (v908891 B X)).z v =
      w904492.w381057 (R + R') (t • ((ξ v).Y B ⊞₂ (y v).Y X)) := fun v => rfl
  have w333658 : ∀ v, (w348812 (fun v => w004295 (ν v)) (fun v => w734484 (ν v)) (w318072 hν)
      (fun v => w904492.w381057 R (t • (ξ v).Y B) ⊞₂ w904492.w381057 R' (t • (y v).Y X)) (R + R') hs).z v =
      w904492.w381057 R (t • (ξ v).Y B) ⊞₂ w904492.w381057 R' (t • (y v).Y X) := fun v => rfl
  simp only [hz, w333658] at w110546
  have w469865 : ∑ v, dist (w904492.w381057 R (t • (ξ v).Y B) ⊞₂ w904492.w381057 R' (t • (y v).Y X))
      (w904492.w381057 (R + R') (t • ((ξ v).Y B ⊞₂ (y v).Y X))) ≤ k * (4 * (t * o) + 3) := by
    calc _ ≤ ∑ _v : Fin k, (4 * ((t : ℝ) * o) + 3) := Finset.sum_le_sum fun v _ => w833458 v
      _ = k * (4 * (t * o) + 3) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  set w459039 := (w143472 hν t R ξ B).v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ))
  set w367924 := (w143472 hν t R' y X).v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ))
  set w931733 := (w143472 hν t (R + R') w846178 (v908891 B X)).v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ))
  set w491811 := (w348812 (fun v => w004295 (ν v)) (fun v => w734484 (ν v)) (w318072 hν)
    (fun v => w904492.w381057 R (t • (ξ v).Y B) ⊞₂ w904492.w381057 R' (t • (y v).Y X)) (R + R') hs).v565840.v892529
      ((pt.1 : ℚ), (pt.2 : ℚ))
  have w999239 := w560912.w473092 hm (w459039 ⊞₂ w367924) w931733
  have w631905 := dist_triangle (w459039 ⊞₂ w367924) w491811 w931733
  rw [dist_comm (w459039 ⊞₂ w367924) w491811] at w631905
  have w446516 : dist (w459039 ⊞₂ w367924).w219048 w931733.w219048 ≤ 10 * k + k * (4 * (t * o) + 3) := by linarith
  set s : ℝ≥0 := ((k : ℝ≥0) * t)⁻¹ with hs'
  have hsr : (s : ℝ) = ((k : ℝ) * t)⁻¹ := by
    rw [hs']
    push_cast
    ring
  show dist (s • w459039.w219048 ⊞₂ s • w367924.w219048) (s • w931733.w219048) ≤ 4 * o + 44 / t
  rw [← w903466.w658576, w903466.v039638, ← w907917.w235173, hsr]
  have h5 : ((k : ℝ) * t)⁻¹ * (10 * k + k * (4 * (t * o) + 3)) = 4 * o + 13 / t := by
    field_simp
    ring
  have w911673 : (13 : ℝ) / t ≤ 44 / t := div_le_div_of_nonneg_right (by norm_num) w846707.le
  calc ((k : ℝ) * t)⁻¹ * dist (w459039 ⊞₂ w367924).w219048 w931733.w219048 ≤ ((k : ℝ) * t)⁻¹ * (10 * k + k * (4 * (t * o) + 3)) :=
        mul_le_mul_of_nonneg_left w446516 (inv_nonneg.mpr w666504.le)
    _ ≤ 4 * o + 44 / t := by rw [h5]; linarith

end w920300.w966623
