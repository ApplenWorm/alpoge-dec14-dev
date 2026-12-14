import P.M18618
import P.M84837
import P.M10674
import P.M88122
import P.M00188

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013
open w357961 w903466

theorem w990194 : w920845 := by
  intro w869096 w351038 w462405 A n S 𝒜 σ _ _ _ _ Z w a b y y' e e' p m m' hF hy hy' hR hR' hlt
  have L := w869096 S
  obtain ⟨P, hP, ⟨h1, h2⟩, -, -, hd, hip⟩ :=
    L.w701285 (L.and (L.and hR hR') (w351038 S y y' hy hy').2.2) hlt
  obtain ⟨E, hE⟩ := hF P hP
  have d1 : dist (A.w420401 P y) (S.v749107 w a P E) ≤ e := h1.2 E hE
  have d2 : dist (A.w420401 P y') (S.v749107 w b P E) ≤ e' := h2.2 E hE
  have w681963 : 0 ≤ e' := dist_nonneg.trans d2
  have hL := w462405 S P w E hP h1.1 hE.1
  obtain ⟨hdist, hna, w960052, w152636⟩ := hL.metric a b
  obtain ⟨-, hnb, hmb, -⟩ := hL.metric b a
  have key : ∀ x z : (A.v163401 P).M.F, |w225675 x - w225675 z| ≤ dist x z := fun x z => abs_dist_sub_le x z 0
  have w749115 : w357961.v296260 ((A.v163401 P).M.Sub Unit) = 1 := (A.v163401 P).mass
  have w254702 : |w225675 y - w113447 S a 0| ≤ e := by
    rw [← A.w466093 P y, ← hna]
    exact (key _ _).trans d1
  have w850081 : ∀ (x : A.M.F) (c : ℝ) (u : σ × Fin n → ℝ≥0), (S.v749107 w u P E).v463997 = 0 →
      dist (A.w420401 P x) (S.v749107 w u P E) ≤ c → |x.v463997| ≤ c := fun x c u hu hx => by
    have t := w560912.w869930 w749115 (A.w420401 P x) (S.v749107 w u P E)
    rw [A.w194888, hu, sub_zero] at t
    exact t.trans hx
  have w895458 := w850081 y e a w960052 d1
  have w628554 := w850081 y' e' b hmb d2
  have w994276 : dist (A.w420401 P y) (A.w420401 P y') ≤ dist y y' := by
    simpa using (A.w586893 P).dist_le_mul y y'
  refine ⟨?_, ?_, ?_, w254702, w895458⟩
  · rw [← hdist]
    have q := dist_dist_dist_le (A.w420401 P y) (A.w420401 P y') (S.v749107 w a P E) (S.v749107 w b P E)
    rw [Real.dist_eq] at q
    have q' := abs_le.1 q
    rw [abs_le]
    constructor <;> linarith [q'.1, q'.2]
  · have w641870 := A.w191662 P y y'
    rw [w560912.w401340 (show w357961.v296260 (A.M.Sub Unit) = 1 from A.v296260), ← w152636]
    have w674330 := w366186 (A.w420401 P y) (A.w420401 P y') (S.v749107 w b P E)
    have w399631 := w366186 (S.v749107 w b P E) (A.w420401 P y) (S.v749107 w a P E)
    rw [w044525 (S.v749107 w b P E) (A.w420401 P y), w044525 (S.v749107 w b P E) (S.v749107 w a P E), hnb] at w399631
    rw [A.w466093] at w674330
    have hg : 0 ≤ w113447 S b 0 := Real.sqrt_nonneg _
    have m1 : w225675 y * dist (A.w420401 P y') (S.v749107 w b P E) ≤ e' * w225675 y := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d2 (w603083 _)
    have w066881 : w113447 S b 0 * dist (A.w420401 P y) (S.v749107 w a P E) ≤ e * w113447 S b 0 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d1 hg
    have w894543 : e' * w225675 y ≤ e' * (w113447 S a 0 + e) :=
      mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 w254702).2]) w681963
    have w728137 : |y.v463997 * y'.v463997| ≤ e * e' := by
      rw [abs_mul]
      exact mul_le_mul w895458 w628554 (abs_nonneg _) ((abs_nonneg _).trans w895458)
    have w630743 := abs_le.1 w674330
    have w367541 := abs_le.1 w399631
    have w030712 := abs_le.1 w728137
    rw [abs_le]
    constructor <;> nlinarith [w630743.1, w630743.2, w367541.1, w367541.2, w030712.1, w030712.2]
  · have hc : A.w420401 P y.w219048 = (A.w420401 P y).w219048 := by
      rw [show y.w219048 = y.v933416 (-y.v463997) from rfl, A.w997375, ← A.w194888 P y]
      rfl
    have hz : (S.v749107 w a P E).w219048 = S.v749107 w a P E := by
      rw [show (S.v749107 w a P E).w219048 = (S.v749107 w a P E).v933416 (-(S.v749107 w a P E).v463997) from rfl, w960052,
        neg_zero]
      simp
    rw [← A.w466093 P y.w219048, hc, ← hna, ← hz]
    exact (key _ _).trans ((w560912.w473092 w749115 _ _).trans d1)

end w439130.w906888.w682013
