import P.M61363
import P.M86090
import P.M55563

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace w439130.w772194

open w348854

variable {N : ℕ}

private def w248791 (x v p q : v506607 N) (γ : ℂ) : ℂ :=
  2 * (star p ⬝ᵥ (q - γ • x)) / (w142498 x : ℂ) - 2 * (w142498 p : ℂ) * (star x ⬝ᵥ v) / (w142498 x : ℂ) ^ 2

private def w071005 (x v w p q u : v506607 N) (γ : ℂ) : ℂ :=
  2 * (star p ⬝ᵥ (u - γ • v)) / (w142498 x : ℂ) - 2 * (star p ⬝ᵥ (q - γ • x)) * (star x ⬝ᵥ v) / (w142498 x : ℂ) ^ 2 +
    2 * (w142498 p : ℂ) * (star x ⬝ᵥ v) ^ 2 / (w142498 x : ℂ) ^ 3 - 2 * (w142498 p : ℂ) * (star x ⬝ᵥ w) / (w142498 x : ℂ) ^ 2

private def w043995 (x v p q : v506607 N) (γ : ℂ) : ℝ :=
  (w142498 (q - γ • x - (star x ⬝ᵥ v / (w142498 x : ℂ)) • p) - w189011 x v * w142498 p) / w142498 x

private lemma w842227 (t α β μ ν : ℂ) (P Q V D : ℝ) (hD : 0 < D) :
    P / D + (2 * (t * α).re / D - P * (2 * (t * β).re) / D ^ 2) +
      ((‖t‖ ^ 2 * Q + 2 * (t ^ 2 * μ).re) / D - 2 * (t * α).re * (2 * (t * β).re) / D ^ 2 +
        P * ((2 * (t * β).re) ^ 2 / D ^ 3 - (‖t‖ ^ 2 * V + 2 * (t ^ 2 * ν).re) / D ^ 2)) =
    P / D + (t * (2 * α / (D : ℂ) - 2 * (P : ℂ) * β / (D : ℂ) ^ 2)).re +
      (t ^ 2 * (2 * μ / (D : ℂ) - 2 * α * β / (D : ℂ) ^ 2 + 2 * (P : ℂ) * β ^ 2 / (D : ℂ) ^ 3 -
        2 * (P : ℂ) * ν / (D : ℂ) ^ 2)).re +
      ‖t‖ ^ 2 * ((Q + ‖β / (D : ℂ)‖ ^ 2 * P - 2 * (β / (D : ℂ) * star α).re - (D * V - ‖β‖ ^ 2) / D ^ 2 * P) / D) := by
  have hD' : D ≠ 0 := hD.ne'
  have w342257 : ‖t‖ ^ 2 = t.re * t.re + t.im * t.im := by rw [Complex.sq_norm, Complex.normSq_apply]
  have w117257 : ‖β‖ ^ 2 = β.re * β.re + β.im * β.im := by rw [Complex.sq_norm, Complex.normSq_apply]
  have w007001 : ‖β / (D : ℂ)‖ ^ 2 = (β.re * β.re + β.im * β.im) / D ^ 2 := by
    rw [norm_div, div_pow, w117257, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [w342257, w117257, w007001, show t ^ 2 = t * t by ring, show β ^ 2 = β * β by ring, ← Complex.ofReal_pow,
    ← Complex.ofReal_pow]
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.re_ofNat,
    Complex.im_ofNat]
  field_simp
  ring

private lemma w328425 (N : ℕ) (M m : ℝ) (hm : 0 < m) : ∃ K s₀ : ℝ, 0 ≤ K ∧ 0 < s₀ ∧
    ∀ (x v w r p q u k : v506607 N) (γ t : ℂ), ‖x‖ ≤ M → ‖v‖ ≤ M → ‖w‖ ≤ M → ‖r‖ ≤ M → m ≤ w142498 x → ‖t‖ ≤ s₀ →
      w142498 (p + t • q + t ^ 2 • u + t ^ 3 • k - (t * γ) • (x + t • v + t ^ 2 • w + t ^ 3 • r)) /
              w142498 (x + t • v + t ^ 2 • w + t ^ 3 • r) ≤
        w142498 p / w142498 x + (t * w248791 x v p q γ).re + (t ^ 2 * w071005 x v w p q u γ).re +
          ‖t‖ ^ 2 * w043995 x v p q γ + K * ‖t‖ ^ 3 * (w142498 p + w142498 q + w142498 u + w142498 k + ‖γ‖ ^ 2) := by
  obtain ⟨A, w948971⟩ : ∃ A : ℝ, A = N * M ^ 2 := ⟨_, rfl⟩
  have w671926 : 0 ≤ A := by rw [w948971]; positivity
  obtain ⟨K', τ₀, hK', w242663, w137697⟩ :=
    w770340.w111409 (K := 8 * (4 + 10 * A) + 32 * A + 1) hm (by positivity)
  refine ⟨K', min τ₀ 1, hK', lt_min w242663 one_pos, ?_⟩
  intro x v w r p q u k γ t hx w573381 hw hr w978027 ht
  have w038255 : ‖t‖ ≤ 1 := ht.trans (min_le_right _ _)
  have w742455 : ‖t‖ ≤ τ₀ := ht.trans (min_le_left _ _)
  have w846707 : 0 ≤ ‖t‖ := norm_nonneg t
  have hnx : w142498 x ≤ A := w948971 ▸ w243402 hx
  have w867565 : w142498 v ≤ A := w948971 ▸ w243402 w573381
  have w653346 : w142498 w ≤ A := w948971 ▸ w243402 hw
  have hnr : w142498 r ≤ A := w948971 ▸ w243402 hr
  have hnum : p + t • q + t ^ 2 • u + t ^ 3 • k - (t * γ) • (x + t • v + t ^ 2 • w + t ^ 3 • r) =
      p + t • (q - γ • x) + t ^ 2 • (u - γ • v) + t ^ 3 • (k - γ • w - (t * γ) • r) := by
    ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hnum]
  set G := ‖γ‖ ^ 2 with hG
  set S := w142498 p + w142498 q + w142498 u + w142498 k + G with hS
  have w736210 : 0 ≤ G := sq_nonneg _
  have hp0 := w584610 p
  have w190203 := w584610 q
  have hu0 := w584610 u
  have w532320 := w584610 k
  have hS0 : 0 ≤ S := by positivity
  have w091380 : G * A ≤ A * S := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) w671926
  have hγx : w142498 (γ • x) ≤ G * A := by rw [w124187]; exact mul_le_mul_of_nonneg_left hnx w736210
  have w630788 : w142498 (γ • v) ≤ G * A := by rw [w124187]; exact mul_le_mul_of_nonneg_left w867565 w736210
  have w881088 : w142498 (γ • w) ≤ G * A := by rw [w124187]; exact mul_le_mul_of_nonneg_left w653346 w736210
  have w246304 : w142498 ((t * γ) • r) ≤ G * A := by
    rw [w124187, norm_mul, mul_pow]
    have : ‖t‖ ^ 2 ≤ 1 := by nlinarith
    calc ‖t‖ ^ 2 * G * w142498 r ≤ 1 * G * A :=
          mul_le_mul (mul_le_mul_of_nonneg_right this w736210) hnr (w584610 r) (by positivity)
      _ = G * A := by ring
  have h1 : w142498 (q - γ • x) ≤ 2 * w142498 q + 2 * (G * A) := by linarith [w138283 q (γ • x)]
  have h2 : w142498 (u - γ • v) ≤ 2 * w142498 u + 2 * (G * A) := by linarith [w138283 u (γ • v)]
  have h3 : w142498 (k - γ • w - (t * γ) • r) ≤ 4 * w142498 k + 6 * (G * A) := by
    linarith [w138283 (k - γ • w) ((t * γ) • r), w138283 k (γ • w)]
  have w001722 : 0 ≤ A * S := mul_nonneg w671926 hS0
  have w258903 : w142498 p + w142498 (q - γ • x) + w142498 (u - γ • v) + w142498 (k - γ • w - (t * γ) • r) ≤ (4 + 10 * A) * S := by
    have e : (4 + 10 * A) * S = 4 * S + 10 * (A * S) := by ring
    rw [e]; linarith
  have w887312 : w142498 p + w142498 (q - γ • x) ≤ (4 + 10 * A) * S := by
    linarith [w584610 (u - γ • v), w584610 (k - γ • w - (t * γ) • r)]
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, K₀ = 8 * (4 + 10 * A) + 32 * A + 1 := ⟨_, rfl⟩
  rw [← hK₀] at w137697
  have hCS : 0 ≤ (4 + 10 * A) * S := by positivity
  obtain ⟨N₃, hN₃⟩ : ∃ N₃ : ℝ, N₃ = w142498 (p + t • (q - γ • x) + t ^ 2 • (u - γ • v) + t ^ 3 • (k - γ • w - (t * γ) • r)) -
      (w142498 p + 2 * (t * (star p ⬝ᵥ (q - γ • x))).re +
        (‖t‖ ^ 2 * w142498 (q - γ • x) + 2 * (t ^ 2 * (star p ⬝ᵥ (u - γ • v))).re)) := ⟨_, rfl⟩
  have w240417 := w770340.w631385 p (q - γ • x) (u - γ • v) (k - γ • w - (t * γ) • r) t w038255
  rw [← hN₃] at w240417
  obtain ⟨d₃, hd₃⟩ : ∃ d₃ : ℝ, d₃ = w142498 (x + t • v + t ^ 2 • w + t ^ 3 • r) -
      (w142498 x + 2 * (t * (star x ⬝ᵥ v)).re + (‖t‖ ^ 2 * w142498 v + 2 * (t ^ 2 * (star x ⬝ᵥ w)).re)) := ⟨_, rfl⟩
  have w121947 := w770340.w631385 x v w r t w038255
  rw [← hd₃] at w121947
  have w795422 : ∀ z : ℂ, ∀ a b : v506607 N, ∀ j : ℕ, |2 * (z ^ j * (star a ⬝ᵥ b)).re| ≤ 2 * ‖z‖ ^ j * (w142498 a + w142498 b) := by
    intro z a b j
    rw [abs_mul, abs_two, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 2)
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (w290462 a b) (by positivity)
  have w640889 := w795422 t p (q - γ • x) 1
  have w584730 := w795422 t p (u - γ • v) 2
  have w583583 := w795422 t x v 1
  have w306603 := w795422 t x w 2
  simp only [pow_one] at w640889 w583583
  have w000344 : 0 ≤ ‖t‖ ^ 3 := by positivity
  have w654578 : 0 ≤ ‖t‖ ^ 2 := by positivity
  have hx0 := w584610 x
  have w961853 := w584610 v
  obtain ⟨w176785, w344305⟩ : ∃ w176785 : ℝ, w176785 = (4 + 10 * A) * S := ⟨_, rfl⟩
  rw [← w344305] at w258903 w887312 hCS
  have hK1 : 8 * w176785 ≤ K₀ * S := by
    have e : K₀ * S = 8 * w176785 + 32 * (A * S) + S := by rw [hK₀, w344305]; ring
    rw [e]; linarith
  have w331735 : 2 * w176785 ≤ K₀ * S := by linarith
  have hK2 : 4 * A ≤ K₀ := by rw [hK₀]; linarith
  have hp1 : w142498 p ≤ K₀ * S := by linarith
  have w322517 : w142498 p + w142498 (q - γ • x) + w142498 (u - γ • v) ≤ w176785 := by
    linarith [w584610 (k - γ • w - (t * γ) • r)]
  have hm1 := mul_le_mul_of_nonneg_left w887312 w846707
  have w293533 := mul_le_mul_of_nonneg_left w331735 w846707
  have w304552 := mul_le_mul_of_nonneg_left w322517 w654578
  have w741462 := mul_le_mul_of_nonneg_left w331735 w654578
  have w078760 := mul_le_mul_of_nonneg_left w258903 w000344
  have w080558 := mul_le_mul_of_nonneg_left hK1 w000344
  have hxv : w142498 x + w142498 v ≤ 2 * A := by linarith
  have w110546 := mul_le_mul_of_nonneg_left hxv w846707
  have w850461 := mul_le_mul_of_nonneg_left hK2 w846707
  have hxw : w142498 v + 2 * (w142498 x + w142498 w) ≤ 5 * A := by linarith
  have w469865 := mul_le_mul_of_nonneg_left hxw w654578
  have w973044 : 5 * A * ‖t‖ ^ 2 ≤ K₀ * ‖t‖ ^ 2 := mul_le_mul_of_nonneg_right (by rw [hK₀]; linarith) w654578
  have w856717 : w142498 x + w142498 v + w142498 w + w142498 r ≤ 4 * A := by linarith
  have w999239 := mul_le_mul_of_nonneg_left w856717 w000344
  have w330663 : 32 * A * ‖t‖ ^ 3 ≤ K₀ * ‖t‖ ^ 3 := mul_le_mul_of_nonneg_right (by rw [hK₀]; linarith) w000344
  obtain ⟨hpos, w700477⟩ := w137697 (w142498 p) (2 * (t * (star p ⬝ᵥ (q - γ • x))).re)
    (‖t‖ ^ 2 * w142498 (q - γ • x) + 2 * (t ^ 2 * (star p ⬝ᵥ (u - γ • v))).re) N₃
    (w142498 x) (2 * (t * (star x ⬝ᵥ v)).re) (‖t‖ ^ 2 * w142498 v + 2 * (t ^ 2 * (star x ⬝ᵥ w)).re) d₃ S ‖t‖ hS0 w846707 w742455 w978027
    (by rw [abs_of_nonneg hp0]; exact hp1)
    (by refine w640889.trans ?_; linarith)
    (by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg w654578, abs_of_nonneg (w584610 _)]
      have := mul_nonneg w654578 hp0
      have := mul_nonneg w654578 (w584610 (q - γ • x))
      linarith)
    (by refine w240417.trans ?_; linarith)
    (by refine w583583.trans ?_; linarith)
    (by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg w654578, abs_of_nonneg w961853]
      linarith)
    (by refine w121947.trans ?_; linarith)
  have hsum : w142498 p + 2 * (t * (star p ⬝ᵥ (q - γ • x))).re +
      (‖t‖ ^ 2 * w142498 (q - γ • x) + 2 * (t ^ 2 * (star p ⬝ᵥ (u - γ • v))).re) + N₃ =
      w142498 (p + t • (q - γ • x) + t ^ 2 • (u - γ • v) + t ^ 3 • (k - γ • w - (t * γ) • r)) := by
    rw [hN₃]; ring
  have w881833 : w142498 x + 2 * (t * (star x ⬝ᵥ v)).re + (‖t‖ ^ 2 * w142498 v + 2 * (t ^ 2 * (star x ⬝ᵥ w)).re) + d₃ =
      w142498 (x + t • v + t ^ 2 • w + t ^ 3 • r) := by
    rw [hd₃]; ring
  rw [hsum, w881833] at w700477
  have hx' : 0 < w142498 x := hm.trans_le w978027
  have w378092 : w043995 x v p q γ = (w142498 (q - γ • x) + ‖star x ⬝ᵥ v / (w142498 x : ℂ)‖ ^ 2 * w142498 p -
      2 * (star x ⬝ᵥ v / (w142498 x : ℂ) * star (star p ⬝ᵥ (q - γ • x))).re -
      (w142498 x * w142498 v - ‖star x ⬝ᵥ v‖ ^ 2) / w142498 x ^ 2 * w142498 p) / w142498 x := by
    rw [w043995, w540380]; rfl
  rw [w248791, w071005, w378092, ← w842227 t _ _ _ _ _ _ _ _ hx']
  have := le_abs_self (w142498 (p + t • (q - γ • x) + t ^ 2 • (u - γ • v) + t ^ 3 • (k - γ • w - (t * γ) • r)) /
      w142498 (x + t • v + t ^ 2 • w + t ^ 3 • r) -
      (w142498 p / w142498 x + (2 * (t * (star p ⬝ᵥ (q - γ • x))).re / w142498 x - w142498 p * (2 * (t * (star x ⬝ᵥ v)).re) / w142498 x ^ 2) +
        ((‖t‖ ^ 2 * w142498 (q - γ • x) + 2 * (t ^ 2 * (star p ⬝ᵥ (u - γ • v))).re) / w142498 x -
          2 * (t * (star p ⬝ᵥ (q - γ • x))).re * (2 * (t * (star x ⬝ᵥ v)).re) / w142498 x ^ 2 +
          w142498 p * ((2 * (t * (star x ⬝ᵥ v)).re) ^ 2 / w142498 x ^ 3 -
            (‖t‖ ^ 2 * w142498 v + 2 * (t ^ 2 * (star x ⬝ᵥ w)).re) / w142498 x ^ 2))))
  linarith


private lemma w524542 (v : v506607 N) : w142498 v ≤ N * ‖v‖ ^ 2 := by
  unfold w142498
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin N, ‖v‖ ^ 2 := by
        gcongr with i; exact norm_le_pi_norm v i
    _ = N * ‖v‖ ^ 2 := by simp

private lemma w173346 {n : ℕ} {C : Cone N n} {T : ℝ} {X : ℂ → v506607 N} {B L}
    (h : C.w369756 T X B L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    1 / ((N + 1) * max T 1) ^ 2 ≤ w142498 (X z) := by
  have h1 : L z 0 ⬝ᵥ X z = 1 := by simpa using (h.1 z hz).2 0 0
  have hL : ‖L z‖ ≤ T := h.2.2.2.2.1 z hz
  have w262360 : ∀ i, ‖L z 0 i‖ ≤ T := fun i => ((norm_le_pi_norm (L z 0) i).trans (norm_le_pi_norm (L z) 0)).trans hL
  have hle : 1 ≤ N * T * ‖X z‖ := by
    calc (1 : ℝ) = ‖L z 0 ⬝ᵥ X z‖ := by simp [h1]
      _ ≤ ∑ i, ‖L z 0 i * X z i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin N, T * ‖X z‖ := by
          gcongr with i
          rw [norm_mul]
          exact mul_le_mul (w262360 i) (norm_le_pi_norm (X z) i) (norm_nonneg _) ((norm_nonneg _).trans (w262360 i))
      _ = N * T * ‖X z‖ := by simp [mul_assoc]
  have hc : 0 < ((N : ℝ) + 1) * max T 1 := by positivity
  have w690640 : (N : ℝ) * T ≤ (N + 1) * max T 1 := by
    have : T ≤ max T 1 := le_max_left _ _
    have : (1 : ℝ) ≤ max T 1 := le_max_right _ _
    nlinarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
  have hX : 1 ≤ (N + 1) * max T 1 * ‖X z‖ := by
    nlinarith [norm_nonneg (X z)]
  have hX' : 1 / ((N + 1) * max T 1) ≤ ‖X z‖ := by
    rw [div_le_iff₀ hc]; linarith
  calc 1 / ((N + 1) * max T 1) ^ 2 = (1 / ((N + 1) * max T 1)) ^ 2 := by rw [one_div_pow]
    _ ≤ ‖X z‖ ^ 2 := by gcongr
    _ ≤ w142498 (X z) := w612437 _

private lemma w490142 {f : ℂ → v506607 N} {z : ℂ} (hf : ContinuousAt f z) :
    ContinuousAt (fun x => w142498 (f x)) z :=
  w086785.continuousAt.comp hf

private lemma w703608 {f g : ℂ → v506607 N} {z : ℂ} (hf : ContinuousAt f z)
    (hg : ContinuousAt g z) : ContinuousAt (fun x => star (f x) ⬝ᵥ g x) z := by
  unfold dotProduct
  refine tendsto_finsetSum _ fun i _ => ?_
  exact (((continuous_apply i).continuousAt.comp hf).star).mul ((continuous_apply i).continuousAt.comp hg)

private lemma w547354 {X V W : ℂ → v506607 N} {a : ℂ → ℂ} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hV : AnalyticOnNhd ℂ V (closedBall 0 1)) (hW : AnalyticOnNhd ℂ W (closedBall 0 1))
    (ha : AnalyticOnNhd ℂ a (closedBall 0 1)) (w966046 : ∀ z ∈ closedBall (0 : ℂ) 1, 0 < w142498 (X z)) :
    ContinuousOn (fun z => w248791 (X z) (V z) (deriv X z) (deriv V z) (deriv a z)) (closedBall 0 1) ∧
    ContinuousOn (fun z => w071005 (X z) (V z) (W z) (deriv X z) (deriv V z) (deriv W z) (deriv a z))
      (closedBall 0 1) ∧
    ContinuousOn (fun z => w043995 (X z) (V z) (deriv X z) (deriv V z) (deriv a z)) (closedBall 0 1) ∧
    ContinuousOn (fun z => w142498 (deriv X z) / w142498 (X z)) (closedBall 0 1) := by
  have key : ∀ z ∈ closedBall (0 : ℂ) 1,
      ContinuousAt (fun z => w248791 (X z) (V z) (deriv X z) (deriv V z) (deriv a z)) z ∧
      ContinuousAt (fun z => w071005 (X z) (V z) (W z) (deriv X z) (deriv V z) (deriv W z) (deriv a z)) z ∧
      ContinuousAt (fun z => w043995 (X z) (V z) (deriv X z) (deriv V z) (deriv a z)) z ∧
      ContinuousAt (fun z => w142498 (deriv X z) / w142498 (X z)) z := by
    intro z hz
    have h0 : w142498 (X z) ≠ 0 := (w966046 z hz).ne'
    have w918091 : (w142498 (X z) : ℂ) ≠ 0 := by exact_mod_cast h0
    have w766565 : ContinuousAt X z := (hX z hz).continuousAt
    have w246706 : ContinuousAt V z := (hV z hz).continuousAt
    have w333408 : ContinuousAt W z := (hW z hz).continuousAt
    have w213926 : ContinuousAt (deriv X) z := (hX z hz).deriv.continuousAt
    have w078122 : ContinuousAt (deriv V) z := (hV z hz).deriv.continuousAt
    have w188576 : ContinuousAt (deriv W) z := (hW z hz).deriv.continuousAt
    have ca' : ContinuousAt (deriv a) z := (ha z hz).deriv.continuousAt
    have w974855 := w490142 w766565
    have w328840 := w490142 w213926
    have w596134 := w703608 w766565 w246706
    have w987376 := w703608 w766565 w333408
    have d1 := w703608 w213926 (w078122.sub (ca'.smul w766565))
    have d2 := w703608 w213926 (w188576.sub (ca'.smul w246706))
    have cn : ContinuousAt (fun x => (w142498 (X x) : ℂ)) z := Complex.continuous_ofReal.continuousAt.comp w974855
    have cp : ContinuousAt (fun x => (w142498 (deriv X x) : ℂ)) z := Complex.continuous_ofReal.continuousAt.comp w328840
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold w248791
      exact ((continuousAt_const.mul d1).div cn w918091).sub
        (((continuousAt_const.mul cp).mul w596134).div (cn.pow 2) (pow_ne_zero 2 w918091))
    · unfold w071005
      exact ((((continuousAt_const.mul d2).div cn w918091).sub
        (((continuousAt_const.mul d1).mul w596134).div (cn.pow 2) (pow_ne_zero 2 w918091))).add
        (((continuousAt_const.mul cp).mul (w596134.pow 2)).div (cn.pow 3) (pow_ne_zero 3 w918091))).sub
        (((continuousAt_const.mul cp).mul w987376).div (cn.pow 2) (pow_ne_zero 2 w918091))
    · unfold w043995 w189011
      refine ContinuousAt.div ?_ w974855 h0
      refine ContinuousAt.sub ?_ (ContinuousAt.mul ?_ w328840)
      · exact w490142 ((w078122.sub (ca'.smul w766565)).sub ((w596134.div cn w918091).smul w213926))
      · exact ((w974855.mul (w490142 w246706)).sub (w596134.norm.pow 2)).div (w974855.pow 2) (pow_ne_zero 2 h0)
    · exact w328840.div w974855 h0
  exact ⟨fun z hz => (key z hz).1.continuousWithinAt, fun z hz => (key z hz).2.1.continuousWithinAt,
    fun z hz => (key z hz).2.2.1.continuousWithinAt, fun z hz => (key z hz).2.2.2.continuousWithinAt⟩

private lemma w525099 {E : Type} [NormedAddCommGroup E] {f : ℂ → E}
    (hf : ContinuousOn f (closedBall 0 1)) : IntegrableOn f (ball 0 1) :=
  (hf.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall

private lemma w818736 {f : ℂ → v506607 N} (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    IntegrableOn (fun z => w142498 (deriv f z)) (ball 0 1) ∧ IntegrableOn (fun z => ‖deriv f z‖ ^ 2) (ball 0 1) := by
  have c : ContinuousOn (deriv f) (closedBall 0 1) := hf.deriv.continuousOn
  exact ⟨w525099 (w086785.comp_continuousOn c),
    w525099 ((continuous_norm.comp_continuousOn c).pow 2)⟩

private lemma w031772 {T : ℝ} {f : ℂ → v506607 N} (hf : w646351 T f) :
    ∫ z in ball (0 : ℂ) 1, w142498 (deriv f z) ≤ N * T := by
  obtain ⟨h1, h2⟩ := w818736 hf.1
  calc ∫ z in ball (0 : ℂ) 1, w142498 (deriv f z) ≤ ∫ z in ball (0 : ℂ) 1, (N : ℝ) * ‖deriv f z‖ ^ 2 :=
        integral_mono h1 (h2.const_mul _) fun z => w524542 _
    _ = N * ∫ z in ball (0 : ℂ) 1, ‖deriv f z‖ ^ 2 := integral_const_mul _ _
    _ ≤ N * T := mul_le_mul_of_nonneg_left hf.2.2 (Nat.cast_nonneg _)

private lemma w334514 (b : ℝ) (w625884 w702705 : ℂ) (s : ℝ) :
    Real.circleAverage (fun t => b + (t * w625884).re + (t ^ 2 * w702705).re) 0 s = b := by
  set g : ℂ → ℂ := fun t => (b : ℂ) + t * w625884 + t ^ 2 * w702705 with hg
  have hd : Differentiable ℂ g := by fun_prop
  have e : (fun t : ℂ => b + (t * w625884).re + (t ^ 2 * w702705).re) = Complex.reCLM ∘ g := by
    funext t; simp [g]
  rw [e, ContinuousLinearMap.circleAverage_comp_comm _ (hd.continuous.continuousOn.circleIntegrable'),
    hd.diffContOnCl.circleAverage]
  simp [g]

private lemma w429504 {X V W R Y : ℂ → v506607 N} (t : ℂ) (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hV : AnalyticOnNhd ℂ V (closedBall 0 1)) (hW : AnalyticOnNhd ℂ W (closedBall 0 1))
    (hR : AnalyticOnNhd ℂ R (closedBall 0 1))
    (hY : ∀ z ∈ closedBall (0 : ℂ) 1, Y z = X z + t • V z + t ^ 2 • W z + t ^ 3 • R z) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    deriv Y z = deriv X z + t • deriv V z + t ^ 2 • deriv W z + t ^ 3 • deriv R z := by
  have w100591 : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
  have heq : Y =ᶠ[𝓝 z] fun z => X z + t • V z + t ^ 2 • W z + t ^ 3 • R z := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw using hY w (ball_subset_closedBall hw)
  rw [heq.deriv_eq]
  exact ((((hX z w100591).differentiableAt.hasDerivAt.add ((hV z w100591).differentiableAt.hasDerivAt.const_smul t)).add
    ((hW z w100591).differentiableAt.hasDerivAt.const_smul (t ^ 2))).add
      ((hR z w100591).differentiableAt.hasDerivAt.const_smul (t ^ 3))).deriv

private lemma w086026 (a : ℂ → ℂ) (Y : ℂ → v506607 N) (t : ℂ)
    (hY : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ Y z) (ha : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ a z) :
    w075430 (fun z => exp (-t * a z) • Y z) =
      ∫ z in ball (0 : ℂ) 1, w142498 (deriv Y z - (t * deriv a z) • Y z) / w142498 (Y z) := by
  unfold w075430
  refine setIntegral_congr_fun measurableSet_ball (fun z hz => ?_)
  have h1 : HasDerivAt (fun z => exp (-t * a z)) (exp (-t * a z) * (-t * deriv a z)) z :=
    ((ha z hz).hasDerivAt.const_mul (-t)).cexp
  have hd : HasDerivAt (fun z => exp (-t * a z) • Y z) (exp (-t * a z) • (deriv Y z - (t * deriv a z) • Y z)) z := by
    convert h1.smul (hY z hz).hasDerivAt using 1
    rw [smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul]
    congr 2
    ring
  simp only [hd.deriv, w124187]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (exp_ne_zero _)))

private lemma w077782 {ρ s : ℝ} {Y : ℂ → ℂ → v506607 N} {a : ℂ → ℂ}
    (hY : ∀ t ∈ ball (0 : ℂ) ρ, ∀ z ∈ closedBall (0 : ℂ) 1,
      AnalyticAt ℂ (fun p : ℂ × ℂ => Y p.1 p.2) (t, z) ∧ Y t z ≠ 0)
    (ha : AnalyticOnNhd ℂ a (closedBall 0 1)) (w054901 : s < ρ) :
    ContinuousOn (fun t => w075430 fun z => exp (-t * a z) • Y t z) (sphere 0 s) := by
  rcases lt_or_ge s 0 with hs | hs
  · rw [sphere_eq_empty_of_neg hs]
    exact continuousOn_empty _
  set F : ℂ × ℂ → v506607 N := fun p => Y p.1 p.2 with w517647
  have hsub : ∀ t ∈ sphere (0 : ℂ) s, t ∈ ball (0 : ℂ) ρ := fun t ht => by
    rw [mem_sphere_zero_iff_norm] at ht
    rw [mem_ball_zero_iff]
    linarith
  have w197245 : ∀ t ∈ ball (0 : ℂ) ρ, ∀ z ∈ closedBall (0 : ℂ) 1,
      HasDerivAt (Y t) (fderiv ℂ F (t, z) (0, 1)) z := by
    intro t ht z hz
    have h1 : HasDerivAt (fun z : ℂ => (t, z)) ((0 : ℂ), (1 : ℂ)) z :=
      (hasDerivAt_const z t).prodMk (hasDerivAt_id z)
    exact (hY t ht z hz).1.differentiableAt.hasFDerivAt.comp_hasDerivAt z h1
  have hda : ContinuousOn (deriv a) (closedBall 0 1) := ha.deriv.continuousOn
  set G : ℂ × ℂ → ℝ := fun q => w142498 (fderiv ℂ F q (0, 1) - (q.1 * deriv a q.2) • F q) / w142498 (F q) with w281082
  have hG : ContinuousOn G (sphere (0 : ℂ) s ×ˢ closedBall (0 : ℂ) 1) := by
    intro q hq
    have h1 : q.1 ∈ ball (0 : ℂ) ρ := hsub _ hq.1
    have h2 : q.2 ∈ closedBall (0 : ℂ) 1 := hq.2
    have hA : AnalyticAt ℂ F q := (hY q.1 h1 q.2 h2).1
    have hFc : ContinuousAt F q := hA.continuousAt
    have w733988 : ContinuousAt (fun q => fderiv ℂ F q (0, 1)) q :=
      hA.fderiv.continuousAt.clm_apply continuousAt_const
    have hac : ContinuousWithinAt (fun q : ℂ × ℂ => deriv a q.2) (sphere (0 : ℂ) s ×ˢ closedBall (0 : ℂ) 1) q :=
      (hda q.2 h2).comp continuousAt_snd.continuousWithinAt (fun q hq => hq.2)
    exact (w086785.continuousAt.comp_continuousWithinAt (w733988.continuousWithinAt.sub
      ((continuousAt_fst.continuousWithinAt.mul hac).smul hFc.continuousWithinAt))).div
      (w086785.continuousAt.comp_continuousWithinAt hFc.continuousWithinAt)
      (w257996 (hY q.1 h1 q.2 h2).2)
  obtain ⟨Cb, w155199⟩ := ((isCompact_sphere (0 : ℂ) s).prod (isCompact_closedBall (0 : ℂ) 1)).exists_bound_of_continuousOn hG
  have heq : EqOn (fun t => w075430 fun z => exp (-t * a z) • Y t z) (fun t => ∫ z in ball (0 : ℂ) 1, G (t, z))
      (sphere 0 s) := by
    intro t ht
    have w537519 := hsub t ht
    simp only
    rw [w086026 a (Y t) t (fun z hz => (w197245 t w537519 z (ball_subset_closedBall hz)).differentiableAt)
      (fun z hz => (ha z (ball_subset_closedBall hz)).differentiableAt)]
    refine setIntegral_congr_fun measurableSet_ball (fun z hz => ?_)
    simp only [w281082, w517647, (w197245 t w537519 z (ball_subset_closedBall hz)).deriv]
  refine ContinuousOn.congr ?_ heq
  refine continuousOn_of_dominated (bound := fun _ => Cb) (fun t ht => ?_) (fun t ht => ?_) ?_ ?_
  · exact (hG.comp (by fun_prop : Continuous fun z : ℂ => (t, z)).continuousOn
      (fun z hz => ⟨ht, ball_subset_closedBall hz⟩)).aestronglyMeasurable measurableSet_ball
  · exact ae_restrict_of_forall_mem measurableSet_ball (fun z hz => w155199 (t, z) ⟨ht, ball_subset_closedBall hz⟩)
  · exact integrableOn_const
  · exact ae_restrict_of_forall_mem measurableSet_ball (fun z hz =>
      hG.comp (by fun_prop : Continuous fun t : ℂ => (t, z)).continuousOn
        (fun t ht => ⟨ht, ball_subset_closedBall hz⟩))

theorem w942518 : w302656 := by
  intro N n C ρ T hρ η hη
  set m : ℝ := 1 / ((N + 1) * max T 1) ^ 2 with w206037
  have hm : 0 < m := by
    have : 0 < ((N : ℝ) + 1) * max T 1 := mul_pos (by positivity) (lt_max_of_lt_right one_pos)
    positivity
  obtain ⟨K, s₀, hK, hs₀, w912463⟩ := w328425 N T m hm
  set Q : ℝ := K * (4 * N * T + T) with hQ
  have hε : 0 < min ρ (min s₀ (η / (|Q| + 1))) := lt_min hρ (lt_min hs₀ (by positivity))
  filter_upwards [Ioo_mem_nhdsGT hε] with s hs
  obtain ⟨hs0, w211589⟩ := hs
  have w054901 : s < ρ := lt_of_lt_of_le w211589 (min_le_left _ _)
  have w226183 : s ≤ s₀ := (lt_of_lt_of_le w211589 ((min_le_right _ _).trans (min_le_left _ _))).le
  have w034466 : s * Q ≤ η := by
    have h1 : s < η / (|Q| + 1) := lt_of_lt_of_le w211589 ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : s * (|Q| + 1) < η := (lt_div_iff₀ (by positivity)).1 h1
    nlinarith [le_abs_self Q, abs_nonneg Q]
  intro X B L V Y a hF hV hY ha w404379
  obtain ⟨w617340, w755456, w287275, w836084⟩ := hF
  obtain ⟨w817816, W, R, w703229, hR⟩ := hY
  have w966046 : ∀ z ∈ closedBall (0 : ℂ) 1, m ≤ w142498 (X z) := fun z hz =>
    w173346 ⟨w617340, w755456, w287275, w836084⟩ hz
  have w437185 : ∀ z ∈ closedBall (0 : ℂ) 1, 0 < w142498 (X z) := fun z hz => hm.trans_le (w966046 z hz)
  have hcont : ContinuousOn (fun t => w075430 fun z => exp (-t * a z) • Y t z) (sphere 0 s) :=
    w077782 (fun t ht z hz => ⟨(w817816 t ht z hz).1, (w817816 t ht z hz).2.1⟩) ha w054901
  have hint : CircleIntegrable (fun t => w075430 fun z => exp (-t * a z) • Y t z) 0 s :=
    hcont.circleIntegrable hs0.le
  refine ⟨hint, ?_⟩
  obtain ⟨hc₁, hc₂, hc₃, hc₀⟩ := w547354 w755456.1 hV.1 w703229.1 ha w437185
  set w625884 : ℂ := ∫ z in ball (0 : ℂ) 1, w248791 (X z) (V z) (deriv X z) (deriv V z) (deriv a z) with hℓ₁
  set w702705 : ℂ := ∫ z in ball (0 : ℂ) 1,
    w071005 (X z) (V z) (W z) (deriv X z) (deriv V z) (deriv W z) (deriv a z) with hℓ₂
  set b : ℝ := w075430 X + s ^ 2 * (w521612 X V a + η) with hb
  have w437290 : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ a z := fun z hz =>
    (ha z (ball_subset_closedBall hz)).differentiableAt
  have hI₁ : IntegrableOn (fun z => w248791 (X z) (V z) (deriv X z) (deriv V z) (deriv a z)) (ball 0 1) :=
    w525099 hc₁
  have hI₂ : IntegrableOn
      (fun z => w071005 (X z) (V z) (W z) (deriv X z) (deriv V z) (deriv W z) (deriv a z)) (ball 0 1) :=
    w525099 hc₂
  have hI₃ : IntegrableOn (fun z => w043995 (X z) (V z) (deriv X z) (deriv V z) (deriv a z)) (ball 0 1) :=
    w525099 hc₃
  have hI₀ : IntegrableOn (fun z => w142498 (deriv X z) / w142498 (X z)) (ball 0 1) :=
    w525099 hc₀
  have w754444 : IntegrableOn (fun z => ‖deriv a z‖ ^ 2) (ball 0 1) :=
    w525099 ((ha.deriv.continuousOn).norm.pow 2)
  have key : ∀ t ∈ sphere (0 : ℂ) |s|, (w075430 fun z => exp (-t * a z) • Y t z) ≤
      b + (t * w625884).re + (t ^ 2 * w702705).re := by
    intro t ht
    have w082701 : ‖t‖ = s := by rwa [mem_sphere_zero_iff_norm, abs_of_pos hs0] at ht
    have w537519 : t ∈ ball (0 : ℂ) ρ := by rw [mem_ball_zero_iff, w082701]; exact w054901
    obtain ⟨hRb, w107729, -, -⟩ := hR t w537519
    have w948063 : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ (Y t) z := fun z hz =>
      ((w817816 t w537519 z (ball_subset_closedBall hz)).1.comp (analyticAt_const.prod analyticAt_id)).differentiableAt
    rw [w086026 a (Y t) t w948063 w437290]
    have hIS := w818736 w755456.1
    have w623020 := w818736 hV.1
    have w458667 := w818736 w703229.1
    have hIR := w818736 hRb.1
    have w167635 : ∀ z ∈ ball (0 : ℂ) 1, w142498 (deriv (Y t) z - (t * deriv a z) • Y t z) / w142498 (Y t z) ≤
        w142498 (deriv X z) / w142498 (X z) + (t * w248791 (X z) (V z) (deriv X z) (deriv V z) (deriv a z)).re +
          (t ^ 2 * w071005 (X z) (V z) (W z) (deriv X z) (deriv V z) (deriv W z) (deriv a z)).re +
          ‖t‖ ^ 2 * w043995 (X z) (V z) (deriv X z) (deriv V z) (deriv a z) +
          K * ‖t‖ ^ 3 * (w142498 (deriv X z) + w142498 (deriv V z) + w142498 (deriv W z) + w142498 (deriv (R t) z) +
            ‖deriv a z‖ ^ 2) := by
      intro z hz
      have w100591 := ball_subset_closedBall hz
      rw [w429504 t w755456.1 hV.1 w703229.1 hRb.1 w107729 hz, w107729 z w100591]
      exact w912463 _ _ _ _ _ _ _ _ _ _ (w755456.2.1 z w100591) (hV.2.1 z w100591) (w703229.2.1 z w100591) (hRb.2.1 z w100591)
        (w966046 z w100591) (w082701 ▸ w226183)
    have w795422 : ∀ (c : ℂ) (f : ℂ → ℂ), IntegrableOn f (ball 0 1) →
        ∫ z in ball (0 : ℂ) 1, (c * f z).re = (c * ∫ z in ball (0 : ℂ) 1, f z).re := by
      intro c f hf
      rw [← integral_const_mul]
      exact integral_re (hf.const_mul c)
    calc (∫ z in ball (0 : ℂ) 1, w142498 (deriv (Y t) z - (t * deriv a z) • Y t z) / w142498 (Y t z))
        ≤ ∫ z in ball (0 : ℂ) 1, (w142498 (deriv X z) / w142498 (X z) +
            (t * w248791 (X z) (V z) (deriv X z) (deriv V z) (deriv a z)).re +
            (t ^ 2 * w071005 (X z) (V z) (W z) (deriv X z) (deriv V z) (deriv W z) (deriv a z)).re +
            ‖t‖ ^ 2 * w043995 (X z) (V z) (deriv X z) (deriv V z) (deriv a z) +
            K * ‖t‖ ^ 3 * (w142498 (deriv X z) + w142498 (deriv V z) + w142498 (deriv W z) + w142498 (deriv (R t) z) +
              ‖deriv a z‖ ^ 2)) := by
          refine integral_mono_of_nonneg ?_ ?_ ?_
          · exact ae_restrict_of_forall_mem measurableSet_ball fun z _ =>
              div_nonneg (Finset.sum_nonneg fun i _ => by positivity) (Finset.sum_nonneg fun i _ => by positivity)
          · exact ((((hI₀.add (hI₁.const_mul t).re).add (hI₂.const_mul (t ^ 2)).re).add
              (hI₃.const_mul _)).add ((((((hIS.1.add w623020.1).add w458667.1).add hIR.1).add w754444)).const_mul _))
          · exact ae_restrict_of_forall_mem measurableSet_ball w167635
      _ = w075430 X + (t * w625884).re + (t ^ 2 * w702705).re + ‖t‖ ^ 2 * w521612 X V a +
            K * ‖t‖ ^ 3 * ((∫ z in ball (0 : ℂ) 1, w142498 (deriv X z)) + (∫ z in ball (0 : ℂ) 1, w142498 (deriv V z)) +
              (∫ z in ball (0 : ℂ) 1, w142498 (deriv W z)) + (∫ z in ball (0 : ℂ) 1, w142498 (deriv (R t) z)) +
              ∫ z in ball (0 : ℂ) 1, ‖deriv a z‖ ^ 2) := by
          rw [integral_add, integral_add, integral_add, integral_add, integral_const_mul, integral_const_mul,
            integral_add, integral_add, integral_add, integral_add, w795422 t _ hI₁, w795422 (t ^ 2) _ hI₂]
          · rfl
          all_goals first
            | exact hI₀ | exact (hI₁.const_mul t).re | exact (hI₂.const_mul (t ^ 2)).re
            | exact hI₃.const_mul _ | exact hIS.1 | exact w623020.1 | exact w458667.1 | exact hIR.1 | exact w754444
            | exact hIS.1.add w623020.1 | exact (hIS.1.add w623020.1).add w458667.1 | exact ((hIS.1.add w623020.1).add w458667.1).add hIR.1
            | exact (((((hIS.1.add w623020.1).add w458667.1).add hIR.1).add w754444)).const_mul _
            | exact hI₀.add (hI₁.const_mul t).re | exact (hI₀.add (hI₁.const_mul t).re).add (hI₂.const_mul (t ^ 2)).re
            | exact ((hI₀.add (hI₁.const_mul t).re).add (hI₂.const_mul (t ^ 2)).re).add (hI₃.const_mul _)
      _ ≤ b + (t * w625884).re + (t ^ 2 * w702705).re := by
          have h1 := w031772 w755456
          have h2 := w031772 hV
          have h3 := w031772 w703229
          have h4 := w031772 hRb
          rw [w082701, hb]
          have h5 : K * s ^ 3 * ((∫ z in ball (0 : ℂ) 1, w142498 (deriv X z)) + (∫ z in ball (0 : ℂ) 1, w142498 (deriv V z)) +
              (∫ z in ball (0 : ℂ) 1, w142498 (deriv W z)) + (∫ z in ball (0 : ℂ) 1, w142498 (deriv (R t) z)) +
              ∫ z in ball (0 : ℂ) 1, ‖deriv a z‖ ^ 2) ≤ K * s ^ 3 * (4 * N * T + T) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          have w911673 : K * s ^ 3 * (4 * N * T + T) ≤ s ^ 2 * η := by
            have : K * s ^ 3 * (4 * N * T + T) = s ^ 2 * (s * Q) := by rw [hQ]; ring
            rw [this]; exact mul_le_mul_of_nonneg_left w034466 (by positivity)
          nlinarith
  calc Real.circleAverage (fun t => w075430 fun z => exp (-t * a z) • Y t z) 0 s
      ≤ Real.circleAverage (fun t => b + (t * w625884).re + (t ^ 2 * w702705).re) 0 s :=
        Real.circleAverage_mono hint (ContinuousOn.circleIntegrable' (by fun_prop)) key
    _ = b := w334514 b w625884 w702705 s

end w439130.w772194
