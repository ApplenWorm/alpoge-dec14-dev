module
public import P.M91284
public import P.M34049
public import P.M64312

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w357961.w903466

variable (w : w178017) {sc : w816080}

theorem w056741 (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : 0 ≤ w081091 n a b :=
  Finset.sum_nonneg fun m _ => setIntegral_nonneg measurableSet_Ioi fun μ hμ =>
    div_nonneg (mul_nonneg (a m μ).2 (b m μ).2) (le_of_lt hμ)

theorem w929279 {e r Λ N : ℝ} (he : 0 < e) (hr : 10 ^ 4 ≤ r) (w270717 : 1 ≤ e * r) (hΛ : r ^ 20 ≤ Λ)
    (hN : N ≤ 10 ^ 5 * r ^ 5) : N / (e ^ 2 / (24 * r ^ 2) * Λ) ≤ 1 / 4 := by
  have hr0 : 0 < r := by linarith
  have w437587 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  rw [div_le_iff₀ (by positivity)]
  have w206190 : (10 : ℝ) ^ 44 ≤ r ^ 11 := by
    calc (10 : ℝ) ^ 44 = (10 ^ 4) ^ 11 := by norm_num
      _ ≤ r ^ 11 := pow_le_pow_left₀ (by norm_num) hr _
  have hK : r ^ 16 / 96 ≤ 1 / 4 * (e ^ 2 / (24 * r ^ 2) * Λ) := by
    have h1 : 1 / 4 * (e ^ 2 / (24 * r ^ 2) * Λ) = (e * r) ^ 2 * Λ / (96 * r ^ 4) := by
      field_simp
      ring
    rw [h1, div_le_div_iff₀ (by norm_num) (by positivity)]
    have w860464 : 1 ≤ (e * r) ^ 2 := one_le_pow₀ w270717
    have h2 : r ^ 20 ≤ (e * r) ^ 2 * Λ :=
      calc r ^ 20 ≤ 1 * Λ := by linarith
        _ ≤ (e * r) ^ 2 * Λ := mul_le_mul_of_nonneg_right w860464 w437587.le
    have h3 : r ^ 16 * (96 * r ^ 4) = 96 * r ^ 20 := by ring
    nlinarith only [h2, h3]
  have h3 : 10 ^ 5 * r ^ 5 ≤ r ^ 16 / 96 := by
    rw [le_div_iff₀ (by norm_num)]
    have : r ^ 16 = r ^ 5 * r ^ 11 := by ring
    rw [this]
    nlinarith [pow_pos hr0 5]
  linarith

theorem w848711 {G e : ℝ} (hG : 100 ≤ G) (he : 0 < e) (he1 : e ≤ 1 / 100) :
    10 ^ 4 ≤ G / e ∧ 1 ≤ e * (G / e) ∧ G ≤ (G / e) ^ 2 ∧ 20 * G * (1 + Real.log (G / e)) ≤ (G / e) ^ 2 ∧
      2000 * (G + 1) ≤ (G / e) ^ 2 ∧ 1 / (G / e) ^ 2 ≤ e ∧ 100 ≤ (G / e) ^ 2 := by
  have w270717 : e * (G / e) = G := by field_simp
  set r := G / e
  have hr : 10 ^ 4 ≤ r := by
    have : 10 ^ 4 * e ≤ G := by linarith
    calc (10 : ℝ) ^ 4 = 10 ^ 4 * e / e := by field_simp
      _ ≤ G / e := div_le_div_of_nonneg_right this he.le
  have hr0 : 0 < r := by linarith
  have w793207 : G ≤ r / 100 := by
    have := mul_le_mul_of_nonneg_right he1 hr0.le
    linarith
  have w227885 : r ≤ r ^ 2 / 10 ^ 4 := by nlinarith only [hr, hr0]
  have w418901 : Real.log r ≤ r := (Real.log_le_sub_one_of_pos hr0).trans (by linarith)
  have w661078 : 0 ≤ Real.log r := Real.log_nonneg (by linarith)
  have hR : 20 * G * (1 + Real.log r) ≤ 20 * (r / 100) * (2 * r) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  refine ⟨hr, by rw [w270717]; linarith, by nlinarith only [w793207, w227885, hr], by nlinarith only [hR, hr], ?_, ?_,
    by nlinarith only [hr]⟩
  · nlinarith only [w793207, w227885, hr]
  · rw [div_le_iff₀ (by positivity)]
    have : 1 ≤ e * r := by rw [w270717]; linarith
    nlinarith only [this, hr]

theorem w178017.w256365 {q w166199 : ℕ} [NeZero q] [NeZero w166199] {b a : ℕ → ℝ → ℝ≥0} (J : w.w514595 sc q b)
    (w173335 : w.w514595 sc w166199 a) {Z X : w131897 → ZMod q} {U₀ : w131897 → ZMod w166199} (hZU : w369767 (v908891 Z U₀)) (hX : w369767 X)
    {τ₀ : ℝ} (w242663 : τ₀ ≤ 1 / 4) (w169242 : v780494 (fun ω => w136914 X ω ≠ w136914 Z ω + w136914 U₀ ω) ≤ τ₀) :
    w081091 sc.n b a - 1000 * √sc.T * (sc.e + w176568 (2 * τ₀ + 2 * sc.τ) sc.T) ≤
      w530770 (J.Y X) (w173335.Y U₀ ⊞₂ w851296 w.A.tow058570 Z) := by
  obtain ⟨w336062, w079495, -⟩ := w250976.1 hZU
  have w512847 : Loc Z := w336062.1
  have w647906 : 0 ≤ τ₀ := (v724198.w814336 _).trans w169242
  have he := sc.w126749
  have hT := sc.w487912
  have w743664 := sc.w935568
  have hτ := sc.w282656
  have he1 : sc.e ≤ 1 / 100 := sc.w174030.trans (one_div_le_one_div_of_le (by norm_num) sc.w487912)
  have hτ1 : sc.τ ≤ 1 / 100 := by
    have := sc.w840497
    have w860464 : sc.e / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h2' : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T := pow_le_of_le_one (by positivity) w860464 (by norm_num)
    have w977972 : sc.e / sc.T ≤ sc.e := div_le_self he.le (by linarith)
    linarith
  set w605006 := √sc.T with w040967
  have w054511 : w605006 ^ 2 = sc.T := Real.sq_sqrt (by linarith)
  have w941848 : 10 ≤ w605006 := by
    rw [w040967, show (10 : ℝ) = √(10 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  set φ := w176568 (2 * τ₀ + 2 * sc.τ) sc.T with w700043
  have w018247 : 0 ≤ φ := Real.sqrt_nonneg _
  have w692752 : φ ≤ 2 * w605006 := by
    have hb := Real.binEntropy_le_log_two (p := 2 * τ₀ + 2 * sc.τ)
    have hl := Real.log_two_lt_d9
    have h4 : Real.binEntropy (2 * τ₀ + 2 * sc.τ) + (2 * τ₀ + 2 * sc.τ) * sc.T ≤ (2 * w605006) ^ 2 := by
      have : (2 * τ₀ + 2 * sc.τ) * sc.T ≤ 1 * sc.T := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      nlinarith
    rw [w700043, w176568]
    calc √(Real.binEntropy (2 * τ₀ + 2 * sc.τ) + (2 * τ₀ + 2 * sc.τ) * sc.T) ≤ √((2 * w605006) ^ 2) :=
          Real.sqrt_le_sqrt h4
      _ = 2 * w605006 := Real.sqrt_sq (by linarith)
  set x := J.Y X with w366543
  set z := w173335.Y U₀ ⊞₂ w851296 w.A.tow058570 Z with w287964
  have hx2 : w225675 x ≤ 2 * w605006 := J.w847700 w hX
  have w158765 : w225675 (w173335.Y U₀) ≤ 2 * w605006 := w173335.w847700 w w079495
  have w523757 : H Z ≤ sc.T := by
    rw [w369767.H w336062, ZMod.card]
    exact J.w221366
  have hf : w225675 (w851296 w.A.tow058570 Z) ≤ w605006 := by
    rw [← Real.sqrt_sq (show 0 ≤ w225675 (w851296 w.A.tow058570 Z) from dist_nonneg), w761826 w512847]
    exact Real.sqrt_le_sqrt w523757
  have hz3 : w225675 z ≤ 3 * w605006 := by
    have h := w539883.w933315 (w173335.Y U₀) (w851296 w.A.tow058570 Z) 0 0
    rw [w539883.w360789] at h
    show dist z 0 ≤ _
    unfold w225675 at w158765 hf
    linarith
  have hx0 : 0 ≤ w225675 x := dist_nonneg
  have w333658 : 0 ≤ w225675 z := dist_nonneg
  obtain ⟨hr, w644889, w986458, w897961, hBf, hδ, w715732⟩ := w848711 (by linarith : 100 ≤ sc.G) he he1
  have hHG : H Z ≤ sc.G ^ 2 := by nlinarith only [w523757, w743664, hT]
  obtain ⟨w045498, hyf, w641150, w945032⟩ := w254753 w.w727006 w512847 (σ := sc.G) (δ := sc.e) (by linarith) he
    (by linarith) hHG
  obtain ⟨w680947, hya, hda⟩ := w173335.approx U₀ w079495
  have hΛ : ((sc.G / sc.e) ^ 2) ^ 10 ≤ sc.ω.Λ := by rw [← pow_mul]; exact sc.w659948
  obtain ⟨wz, hwz, w653034, w892596⟩ := w429240 w.w727006 sc.ω (S := (sc.G / sc.e) ^ 2) (δ := sc.e) w715732 hδ
    (by linarith) w986458 w897961 w986458 hBf hΛ hya hyf
  have w146891 : dist wz z ≤ 3 * sc.e := by
    have h := w539883.w933315 w680947 w045498 (w173335.Y U₀) (w851296 w.A.tow058570 Z)
    linarith [dist_triangle wz (w680947 ⊞₂ w045498) z]
  have w338755 : w.v090508 z (sc.G + 20 * sc.G * (1 + Real.log (sc.G / sc.e)) + sc.e)
      (sc.G + 2000 * (sc.G + 1) + 10 ^ 4 * (sc.G + 20 * sc.G * (1 + Real.log (sc.G / sc.e)) + 1) *
        Real.log ((sc.G / sc.e) ^ 2)) (3 * sc.e) := ⟨wz, hwz, w146891⟩
  set ρ := sc.e * w225675 z + (7 * sc.e + 4 * φ) * (w225675 x + sc.e) with w287924
  set Q := w225675 x ^ 2 + w225675 z ^ 2 - 2 * w081091 sc.n b a + 2 * ρ with w282223
  have hN := v052466.w953472.v873474 sc.ω (v052466.w953472.v873474 sc.ω (J.names X hX) (w173335.names U₀ w079495)) w892596
  have w424931 : ∀ P ∈ sc.ω.S, ((∀ E : w131897 → ZMod ((P : ℕ) ^ sc.n), w239044 sc.τ E (w136914 X) →
      dist (w.A.w420401 P x) (w.v439092 P sc.n b E) ≤ sc.e) ∧ (∀ E : w131897 → ZMod ((P : ℕ) ^ sc.n), w239044 sc.τ E (w136914 U₀) →
      dist (w.A.w420401 P (w173335.Y U₀)) (w.v439092 P sc.n a E) ≤ sc.e)) ∧
      (dist (w.A.w420401 P wz) (w.A.w420401 P w680947 ⊞₂ w.A.w420401 P w045498) ≤ sc.e ∧
        dist w680947 w045498 ≤ dist (w.A.w420401 P w680947) (w.A.w420401 P w045498) + sc.e) →
      dist (w.A.w420401 P x) (w.A.w420401 P z) ^ 2 ≤ Q := fun P hP h =>
    w.w871488 J w173335 hZU hX w647906 w242663 w169242 hda w146891 hP h.1.1 h.1.2 h.2.1 (w945032 P)
  have hN' : sc.ω.w953472 (sc.e + sc.e + sc.e) fun P => dist (w.A.w420401 P x) (w.A.w420401 P z) ≤ √Q :=
    v052466.w953472.mono sc.ω hN le_rfl fun P hP h => Real.le_sqrt_of_sq_le (w424931 P hP h)
  have w307765 : 0 ≤ Q := by
    obtain ⟨P, hP, hPQ⟩ := v052466.w953472.exists sc.ω hN (by linarith)
    have := w424931 P hP hPQ
    nlinarith [sq_nonneg (dist (w.A.w420401 P x) (w.A.w420401 P z))]
  set r := sc.G / sc.e with w125413
  have hr0 : 0 < r := by linarith
  have hr1 : 1 ≤ r ^ 2 := by nlinarith only [hr]
  have w418901 : Real.log (r ^ 2) ≤ 2 * r := by
    rw [Real.log_pow]
    have := Real.log_le_sub_one_of_pos hr0
    push_cast
    linarith
  have w661078 : 0 ≤ Real.log (r ^ 2) := Real.log_nonneg hr1
  set w358701 := 20 * sc.G * (1 + Real.log (sc.G / sc.e)) with w294305
  have hS : sc.G + 2 * sc.e ≤ 3 * r ^ 2 := by linarith
  have hS' : sc.G + w358701 + sc.e + 2 * sc.e ≤ 3 * r ^ 2 := by linarith
  have hK : 0 < sc.e ^ 2 / (24 * r ^ 2) := by positivity
  have hinv : 1 / sc.e ≤ r := by rw [div_le_iff₀ he]; linarith
  have w443466 : sc.G + (sc.G + 2000 * (sc.G + 1) + 10 ^ 4 * (sc.G + w358701 + 1) * Real.log (r ^ 2)) +
      2000 * (3 * r ^ 2) * (2 * (3 * r ^ 2) / sc.e) ≤ 10 ^ 5 * r ^ 5 := by
    have h1 : 10 ^ 4 * (sc.G + w358701 + 1) * Real.log (r ^ 2) ≤ 10 ^ 4 * (3 * r ^ 2) * (2 * r) :=
      mul_le_mul (by linarith) w418901 w661078 (by positivity)
    have h2 : 2000 * (3 * r ^ 2) * (2 * (3 * r ^ 2) / sc.e) = 36000 * r ^ 4 * (1 / sc.e) := by
      field_simp
      ring
    have h3 : r ^ 4 * (1 / sc.e) ≤ r ^ 4 * r := mul_le_mul_of_nonneg_left hinv (by positivity)
    have h4 : r ^ 2 ≤ r ^ 5 / 10 ^ 12 := by
      rw [le_div_iff₀ (by norm_num)]
      have : (10 : ℝ) ^ 12 ≤ r ^ 3 := by
        calc (10 : ℝ) ^ 12 = (10 ^ 4) ^ 3 := by norm_num
          _ ≤ r ^ 3 := pow_le_pow_left₀ (by norm_num) hr _
      nlinarith only [this, hr1]
    have h5 : r ^ 3 ≤ r ^ 5 / 10 ^ 8 := by
      rw [le_div_iff₀ (by norm_num)]
      have : (10 : ℝ) ^ 8 ≤ r ^ 2 := by
        calc (10 : ℝ) ^ 8 = (10 ^ 4) ^ 2 := by norm_num
          _ ≤ r ^ 2 := pow_le_pow_left₀ (by norm_num) hr _
      nlinarith only [this, pow_pos hr0 3]
    have w911673 : 10 ^ 4 * (3 * r ^ 2) * (2 * r) = 60000 * r ^ 3 := by ring
    have h7 : r ^ 4 * r = r ^ 5 := by ring
    linarith
  have w837239 : r ^ 20 ≤ sc.ω.Λ := sc.w659948
  have w060301 := w929279 he hr w644889 w837239 w443466
  have hd := w.w761885 (J.approx X hX) w338755 he hS hS' hK sc.ω hN' (by linarith)
  have w376869 : √(8 * (3 * r ^ 2) * (sc.e ^ 2 / (24 * r ^ 2))) = sc.e := by
    rw [show 8 * (3 * r ^ 2) * (sc.e ^ 2 / (24 * r ^ 2)) = sc.e ^ 2 by field_simp; ring]
    exact Real.sqrt_sq he.le
  rw [w376869] at hd
  have hd' : dist x z ≤ √Q + 17 * sc.e := by linarith
  have w736210 := w056741 sc.n b a
  have w653026 : sc.e * w225675 z ≤ sc.e * (3 * w605006) := mul_le_mul_of_nonneg_left hz3 he.le
  have w337119 : (7 * sc.e + 4 * φ) * (w225675 x + sc.e) ≤ (7 * sc.e + 4 * φ) * (2 * w605006 + sc.e) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hρ : ρ ≤ 17 * (sc.e * w605006) + 7 * sc.e ^ 2 + 8 * (φ * w605006) + 4 * (sc.e * φ) := by
    have : (7 * sc.e + 4 * φ) * (2 * w605006 + sc.e) =
        14 * (sc.e * w605006) + 7 * sc.e ^ 2 + 8 * (φ * w605006) + 4 * (sc.e * φ) := by ring
    linarith
  have w251178 : sc.e * w605006 ≤ w605006 / 100 := by nlinarith only [he1, w941848]
  have w441559 : sc.e ^ 2 ≤ sc.e * w605006 := by nlinarith only [he, he1, w941848]
  have w131025 : sc.e * φ ≤ φ * w605006 := by nlinarith only [he1, w941848, w018247]
  have w398641 : φ * w605006 ≤ 2 * w605006 ^ 2 := by nlinarith only [w692752, w941848]
  have w795413 : w605006 ≤ w605006 ^ 2 / 10 := by nlinarith only [w941848]
  have w501123 : w225675 x ^ 2 ≤ 4 * w605006 ^ 2 := by nlinarith only [hx2, hx0]
  have w219380 : w225675 z ^ 2 ≤ 9 * w605006 ^ 2 := by nlinarith only [hz3, w333658]
  have w311777 : Q ≤ (7 * w605006) ^ 2 := by
    rw [w282223]
    nlinarith only [w501123, w219380, hρ, w736210, w251178, w441559, w131025, w398641, w795413, w941848]
  have hsq : √Q ≤ 7 * w605006 := (Real.sqrt_le_sqrt w311777).trans_eq (Real.sqrt_sq (by linarith))
  have w502324 : dist x z ^ 2 ≤ (√Q + 17 * sc.e) ^ 2 := pow_le_pow_left₀ dist_nonneg hd' 2
  have w354342 : (√Q + 17 * sc.e) ^ 2 = Q + 34 * (sc.e * √Q) + 289 * sc.e ^ 2 := by
    have := Real.sq_sqrt w307765
    nlinarith only [this]
  have w004806 : sc.e * √Q ≤ 7 * (sc.e * w605006) := by nlinarith only [hsq, he]
  have hip : w530770 x z = (w225675 x ^ 2 + w225675 z ^ 2 - dist x z ^ 2) / 2 := rfl
  rw [hip]
  have hgoal : 1000 * w605006 * (sc.e + φ) = 1000 * (sc.e * w605006) + 1000 * (φ * w605006) := by ring
  rw [hgoal]
  have w059844 : 0 ≤ sc.e * w605006 := by positivity
  have w648453 : 0 ≤ φ * w605006 := mul_nonneg w018247 (by linarith)
  linarith [w282223, w502324, w354342, w004806, hρ, w441559, w131025]

end w883580
