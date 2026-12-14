module
public import P.M84098
public import P.M89921
public import P.M32419
public import P.M42796
public import P.M14995
public import P.M88502
public import P.M16642

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L) {sc : w816080} {β : L ≃ₐ[ℚ] L}

private theorem w302148 {e r Λ N : ℝ} (he : 0 < e) (hr : 10 ^ 4 ≤ r) (w270717 : 1 ≤ e * r)
    (hΛ : r ^ 20 ≤ Λ) (hN : N ≤ 10 ^ 5 * r ^ 7) : N / (e ^ 2 / (24 * r ^ 2) * Λ) ≤ 1 / 4 := by
  have hr0 : 0 < r := by linarith
  have w437587 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  rw [div_le_iff₀ (by positivity)]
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
  have h3 : 10 ^ 5 * r ^ 7 ≤ r ^ 16 / 96 := by
    rw [le_div_iff₀ (by norm_num)]
    have w004267 : (10 : ℝ) ^ 36 ≤ r ^ 9 := by
      calc (10 : ℝ) ^ 36 = (10 ^ 4) ^ 9 := by norm_num
        _ ≤ r ^ 9 := pow_le_pow_left₀ (by norm_num) hr _
    have : r ^ 16 = r ^ 7 * r ^ 9 := by ring
    rw [this]
    nlinarith [pow_pos hr0 7]
  linarith

private theorem w907178 {d c G w358701 e r : ℝ} (hr : 10 ^ 4 ≤ r) (he : 0 < e) (hinv : 1 / e ≤ r)
    (hdr : d ≤ r) (hc0 : 0 ≤ c) (w652731 : c ≤ r) (w736210 : 0 ≤ G) (w793207 : G ≤ r) (w986458 : G ≤ r ^ 2)
    (w566543 : 0 ≤ w358701) (w897961 : w358701 ≤ r ^ 2) :
    d * (G + (G + c * (G + 1) + 10 * c * (G + w358701 + 1) * Real.log (r ^ 2)) +
      c * (3 * r ^ 2) * (2 * (3 * r ^ 2) / e)) ≤ 10 ^ 5 * r ^ 7 := by
  have hr0 : 0 < r := by linarith
  have h1r : 1 ≤ r := by linarith
  have hr1 : 1 ≤ r ^ 2 := by nlinarith only [hr]
  have w418901 : Real.log (r ^ 2) ≤ 2 * r := by
    rw [Real.log_pow]
    have := Real.log_le_sub_one_of_pos hr0
    push_cast
    linarith
  have w661078 : 0 ≤ Real.log (r ^ 2) := Real.log_nonneg hr1
  have hA1 : c * (G + 1) ≤ r * (r + 1) := mul_le_mul w652731 (by linarith) (by linarith) hr0.le
  have w834795 : c * (G + w358701 + 1) ≤ r * (3 * r ^ 2) := mul_le_mul w652731 (by linarith) (by linarith) hr0.le
  have hA2 : 10 * c * (G + w358701 + 1) * Real.log (r ^ 2) ≤ 60 * r ^ 4 := by
    have h1 := mul_le_mul w834795 w418901 w661078 (by positivity)
    have e1 : 10 * c * (G + w358701 + 1) * Real.log (r ^ 2) = 10 * (c * (G + w358701 + 1) * Real.log (r ^ 2)) := by ring
    have e2 : r * (3 * r ^ 2) * (2 * r) = 6 * r ^ 4 := by ring
    linarith
  have w427030 : c * (3 * r ^ 2) * (2 * (3 * r ^ 2) / e) ≤ 18 * r ^ 6 := by
    have w694113 : c * (3 * r ^ 2) * (2 * (3 * r ^ 2) / e) = 18 * r ^ 4 * (c * (1 / e)) := by
      field_simp
      ring
    have h1 : c * (1 / e) ≤ r * r := mul_le_mul w652731 hinv (by positivity) hr0.le
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 18 * r ^ 4)
    have w033666 : 18 * r ^ 4 * (r * r) = 18 * r ^ 6 := by ring
    linarith
  have hp1 : r ≤ r ^ 6 := by
    calc r = r ^ 1 := (pow_one r).symm
      _ ≤ r ^ 6 := pow_le_pow_right₀ h1r (by norm_num)
  have hp2 : r ^ 2 ≤ r ^ 6 := pow_le_pow_right₀ h1r (by norm_num)
  have w431311 : r ^ 4 ≤ r ^ 6 := pow_le_pow_right₀ h1r (by norm_num)
  have t1 : 0 ≤ c * (G + 1) := mul_nonneg hc0 (by linarith)
  have t2 : 0 ≤ 10 * c * (G + w358701 + 1) * Real.log (r ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc0) (by linarith)) w661078
  have w823203 : 0 ≤ c * (3 * r ^ 2) * (2 * (3 * r ^ 2) / e) :=
    mul_nonneg (mul_nonneg hc0 (by positivity)) (by positivity)
  have w671926 : 0 ≤ G + (G + c * (G + 1) + 10 * c * (G + w358701 + 1) * Real.log (r ^ 2)) +
      c * (3 * r ^ 2) * (2 * (3 * r ^ 2) / e) := by linarith
  have hA : G + (G + c * (G + 1) + 10 * c * (G + w358701 + 1) * Real.log (r ^ 2)) +
      c * (3 * r ^ 2) * (2 * (3 * r ^ 2) / e) ≤ 100 * r ^ 6 := by
    have w574061 : r * (r + 1) = r ^ 2 + r := by ring
    linarith
  calc _ ≤ r * (G + (G + c * (G + 1) + 10 * c * (G + w358701 + 1) * Real.log (r ^ 2)) +
        c * (3 * r ^ 2) * (2 * (3 * r ^ 2) / e)) := mul_le_mul_of_nonneg_right hdr w671926
    _ ≤ r * (100 * r ^ 6) := mul_le_mul_of_nonneg_left hA hr0.le
    _ = 100 * r ^ 7 := by ring
    _ ≤ 10 ^ 5 * r ^ 7 := by have := pow_pos hr0 7; linarith

set_option maxHeartbeats 800000 in
private theorem w178017.w221275 {q w166199 : ℕ} [NeZero q] [NeZero w166199] {b a : ℕ → ℝ → ℝ≥0} (J : w.w514595 sc β q b)
    (hc : w.w809109 ≤ sc.T) (w173335 : w.w514595 sc β w166199 a) {Z X : w131897 → w778835 w.D q} {U₀ : w131897 → w778835 w.D w166199}
    (hZU : w369767 (v908891 Z U₀)) (hX : w369767 X) {τ₀ : ℝ} (w242663 : τ₀ ≤ 1 / 4)
    (w169242 : v780494 (fun o => w.w623945 β X o ≠ w.w623945 β Z o + w.w623945 β U₀ o) ≤ τ₀)
    (w424931 : ∀ {w680947 w045498 wz : w.W.M.F}, dist w680947 (w173335.Y U₀) ≤ sc.e →
      dist wz (w173335.Y U₀ ⊞₂ w851296 w.W Z) ≤ 3 * sc.e → ∀ {P : Nat.Primes}, P ∈ sc.ω.S →
      (∀ E : w131897 → ZMod ((P : ℕ) ^ sc.n), w.w625872 P sc.n sc.τ E (w.w623945 β X) →
        dist (w.v040221 P (J.Y X)) (w.v886128.v439092 P sc.n b E) ≤ sc.e) →
      (∀ E : w131897 → ZMod ((P : ℕ) ^ sc.n), w.w625872 P sc.n sc.τ E (w.w623945 β U₀) →
        dist (w.v040221 P (w173335.Y U₀)) (w.v886128.v439092 P sc.n a E) ≤ sc.e) →
      dist (w.v040221 P wz) (w.v040221 P w680947 ⊞₂ w.v040221 P w045498) ≤ sc.e →
      dist (w.v040221 P w045498) (w851296 (w.A.res P) Z) ≤ sc.e →
      dist (w.v040221 P (J.Y X)) (w.v040221 P (w173335.Y U₀ ⊞₂ w851296 w.W Z)) ^ 2 ≤
        w225675 (J.Y X) ^ 2 + w225675 (w173335.Y U₀ ⊞₂ w851296 w.W Z) ^ 2 - 2 * w081091 sc.n b a +
          2 * (sc.e * w225675 (w173335.Y U₀ ⊞₂ w851296 w.W Z) +
            (7 * sc.e + 4 * w176568 (2 * τ₀ + 2 * sc.τ) sc.T) * (w225675 (J.Y X) + sc.e))) :
    w081091 sc.n b a - 1000 * √sc.T * (sc.e + w176568 (2 * τ₀ + 2 * sc.τ) sc.T) ≤
      w530770 (J.Y X) (w173335.Y U₀ ⊞₂ w851296 w.W Z) := by
  obtain ⟨w336062, w079495, -⟩ := w250976.1 hZU
  have w512847 : Loc Z := w336062.1
  have hω : w.w231743 sc.ω := J.w131364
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
  have w647906 : 0 ≤ τ₀ := (v724198.w814336 _).trans w169242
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
  set z := w173335.Y U₀ ⊞₂ w851296 w.W Z with w287964
  have hx2 : w225675 x ≤ 2 * w605006 := J.w847700 w hX
  have w158765 : w225675 (w173335.Y U₀) ≤ 2 * w605006 := w173335.w847700 w w079495
  have w523757 : H Z ≤ sc.T := by
    rw [w369767.H w336062, w.w024311, Nat.cast_pow, Real.log_pow]
    exact J.w221366
  have hf : w225675 (w851296 w.W Z) ≤ w605006 := by
    rw [← Real.sqrt_sq (show 0 ≤ w225675 (w851296 w.W Z) from dist_nonneg), w761826 w512847]
    exact Real.sqrt_le_sqrt w523757
  have hz3 : w225675 z ≤ 3 * w605006 := by
    have h := w539883.w933315 (w173335.Y U₀) (w851296 w.W Z) 0 0
    rw [w539883.w360789] at h
    show dist z 0 ≤ _
    unfold w225675 at w158765 hf
    linarith
  have hx0 : 0 ≤ w225675 x := dist_nonneg
  have w333658 : 0 ≤ w225675 z := dist_nonneg
  obtain ⟨hr, w644889, w986458, w897961, hBf, hδ, w715732⟩ := w848711 (by linarith : 100 ≤ sc.G) he he1
  have hHG : H Z ≤ sc.G ^ 2 := by nlinarith only [w523757, w743664, hT]
  have w358290 : sc.G ≤ sc.G / sc.e / 100 := by
    rw [le_div_iff₀ (by norm_num), le_div_iff₀ he]
    nlinarith only [he1, w743664, hT]
  have w387251 : w.w809109 ≤ sc.G / sc.e / 100 := hc.trans (w743664.trans w358290)
  have w628739 : 0 ≤ w.w809109 := le_trans (Nat.cast_nonneg _) w.w284840
  have w079947 : w.w809109 * (sc.G + 1) ≤ (sc.G / sc.e) ^ 2 := by
    have h1 : w.w809109 * (sc.G + 1) ≤ sc.G / sc.e / 100 * (sc.G / sc.e / 100 + 1) :=
      mul_le_mul w387251 (by linarith) (by linarith) (by linarith)
    nlinarith only [h1, hr]
  have w234599 : w.w809109 ≤ (sc.G / sc.e) ^ 2 := by nlinarith only [w387251, hr]
  obtain ⟨w045498, hyf, w641150, w945032⟩ := w883580.Field.v690086.w254753 w w512847 (σ := sc.G) (δ := sc.e) (by linarith) he
    (by linarith) hHG
  obtain ⟨w680947, hya, hda⟩ := w173335.approx U₀ w079495
  have hΛ : ((sc.G / sc.e) ^ 2) ^ 10 ≤ sc.ω.Λ := by rw [← pow_mul]; exact sc.w659948
  obtain ⟨wz, hwz, w653034, w892596⟩ := w883580.Field.v690086.w429240 w sc.ω hω (S := (sc.G / sc.e) ^ 2) (δ := sc.e) w715732 w234599
    hδ (by linarith) w986458 w897961 w986458 w079947 hΛ hya hyf
  have w146891 : dist wz z ≤ 3 * sc.e := by
    have h := w539883.w933315 w680947 w045498 (w173335.Y U₀) (w851296 w.W Z)
    linarith [dist_triangle wz (w680947 ⊞₂ w045498) z]
  have w338755 : w.v090508 z (sc.G + 20 * sc.G * (1 + Real.log (sc.G / sc.e)) + sc.e)
      (sc.G + w.w809109 * (sc.G + 1) + 10 * w.w809109 * (sc.G + 20 * sc.G * (1 + Real.log (sc.G / sc.e)) + 1) *
        Real.log ((sc.G / sc.e) ^ 2)) (3 * sc.e) := ⟨wz, hwz, w146891⟩
  set ρ := sc.e * w225675 z + (7 * sc.e + 4 * φ) * (w225675 x + sc.e) with w287924
  set Q := w225675 x ^ 2 + w225675 z ^ 2 - 2 * w081091 sc.n b a + 2 * ρ with w282223
  have hN := v052466.w953472.v873474 sc.ω (v052466.w953472.v873474 sc.ω (J.names X hX) (w173335.names U₀ w079495)) w892596
  have w146890 : ∀ P ∈ sc.ω.S, ((∀ E : w131897 → ZMod ((P : ℕ) ^ sc.n), w.w625872 P sc.n sc.τ E (w.w623945 β X) →
      dist (w.v040221 P x) (w.v886128.v439092 P sc.n b E) ≤ sc.e) ∧ (∀ E : w131897 → ZMod ((P : ℕ) ^ sc.n),
      w.w625872 P sc.n sc.τ E (w.w623945 β U₀) → dist (w.v040221 P (w173335.Y U₀)) (w.v886128.v439092 P sc.n a E) ≤ sc.e)) ∧
      (dist (w.v040221 P wz) (w.v040221 P w680947 ⊞₂ w.v040221 P w045498) ≤ sc.e ∧
        dist w680947 w045498 ≤ dist (w.v040221 P w680947) (w.v040221 P w045498) + sc.e) →
      dist (w.v040221 P x) (w.v040221 P z) ^ 2 ≤ Q := fun P hP h =>
    w424931 hda w146891 hP h.1.1 h.1.2 h.2.1 (w945032 P (hω hP))
  have hN' : sc.ω.w953472 (sc.e + sc.e + sc.e) fun P => dist (w.v040221 P x) (w.v040221 P z) ≤ √Q :=
    v052466.w953472.mono sc.ω hN le_rfl fun P hP h => Real.le_sqrt_of_sq_le (w146890 P hP h)
  have w307765 : 0 ≤ Q := by
    obtain ⟨P, hP, hPQ⟩ := v052466.w953472.exists sc.ω hN (by linarith)
    have := w146890 P hP hPQ
    nlinarith [sq_nonneg (dist (w.v040221 P x) (w.v040221 P z))]
  set r := sc.G / sc.e with w125413
  have hr0 : 0 < r := by linarith
  have h1r : 1 ≤ r := by linarith
  have hr1 : 1 ≤ r ^ 2 := by nlinarith only [hr]
  have w418901 : Real.log (r ^ 2) ≤ 2 * r := by
    rw [Real.log_pow]
    have := Real.log_le_sub_one_of_pos hr0
    push_cast
    linarith
  have w661078 : 0 ≤ Real.log (r ^ 2) := Real.log_nonneg hr1
  set w358701 := 20 * sc.G * (1 + Real.log (sc.G / sc.e)) with w294305
  have w566543 : 0 ≤ w358701 := by
    have : 0 ≤ Real.log r := Real.log_nonneg h1r
    rw [w294305]
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
  have hS : sc.G + 2 * sc.e ≤ 3 * r ^ 2 := by linarith
  have hS' : sc.G + w358701 + sc.e + 2 * sc.e ≤ 3 * r ^ 2 := by linarith
  have hK : 0 < sc.e ^ 2 / (24 * r ^ 2) := by positivity
  have hinv : 1 / sc.e ≤ r := by rw [div_le_iff₀ he]; linarith
  have w793207 : sc.G ≤ r := by linarith
  have w163574 : w.w809109 ≤ r := by linarith
  have hdr : (Fintype.card w.D : ℝ) ≤ r := w.w284840.trans w163574
  have w743545 := w907178 hr he hinv hdr w628739 w163574 (by linarith) w793207 w986458 w566543 w897961
  have w837239 : r ^ 20 ≤ sc.ω.Λ := sc.w659948
  have w060301 := w302148 he hr w644889 w837239 w743545
  have hd := w.w761885 (J.approx X hX) w338755 he hS hS' hK sc.ω hω hN' (by linarith)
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
  linarith only [w282223, w502324, w354342, w004806, hρ, w441559, w131025, w059844, w648453]

theorem w178017.w256365 {q w166199 : ℕ} [NeZero q] [NeZero w166199] {b a : ℕ → ℝ → ℝ≥0} (J : w.w514595 sc β q b)
    (hc : w.w809109 ≤ sc.T) (w173335 : w.w514595 sc β w166199 a) {Z X : w131897 → w778835 w.D q} {U₀ : w131897 → w778835 w.D w166199}
    (hZU : w369767 (v908891 Z U₀)) (hX : w369767 X) {τ₀ : ℝ} (w242663 : τ₀ ≤ 1 / 4)
    (w169242 : v780494 (fun o => w.w623945 β X o ≠ w.w623945 β Z o + w.w623945 β U₀ o) ≤ τ₀) :
    w081091 sc.n b a - 1000 * √sc.T * (sc.e + w176568 (2 * τ₀ + 2 * sc.τ) sc.T) ≤
      w530770 (J.Y X) (w173335.Y U₀ ⊞₂ w851296 w.W Z) := by
  exact w.w221275 J hc w173335 hZU hX w242663 w169242 @fun _ _ _ hda w653034 _ hP h1 h2 h3 h4 =>
    w.w871488 J w173335 hZU hX ((v724198.w814336 _).trans w169242) w242663 w169242 hda w653034 hP h1 h2 h3 h4

end w883580.Field.v690086
