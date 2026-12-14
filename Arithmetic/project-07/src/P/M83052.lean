module
public import P.M88718
public import P.M79420
public import P.M15808
public import P.M30428

@[expose] public section

noncomputable section
namespace w439130.v648205.w626428
namespace w315208
open MvPolynomial
open scoped Polynomial

theorem w652644 (k : ℕ) (e₁ A G y w V s : ℝ) (he₁ : 0 < e₁) (hA : 0 ≤ A) (hG : 0 ≤ G)
    (hy : 1 ≤ y) (w986095 : 2 * G / e₁ ≤ y) (hw : 1 ≤ w) (hV : 0 ≤ V)
    (h : e₁ * |s| * y ^ k ≤ A * y ^ (k - 1) * w ^ (k - 1) * V + G * y ^ (k - 1) * (1 + |s|))
    (hk : 1 ≤ k) :
    |s| * y ≤ 2 * (A + G) / e₁ * w ^ (k - 1) * (1 + V) := by
  have hyk : y ^ k = y ^ (k - 1) * y := by rw [← pow_succ]; congr 1; omega
  have hy0 : 0 < y ^ (k - 1) := by positivity
  have w312585 : G ≤ e₁ * y / 2 := by rw [div_le_iff₀ he₁] at w986095; linarith
  have hs := abs_nonneg s
  have hw1 : 1 ≤ w ^ (k - 1) := one_le_pow₀ hw
  have key : e₁ / 2 * (|s| * y) ≤ A * w ^ (k - 1) * V + G := by
    have h2 : y ^ (k - 1) * (e₁ / 2 * (|s| * y)) ≤ y ^ (k - 1) * (A * w ^ (k - 1) * V + G) := by
      rw [hyk] at h
      nlinarith [mul_le_mul_of_nonneg_left w312585 (mul_nonneg hy0.le hs)]
    exact le_of_mul_le_mul_left h2 hy0
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ he₁]
  nlinarith [mul_nonneg hA (mul_nonneg (sub_nonneg.2 hw1) hV), mul_nonneg hG (sub_nonneg.2 hw1),
    mul_nonneg hG hV, mul_nonneg (mul_nonneg hG (sub_nonneg.2 hw1)) hV, mul_nonneg hA hV]

theorem w441998 (k L : ℕ) (ε₀ K y V : ℝ) (hL : ε₀ * L ≤ 1 / 2) (hK : 0 ≤ K)
    (hy : 1 ≤ y) (hV : 0 ≤ V) (h : y ≤ K * (y ^ ε₀) ^ L * (1 + V) ^ (2 * k + 1)) :
    y ≤ K ^ 2 * (1 + V) ^ (4 * k + 2) := by
  have hy0 : 0 < y := by linarith
  have hw : (y ^ ε₀) ^ L ≤ Real.sqrt y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hy hL
  have hX : 0 ≤ (1 + V) ^ (2 * k + 1) := by positivity
  have h1 : Real.sqrt y * Real.sqrt y ≤ K * Real.sqrt y * (1 + V) ^ (2 * k + 1) := by
    rw [Real.mul_self_sqrt hy0.le]
    calc y ≤ K * (y ^ ε₀) ^ L * (1 + V) ^ (2 * k + 1) := h
      _ ≤ K * Real.sqrt y * (1 + V) ^ (2 * k + 1) := by gcongr
  have hsq : 0 < Real.sqrt y := Real.sqrt_pos.2 hy0
  have h2 : Real.sqrt y ≤ K * (1 + V) ^ (2 * k + 1) := by
    have : Real.sqrt y * Real.sqrt y ≤ Real.sqrt y * (K * (1 + V) ^ (2 * k + 1)) := by linarith
    exact le_of_mul_le_mul_left this hsq
  have h3 := mul_self_le_mul_self hsq.le h2
  rw [Real.mul_self_sqrt hy0.le] at h3
  calc y ≤ K * (1 + V) ^ (2 * k + 1) * (K * (1 + V) ^ (2 * k + 1)) := h3
    _ = K ^ 2 * (1 + V) ^ (4 * k + 2) := by ring

theorem w458466 (k : ℕ) (ε ε₀ w944953 w561533 y V s : ℝ) (hε₀ : 0 < ε₀)
    (hε : ε₀ * (k - 1 : ℕ) * (4 * k + 2) ≤ ε) (w364951 : 0 ≤ w944953) (w186050 : 0 ≤ w561533) (hy : 1 ≤ y)
    (hV : 0 ≤ V)
    (hyV : y ≤ w561533 * (1 + V) ^ (4 * k + 2)) (hs : |s| * y ≤ w944953 * (y ^ ε₀) ^ (k - 1) * (1 + V)) :
    |s| * y ≤ w944953 * w561533 ^ (ε₀ * (k - 1 : ℕ)) * (1 + V) ^ (1 + ε) := by
  have hy0 : 0 ≤ y := by linarith
  have hV1 : 1 ≤ 1 + V := by linarith
  have he : 0 ≤ ε₀ * (k - 1 : ℕ) := by positivity
  have h1 : (y ^ ε₀) ^ (k - 1) ≤ w561533 ^ (ε₀ * (k - 1 : ℕ)) * (1 + V) ^ ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy0]
    calc y ^ (ε₀ * (k - 1 : ℕ)) ≤ (w561533 * (1 + V) ^ (4 * k + 2)) ^ (ε₀ * (k - 1 : ℕ)) :=
          Real.rpow_le_rpow hy0 hyV he
      _ = w561533 ^ (ε₀ * (k - 1 : ℕ)) * (1 + V) ^ ((4 * k + 2 : ℕ) * (ε₀ * (k - 1 : ℕ))) := by
          rw [Real.mul_rpow w186050 (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      _ ≤ w561533 ^ (ε₀ * (k - 1 : ℕ)) * (1 + V) ^ ε := by
          have h4 :
              ((4 * k + 2 : ℕ) : ℝ) * (ε₀ * (k - 1 : ℕ)) = ε₀ * (k - 1 : ℕ) * (4 * k + 2) := by
            push_cast; ring
          gcongr
          linarith
  calc |s| * y ≤ w944953 * (y ^ ε₀) ^ (k - 1) * (1 + V) := hs
    _ ≤ w944953 * (w561533 ^ (ε₀ * (k - 1 : ℕ)) * (1 + V) ^ ε) * (1 + V) := by gcongr
    _ = w944953 * w561533 ^ (ε₀ * (k - 1 : ℕ)) * (1 + V) ^ (1 + ε) := by
      rw [Real.rpow_add (by linarith), Real.rpow_one]; ring

theorem w440702 (D i : ℕ) (c : ℕ → ℝ) (T V s : ℝ) (hT : 0 ≤ T)
    (hc : ∀ n, |c n| ≤ T ^ n * V) :
    |∑ n ∈ Finset.range (D + 1), ((n + i).choose i : ℝ) * c (n + i) * (-s) ^ n| ≤
      (∑ n ∈ Finset.range (D + 1), ((n + i).choose i : ℝ)) * T ^ i * V * (1 + T * |s|) ^ D := by
  have hV : 0 ≤ V := le_trans (abs_nonneg _) ((hc 0).trans (by simp))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun n hn => ?_
  have w446003 : n ≤ D := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
  have hTs : 0 ≤ T * |s| := by positivity
  have h1 : (T * |s|) ^ n ≤ (1 + T * |s|) ^ D :=
    (pow_le_pow_left₀ hTs (by linarith) n).trans (pow_le_pow_right₀ (by linarith) w446003)
  rw [abs_mul, abs_mul, abs_pow, abs_neg, Nat.abs_cast]
  have h2 : |c (n + i)| * |s| ^ n ≤ T ^ i * V * (1 + T * |s|) ^ D := by
    calc |c (n + i)| * |s| ^ n ≤ T ^ (n + i) * V * |s| ^ n := by gcongr; exact hc _
      _ = T ^ i * V * (T * |s|) ^ n := by ring
      _ ≤ T ^ i * V * (1 + T * |s|) ^ D := by gcongr
  calc ((n + i).choose i : ℝ) * |c (n + i)| * |s| ^ n
      = ((n + i).choose i : ℝ) * (|c (n + i)| * |s| ^ n) := by ring
    _ ≤ ((n + i).choose i : ℝ) * (T ^ i * V * (1 + T * |s|) ^ D) := by gcongr
    _ = ((n + i).choose i : ℝ) * T ^ i * V * (1 + T * |s|) ^ D := by ring

theorem w454794 (i k : ℕ) (e₂ M w241775 w944953 y w V s : ℝ) (he₂ : 0 < e₂) (hM : 0 ≤ M) (w958467 : 0 ≤ w241775)
    (hy : 1 ≤ y) (hw : 1 ≤ w) (hV : 0 ≤ V) (hk : 1 ≤ k)
    (hs : |s| * y ≤ w944953 * w ^ (k - 1) * (1 + V))
    (h : e₂ * y ^ (i + 1) ≤ M * (w241775 * y * w) ^ i * V * (1 + w241775 * y * w * |s|) ^ (2 * k)) :
    y ≤ M * w241775 ^ i * (1 + w241775 * w944953) ^ (2 * k) / e₂ * w ^ (i + k * (2 * k)) *
      (1 + V) ^ (2 * k + 1) := by
  have hwk : w * w ^ (k - 1) = w ^ k := by rw [← pow_succ']; congr 1; omega
  have w344227 : 1 ≤ w ^ k := one_le_pow₀ hw
  have w512847 : 1 + w241775 * y * w * |s| ≤ (1 + w241775 * w944953) * w ^ k * (1 + V) := by
    have : w241775 * y * w * |s| ≤ w241775 * w944953 * w ^ k * (1 + V) := by
      calc w241775 * y * w * |s| = w241775 * w * (|s| * y) := by ring
        _ ≤ w241775 * w * (w944953 * w ^ (k - 1) * (1 + V)) := by gcongr
        _ = w241775 * w944953 * (w * w ^ (k - 1)) * (1 + V) := by ring
        _ = w241775 * w944953 * w ^ k * (1 + V) := by rw [hwk]
    nlinarith [mul_le_mul w344227 (le_refl (1 + V)) (by linarith) (by linarith : (0:ℝ) ≤ w ^ k)]
  have w019127 : 0 ≤ 1 + w241775 * y * w * |s| := by positivity
  have w462571 : (1 + w241775 * y * w * |s|) ^ (2 * k) ≤
      (1 + w241775 * w944953) ^ (2 * k) * w ^ (k * (2 * k)) * (1 + V) ^ (2 * k) := by
    calc (1 + w241775 * y * w * |s|) ^ (2 * k) ≤ ((1 + w241775 * w944953) * w ^ k * (1 + V)) ^ (2 * k) := by gcongr
      _ = _ := by rw [mul_pow, mul_pow, ← pow_mul]
  have hy0 : 0 < y ^ i := by positivity
  have h2 : y ^ i * (e₂ * y) ≤ y ^ i * (M * w241775 ^ i * (1 + w241775 * w944953) ^ (2 * k) *
      w ^ (i + k * (2 * k)) * (1 + V) ^ (2 * k + 1)) := by
    have hV1 : V ≤ 1 + V := by linarith
    calc y ^ i * (e₂ * y) = e₂ * y ^ (i + 1) := by ring
      _ ≤ M * (w241775 * y * w) ^ i * V * (1 + w241775 * y * w * |s|) ^ (2 * k) := h
      _ ≤ M * (w241775 * y * w) ^ i * (1 + V) *
          ((1 + w241775 * w944953) ^ (2 * k) * w ^ (k * (2 * k)) * (1 + V) ^ (2 * k)) := by gcongr
      _ = _ := by ring
  have h3 := le_of_mul_le_mul_left h2 hy0
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ he₂]
  linarith

end w315208

open MvPolynomial w315208 in
theorem w417308 : w849698 := by
  intro w696288 f k a b ε hk hε w114754
  obtain ⟨F, a', b', w988971, w369937, hsupp, ⟨mk, w646813, w724919, w815365⟩, ⟨m768693, w868447, hmi⟩⟩ := w114754
  have w578897 : 1 ≤ k := by omega
  have hpj : (w697876 F (m768693 0)).coeff (m768693 1) = F.coeff m768693 := w070981 F m768693
  have w163815 : F.coeff m768693 ≠ 0 := mem_support_iff.1 w868447
  have hp0 : w697876 F (m768693 0) ≠ 0 := fun h => w163815 (by rw [← hpj, h, Polynomial.coeff_zero])
  have hpd : m768693 1 ≤ (w697876 F (m768693 0)).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [hpj]; exact w163815)
  obtain ⟨e₀, R₀, he₀, hR₀, w800715⟩ := w347308 _ hp0
  have hD : ∀ m ∈ F.support, m 0 ≤ 2 * k := fun m hm => by
    rcases (hsupp m hm).1 with h | h <;> omega
  set i := m768693 0 with hi
  set L := i + k * (2 * k) with hL
  set ε₀ : ℝ := min (1 / (2 * ((L : ℝ) + 1))) (ε / ((4 * k + 2) * k)) with w324065
  have w942730 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hε₀ : 0 < ε₀ := lt_min (by positivity) (by positivity)
  have w595151 : ε₀ ≤ 1 := (min_le_left _ _).trans (by
    rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ L := by positivity
    linarith)
  have w963524 : ε₀ * L ≤ 1 / 2 := by
    have h1 : ε₀ * (2 * ((L : ℝ) + 1)) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right (min_le_left (1 / (2 * ((L : ℝ) + 1)))
        (ε / ((4 * k + 2) * k))) (by positivity : (0 : ℝ) ≤ 2 * ((L : ℝ) + 1))
      rwa [div_mul_cancel₀ _ (by positivity)] at this
    nlinarith
  have w261570 : ε₀ * (k - 1 : ℕ) * (4 * k + 2) ≤ ε := by
    have h1 : ε₀ * ((4 * k + 2) * k) ≤ ε := by
      have := mul_le_mul_of_nonneg_right (min_le_right (1 / (2 * ((L : ℝ) + 1)))
        (ε / ((4 * k + 2) * k))) (by positivity : (0 : ℝ) ≤ (4 * k + 2) * k)
      rwa [div_mul_cancel₀ _ (by positivity)] at this
    have h2 : ((k - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
    nlinarith
  obtain ⟨H, C₀, hH, hC₀, w436837⟩ := w696288 f ε₀ hε₀
  set δ := a' - a with w930953
  have w522544 : 0 < |δ| := abs_pos.2 (sub_ne_zero.2 w988971)
  set α := a' / (a' - a) with hα
  set β := 1 / (a' - a) with hβ
  set κ := |δ| / 2 with hκ
  set K₁ := 2 + |a| + κ with hK₁
  set K₃ := 2 * |α| + |β| * K₁ with hK₃
  set w241775 := C₀ * K₁ * K₃ with w958467
  set w506343 := 1 + κ + |b| + |δ| + |b'| with w198148
  set γ := F.coeff mk with hγ
  have w528902 : γ ≠ 0 := mem_support_iff.1 w646813
  set e₁ := k * |γ| * (|δ| / 4) ^ k with he₁
  set w341306 := ∑ m ∈ F.support, |F.coeff m| * ((m 0).choose (k - 1) : ℝ) with w045178
  set G := w341306 * w506343 ^ (k - 1) with hG
  set w944953 := 2 * (w241775 ^ (k - 1) + G) / e₁ with w364951
  set M := ∑ n ∈ Finset.range (2 * k + 1), ((n + i).choose i : ℝ) with hM
  set e₂ := e₀ * (|δ| / 4) ^ (i + 1) with he₂
  set w561533 := M * w241775 ^ i * (1 + w241775 * w944953) ^ (2 * k) / e₂ with w186050
  set c := max (max 1 (4 * |b'| / |δ|)) (max (2 * G / e₁) (4 * R₀ / |δ|)) with hc
  have w336326 : 0 < κ := by positivity
  have w056644 : 1 ≤ K₁ := by have := abs_nonneg a; linarith
  have hc1 : 1 ≤ c := le_max_of_le_left (le_max_left _ _)
  have hcb : 4 * |b'| / |δ| ≤ c := (le_max_right _ _).trans (le_max_left _ _)
  have w344235 : 2 * G / e₁ ≤ c := (le_max_left _ _).trans (le_max_right _ _)
  have hcR : 4 * R₀ / |δ| ≤ c := (le_max_right _ _).trans (le_max_right _ _)
  have w446405 : 0 < e₁ :=
    mul_pos (mul_pos (Nat.cast_pos.2 (by omega)) (abs_pos.2 w528902)) (pow_pos (div_pos w522544 four_pos) k)
  have w370146 : 0 < e₂ := mul_pos he₀ (pow_pos (div_pos w522544 four_pos) _)
  have w279872 : 0 ≤ C₀ := by linarith
  have w269565 : 0 ≤ K₃ := by have := abs_nonneg α; have := abs_nonneg β; positivity
  have w400862 : 0 ≤ w241775 := mul_nonneg (mul_nonneg w279872 (by linarith)) w269565
  have w646519 : 1 ≤ w506343 := by
    have := abs_nonneg b; have := abs_nonneg b'; have := abs_nonneg δ; linarith
  have w413704 : 0 ≤ w341306 := Finset.sum_nonneg fun m _ => by positivity
  have w736210 : 0 ≤ G := mul_nonneg w413704 (pow_nonneg (by linarith) _)
  have w732883 : 0 ≤ w944953 := div_nonneg (by have := pow_nonneg w400862 (k - 1); linarith) w446405.le
  have w646646 : 0 ≤ M := Finset.sum_nonneg fun n _ => by positivity
  have w890968 : 0 ≤ w561533 := div_nonneg (mul_nonneg (mul_nonneg w646646 (pow_nonneg w400862 _))
    (pow_nonneg (by have := mul_nonneg w400862 w732883; linarith) _)) w370146.le
  clear_value c w561533 e₂ M w944953 G w341306 e₁ γ w506343 w241775 K₃ K₁ κ β α δ ε₀ L
  refine ⟨H, max (w561533 ^ 2) (w944953 * (w561533 ^ 2) ^ (ε₀ * (k - 1 : ℕ))), hH, κ, c, w336326, by linarith, ?_⟩
  intro z hz w387121
  obtain ⟨w922698, hz2⟩ := hz
  simp only [Rat.cast_intCast, Rat.cast_one, Real.rpow_one] at w922698 hz2
  set x : ℝ := (z.1 : ℝ) with hx
  set y : ℝ := (z.2 : ℝ) with hy
  set V := |(val f z : ℝ)| with hV
  have hV0 : 0 ≤ V := abs_nonneg _
  have hy1 : 1 ≤ y := hc1.trans hz2.le
  have hyb : 4 * |b'| / |δ| ≤ y := hcb.trans hz2.le
  have w986095 : 2 * G / e₁ ≤ y := w344235.trans hz2.le
  have hyR : 4 * R₀ / |δ| ≤ y := hcR.trans hz2.le
  have hxa : |x - a * y| ≤ κ * y := w922698
  have w836248 : |x| ≤ (|a| + κ) * y := by
    have h1 : |x| ≤ |x - a * y| + |a * y| := by
      have := abs_add_le (x - a * y) (a * y); rwa [sub_add_cancel] at this
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < y)] at h1
    linarith
  set s := x - a * y - b with hs
  set t := x - a' * y - b' with ht
  set w := y ^ ε₀ with hw
  have hw1 : 1 ≤ w := Real.one_le_rpow hy1 hε₀.le
  set φ := aeval (v532100 x y α β) (map (algebraMap ℚ ℝ) f) with w121837
  clear_value w t s V y x
  have hφ : φ = aeval ![Polynomial.X + Polynomial.C s, Polynomial.C t] F := by
    rw [w121837, w369937, hα, hβ, hs, ht]; exact w328402 a a' b b' x y w988971 F
  have w240261 : v115716 z ≤ K₁ * y := by
    have : v115716 z = 1 + |x| + |y| := by rw [hx, hy]; rfl
    rw [this, abs_of_pos (by linarith : (0 : ℝ) < y), hK₁]
    linarith
  have w809678 : 0 ≤ v115716 z := by unfold v115716; positivity
  have w669166 : v115716 z ^ ε₀ ≤ K₁ * w := by
    calc v115716 z ^ ε₀ ≤ (K₁ * y) ^ ε₀ := Real.rpow_le_rpow w809678 w240261 hε₀.le
      _ = K₁ ^ ε₀ * w := by rw [hw]; exact Real.mul_rpow (by linarith) (by linarith)
      _ ≤ K₁ * w := by
        gcongr
        calc K₁ ^ ε₀ ≤ K₁ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w056644 w595151
          _ = K₁ := Real.rpow_one K₁
  have hPQ : |α| * (1 + |y|) + |β| * (1 + |x|) ≤ K₃ * y := by
    rw [abs_of_pos (by linarith : (0 : ℝ) < y)]
    have h1 : 1 + |x| ≤ K₁ * y := by rw [hK₁]; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg β)
    have h3 : |α| * (1 + y) ≤ |α| * (2 * y) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg α)
    rw [hK₃]; linarith
  have w404670 : 0 ≤ C₀ * v115716 z ^ ε₀ * (|α| * (1 + |y|) + |β| * (1 + |x|)) := by positivity
  have hT : C₀ * v115716 z ^ ε₀ * (|α| * (1 + |y|) + |β| * (1 + |x|)) ≤ w241775 * y * w := by
    calc C₀ * v115716 z ^ ε₀ * (|α| * (1 + |y|) + |β| * (1 + |x|)) ≤ C₀ * (K₁ * w) * (K₃ * y) := by
          gcongr
      _ = w241775 * y * w := by rw [w958467]; ring
  have w639332 : ∀ n, |φ.coeff n| ≤ (w241775 * y * w) ^ n * V := fun n => by
    refine (w260664 x y α β (C₀ * v115716 z ^ ε₀) (1 + |y|) (1 + |x|) V _
      (fun i j => ?_) n).trans ?_
    · rw [hx, hy, w297368, hV]; exact w436837 z w387121 i j
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ w404670 hT n) hV0
  have w249263 : |s| ≤ w506343 * y := by
    have h1 : |s| ≤ |x - a * y| + |b| := by rw [hs]; exact abs_sub _ _
    have h2 := mul_le_mul_of_nonneg_left hy1 (abs_nonneg b)
    have h3 := mul_nonneg (abs_nonneg δ) (by linarith : (0 : ℝ) ≤ y)
    have h4 := mul_nonneg (abs_nonneg b') (by linarith : (0 : ℝ) ≤ y)
    rw [w198148]; linarith
  have w479870 : x - a * y - δ * y - b' = t := by rw [w930953, ht]; ring
  have w161048 : |t| ≤ w506343 * y := by
    rw [← w479870]
    have h1 : |x - a * y - δ * y - b'| ≤ |x - a * y| + |δ * y| + |b'| := by
      have := abs_sub (x - a * y - δ * y) b'
      have := abs_sub (x - a * y) (δ * y)
      linarith
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < y)] at h1
    have h2 := mul_le_mul_of_nonneg_left hy1 (abs_nonneg b')
    have h3 := mul_nonneg (abs_nonneg b) (by linarith : (0 : ℝ) ≤ y)
    rw [w198148]; linarith
  have w991992 : |δ| / 4 * y ≤ |t| := by
    have h1 : |δ * y| ≤ |x - a * y| + |t| + |b'| := by
      have : δ * y = (x - a * y) - t - b' := by rw [← w479870]; ring
      rw [this]
      have := abs_sub ((x - a * y) - t) b'
      have := abs_sub (x - a * y) t
      linarith
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < y)] at h1
    rw [div_le_iff₀ w522544] at hyb
    rw [hκ] at hxa
    linarith
  have hR1 : 1 ≤ w506343 * y := one_le_mul_of_one_le_of_one_le w646519 hy1
  have hlead := w186064 F k w578897 hsupp mk w724919 w815365 s t (w506343 * y) hR1 w249263 w161048
  rw [← hφ, ← hγ, ← w045178] at hlead
  have w470279 : e₁ * |s| * y ^ k ≤ w241775 ^ (k - 1) * y ^ (k - 1) * w ^ (k - 1) * V +
      G * y ^ (k - 1) * (1 + |s|) := by
    have h1 : e₁ * |s| * y ^ k ≤ |k * γ * s * t ^ k| := by
      rw [abs_mul, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
      calc e₁ * |s| * y ^ k = k * |γ| * |s| * (|δ| / 4 * y) ^ k := by rw [he₁, mul_pow]; ring
        _ ≤ k * |γ| * |s| * |t| ^ k := by gcongr
    have h2 : |k * γ * s * t ^ k| ≤ |φ.coeff (k - 1)| + w341306 * (w506343 * y) ^ (k - 1) * (1 + |s|) := by
      have := abs_sub_abs_le_abs_sub (k * γ * s * t ^ k) (φ.coeff (k - 1))
      rw [abs_sub_comm] at this
      linarith
    calc e₁ * |s| * y ^ k ≤ (w241775 * y * w) ^ (k - 1) * V + w341306 * (w506343 * y) ^ (k - 1) * (1 + |s|) := by
          linarith [w639332 (k - 1)]
      _ = _ := by rw [hG, mul_pow, mul_pow, mul_pow]; ring
  have w563147 := w652644 k e₁ (w241775 ^ (k - 1)) G y w V s w446405 (pow_nonneg w400862 _) w736210
    hy1 w986095 hw1 hV0 w470279 w578897
  rw [← w364951] at w563147
  have w109452 := w447273 F s t i (2 * k) hD
  rw [← hφ] at w109452
  have hsum := w440702 (2 * k) i (fun n => φ.coeff n) (w241775 * y * w) V s
    (mul_nonneg (mul_nonneg w400862 (by linarith)) (by linarith)) w639332
  rw [← w109452, ← hM] at hsum
  have w733085 : R₀ ≤ |t| := by
    rw [div_le_iff₀ w522544] at hyR
    linarith
  have w038255 : 1 ≤ |t| := hR₀.trans w733085
  have w795580 : i + 1 ≤ (w697876 F i).natDegree := by omega
  have h3 : e₂ * y ^ (i + 1) ≤ e₀ * |t| ^ (w697876 F i).natDegree := by
    calc e₂ * y ^ (i + 1) = e₀ * (|δ| / 4 * y) ^ (i + 1) := by rw [he₂, mul_pow]; ring
      _ ≤ e₀ * |t| ^ (i + 1) := by gcongr
      _ ≤ e₀ * |t| ^ (w697876 F i).natDegree := by gcongr
  have w866331 := w454794 i k e₂ M w241775 w944953 y w V s w370146 w646646 w400862 hy1 hw1 hV0 w578897 w563147
    (h3.trans ((w800715 t w733085).trans hsum))
  rw [← w186050, ← hL, hw] at w866331
  rw [hw] at w563147
  have hyV := w441998 k L ε₀ w561533 y V w963524 w890968 hy1 hV0 w866331
  have w127074 :=
    w458466 k ε ε₀ w944953 (w561533 ^ 2) y V s hε₀ w261570 w732883 (by positivity) hy1 hV0 hyV w563147
  have w194551 : 0 ≤ (1 + V) ^ (4 * k + 2) := by positivity
  have hpow2 : 0 ≤ (1 + V) ^ (1 + ε) := by positivity
  exact ⟨hyV.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) w194551),
    w127074.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hpow2)⟩

end w439130.v648205.w626428
