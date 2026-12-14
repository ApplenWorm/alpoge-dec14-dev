module

public import P.M48366
public import P.M08298
public import P.M84415
public import P.M10674
public import P.M62551
public import P.M89781
public import P.M73837
public import P.M14974
public import P.M68071
public import P.M74183
public import P.M65838
public import P.M71103

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w648824.w523470

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017} {sc : w816080} {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂]
  {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}

private theorem w409955 (n : ℕ) (a : ℕ → ℝ → ℝ≥0) (θ : ℝ≥0) :
    w081091 n (fun m μ => min (a m μ) θ) (fun m μ => a m μ - θ) =
      θ * w604244 n (fun m μ => a m μ - θ) := by
  unfold w081091 w604244
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← MeasureTheory.integral_const_mul]
  congr 1
  funext μ
  dsimp only
  rcases le_total (a m μ) θ with h | h
  · rw [tsub_eq_zero_of_le h]
    simp
  · rw [min_eq_right h]
    ring

private theorem w317314 (a : ℕ → ℝ → ℝ≥0) (θ : ℝ≥0) :
    (fun m μ => min (a m μ) θ) + (fun m μ => a m μ - θ) = a := by
  funext m μ
  simp only [Pi.add_apply]
  rcases le_total (a m μ) θ with h | h
  · rw [tsub_eq_zero_of_le h, min_eq_left h, add_zero]
  · rw [min_eq_right h, add_tsub_cancel_of_le h]

private theorem w294537 {Q : ℕ} [NeZero Q] {a b c : ℕ → ℝ → ℝ≥0} (habc : a + b = c)
    (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (w869645 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : w841544 sc)
    (w173335 : w.w514595 sc Q a) (w961230 : w.w514595 sc Q b) (w121925 : w.w514595 sc Q ((1 / 2 : ℝ≥0) • c))
    {w679713 : w551197 w sc q ((1 / 2 : ℝ≥0) • c)} (w745958 : w464626 w679713) {ζ : w551197 w sc q a} {ζ' : w551197 w sc q b}
    (hζ : w464626 ζ) (hζ' : w464626 ζ') {X : w131897 → ZMod q} (hX : w369767 X) :
    |w530770 (ζ.Y X) (ζ'.Y X) - w081091 sc.n a b| ≤ v670591 sc 2 ^ 2 / 100 := by
  subst habc
  exact w920300.w648824.w703840 hQ w869645 hT w173335 w961230 w121925 w745958 hζ hζ' hX

private theorem w608361 (hT : w841544 sc) :
    6 * (1 / sc.T) + v670591 sc 2 ^ 2 / 50 ≤ sc.T ^ (1 / 100 : ℝ) * v670591 sc 2 := by
  have w798747 : (10 : ℝ) ^ 4 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  norm_num at w798747
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) w798747
  have w404670 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos w857782
  set x := sc.T ^ (1 / 9 : ℝ) with hx
  have hx0 : 0 < x := Real.rpow_pos_of_pos w404670 _
  have w251914 : x ^ 9 = sc.T := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul w404670.le]
    norm_num
  have hE : v670591 sc 2 = x⁻¹ := by
    unfold v670591
    rw [hx, ← Real.rpow_neg w404670.le]
    norm_num
  have hx2 : 2 ≤ x := by
    by_contra h
    push Not at h
    have w004267 := pow_lt_pow_left₀ h hx0.le (by norm_num : (9 : ℕ) ≠ 0)
    rw [w251914] at w004267
    norm_num at w004267
    linarith
  have w376869 : (256 : ℝ) ≤ x ^ 8 := by
    have := pow_le_pow_left₀ (by norm_num) hx2 8
    norm_num at this
    linarith
  have w036682 : 100 * x ≤ x ^ 9 := by
    have : x ^ 9 = x * x ^ 8 := by ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left w376869 hx0.le]
  have w318454 : 1 / sc.T ≤ x⁻¹ / 100 := by
    rw [← w251914, div_le_div_iff₀ (by positivity) (by norm_num), inv_mul_eq_div, one_mul,
      le_div_iff₀ hx0]
    linarith
  have w400209 : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have w076856 : 0 ≤ x⁻¹ := inv_nonneg.2 hx0.le
  have hsq : x⁻¹ ^ 2 ≤ x⁻¹ := by nlinarith
  have w715732 : 1 ≤ sc.T ^ (1 / 100 : ℝ) := Real.one_le_rpow w857782 (by norm_num)
  rw [hE]
  nlinarith

theorem w334466 (hθ : sc.T⁻¹ ≤ θ) (w663229 : θ ≤ 1) (hT : w841544 sc) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (w869645 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : (q' : ℝ) * sc.T ^ 4 ≤ q)
    (w008289 : w.w514595 sc Q a) (w019837 : w.w514595 sc Q (fun m μ => min (a m μ) θ)) (w113563 : w.w514595 sc Q (fun m μ => a m μ - θ))
    (w293228 : w.w514595 sc Q ((1 / 2 : ℝ≥0) • a)) (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂)
    (w435889 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ)) (w266869 : w.w514595 sc Q₂ (fun m μ => min (a m μ) θ))
    {w872185 : w551197 w sc q (fun m μ => min (a m μ) θ)} {w595952 : w551197 w sc q (fun m μ => a m μ - θ)} {w791017 : w551197 w sc q' (fun m μ => a m μ - θ)}
    {w704485 : w551197 w sc q ((1 / 2 : ℝ≥0) • a)} (w124710 : w464626 w872185) (w681382 : w464626 w595952) (w446229 : w464626 w791017)
    (w400598 : w464626 w704485) {Z : w131897 → ZMod q} {X' : w131897 → ZMod q'} (w437781 : w369767 fun o => (Z o, X' o)) :
    dist (w872185.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ θ • w851296 w.A.tow058570 X') (w595952.Y (fun o => Z o + ((X' o).val : ZMod q))) ^ 2 ≤
      dist (w872185.Y Z ⊞₂ θ • w851296 w.A.tow058570 X') (w791017.Y X') ^ 2 + sc.T ^ (1 / 100 : ℝ) * v670591 sc 2 := by
  set W := w.A.tow058570 with hW
  set D : w131897 → ZMod q := fun o => Z o + ((X' o).val : ZMod q) with hD
  have w512847 : w369767 Z := w063112.w812984 w437781
  have hX' : w369767 X' := w063112.w949131 w437781
  have w466938 : Indep Z X' := ((w250976).1 w437781).2.2
  have w800729 := Indep.w381272 w512847 w466938 fun x : ZMod q' => Equiv.addRight ((x.val : ℕ) : ZMod q)
  have w641463 : w369767 D := w800729.1
  have hDX : Indep D X' := w800729.2
  have w461042 : v050344 X' (θ • w851296 W X') := w849039.w979112 (w866599 hX'.1) θ
  have w928139 : v050344 D (w872185.Y D) := w872185.fix D w641463
  have w417600 : v050344 D (w595952.Y D) := w595952.fix D w641463
  have w594336 : v050344 Z (w872185.Y Z) := w872185.fix Z w512847
  have w034106 : v050344 X' (w791017.Y X') := w791017.fix X' hX'
  have nN : ∀ y : w.A.M.F, y.v463997 = 0 → w521195 y := fun y h => w518011 h
  have w425919 := w872185.mean D w641463
  have w197882 := w595952.mean D w641463
  have w964741 := w872185.mean Z w512847
  have w658838 := nN _ w425919
  have w981155 := nN _ w197882
  have w278800 := nN _ w964741
  have i0 : w521195 (0 : w.A.M.F) := nN _ (by rw [w560912.w745794])
  have w289213 : w521195 (w872185.Y D ⊞₂ w595952.Y D) := nN _ (by rw [w560912.w115079, w425919, w197882]; ring)
  have w416804 : w521195 (w872185.Y D ⊞₂ 0) := by rw [w360789]; exact w658838
  have w348392 : w521195 (w872185.Y Z ⊞₂ 0) := by rw [w360789]; exact w278800
  have w966260 := (w986775 (W := W) hDX w658838 w981155 w289213 w928139 w417600 w461042 (v887503.w918122 X')).2.1
  have N2 := (w986775 (W := W) hDX w658838 i0 w416804 w928139 (v887503.w918122 D) (v887503.w918122 X') w461042).2.1
  have w447294 := (w986775 (W := W) w466938 w278800 i0 w348392 w594336 (v887503.w918122 Z) w461042 w034106).2.1
  have w677466 := (w986775 (W := W) w466938 w278800 i0 w348392 w594336 (v887503.w918122 Z) (v887503.w918122 X') w461042).2.1
  simp only [w360789, w305512, w468558, w087532, add_zero, zero_add] at w966260 N2 w447294 w677466
  have w303403 := w124710.w803044 D w641463
  have w041024 := w124710.w803044 Z w512847
  have w889308 := w681382.w803044 D w641463
  have w417239 := w446229.w803044 X' hX'
  have hpa := w446229.w489817 X' hX'
  have w670618 := w294537 (w317314 a θ) hQ w869645 hT w019837 w113563 w293228 w400598 w124710 w681382 w641463
  have hg := w409955 sc.n a θ
  have w675870 : w530770 (θ • w851296 W X') (w791017.Y X') = θ * w530770 (w791017.Y X') (w851296 W X') := by
    rw [w126598, w044525 (w851296 W X')]
  have du := v758105 (w872185.Y D ⊞₂ θ • w851296 W X') (w595952.Y D)
  have w069959 := v758105 (w872185.Y Z ⊞₂ θ • w851296 W X') (w791017.Y X')
  have nu := w909958 (w872185.Y D) (θ • w851296 W X')
  have w249270 := w909958 (w872185.Y Z) (θ • w851296 W X')
  have hs := w608361 hT
  have w345045 : (θ : ℝ) ≤ 1 := by exact_mod_cast w663229
  have w965683 : (0 : ℝ) ≤ θ := θ.2
  rw [abs_le] at w303403 w041024 w889308 w417239 hpa w670618
  have w857782 : (0 : ℝ) ≤ 1 / sc.T := by
    have : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) hT.1
    positivity
  have w437934 : (θ : ℝ) * (1 / sc.T) ≤ 1 / sc.T := mul_le_of_le_one_left w857782 w345045
  have w690910 : (θ : ℝ) * w530770 (w791017.Y X') (w851296 W X') ≤
      θ * w604244 sc.n (fun m μ => a m μ - θ) + θ * (1 / sc.T) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith only [hpa.2]) w965683
  rw [du, w069959, nu, w249270, w966260, w447294, N2, w677466, w675870]
  rw [hg] at w670618
  linarith only [w303403.1, w303403.2, w041024.1, w041024.2, w889308.1, w889308.2, w417239.1, w417239.2, w670618.1, w670618.2, w690910, w437934, hs, w857782]

end w920300.w648824.w523470
