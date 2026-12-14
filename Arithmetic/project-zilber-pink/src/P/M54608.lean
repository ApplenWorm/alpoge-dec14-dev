import Mathlib
import P.M62595
import P.M54936
import P.M40863
import P.M11879
import P.M81040
import P.M68300

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w211692.Z.w510069

theorem w516200 (a b c d x y u v : ℝ) (w795422 : a * x + b = c * (u * x - v * y) + d * u)
    (w588651 : a * y = c * (u * y + v * x) + d * v) :
    v * ((c * x + d) ^ 2 + (c * y) ^ 2) = (a * d - b * c) * y := by
  linear_combination (-(c * x + d)) * w588651 + (c * y) * w795422

theorem w441851 {c : ℝ} (h : ∃ m : ℤ, c = m) (hc : c ≠ 0) : 1 ≤ |c| := by
  obtain ⟨m, rfl⟩ := h
  have hm : m ≠ 0 := by exact_mod_cast hc
  have h1 : (1 : ℤ) ≤ |m| := Int.one_le_abs hm
  have h2 : ((1 : ℤ) : ℝ) ≤ ((|m| : ℤ) : ℝ) := by exact_mod_cast h1
  simpa [Int.cast_abs] using h2

theorem w347312 (a b c d x y u v : ℝ) (ha : ∃ m : ℤ, a = m) (hb : ∃ m : ℤ, b = m)
    (hc : ∃ m : ℤ, c = m) (hd : ∃ m : ℤ, d = m) (hN : 0 < a * d - b * c)
    (hx : |x| ≤ 1 / 2) (hu : |u| ≤ 1 / 2) (hy : 4 / 5 ≤ y) (w573381 : 4 / 5 ≤ v)
    (w795422 : a * x + b = c * (u * x - v * y) + d * u)
    (w588651 : a * y = c * (u * y + v * x) + d * v) :
    |a| ≤ 10 * (a * d - b * c) ^ 2 ∧ |b| ≤ 10 * (a * d - b * c) ^ 2 ∧
      |c| ≤ 10 * (a * d - b * c) ^ 2 ∧ |d| ≤ 10 * (a * d - b * c) ^ 2 := by
  have hN1 : 1 ≤ a * d - b * c := by
    obtain ⟨w845128, rfl⟩ := ha
    obtain ⟨w841755, rfl⟩ := hb
    obtain ⟨w871141, rfl⟩ := hc
    obtain ⟨w457948, rfl⟩ := hd
    have e : (w845128 : ℝ) * w457948 - w841755 * w871141 = ((w845128 * w457948 - w841755 * w871141 : ℤ) : ℝ) := by push_cast; ring
    rw [e] at hN ⊢
    have h0 : (0 : ℤ) < w845128 * w457948 - w841755 * w871141 := by exact_mod_cast hN
    have h1 : (1 : ℤ) ≤ w845128 * w457948 - w841755 * w871141 := h0
    exact_mod_cast h1
  have hy0 : 0 < y := by linarith
  have w961853 : 0 < v := by linarith
  have K1 := w516200 a b c d x y u v w795422 w588651
  have K2 := w516200 d (-b) (-c) a u v x y (by linear_combination -w795422) (by linear_combination -w588651)
  generalize w902749 : a * d - b * c = N at *
  have hNN : N ≤ N ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hN1 hN.le
    rw [mul_one] at h; rw [sq]; exact h
  have w326272 : y * ((a - c * u) ^ 2 + (c * v) ^ 2) = N * v := by
    have e : d * a - -b * -c = N := by rw [← w902749]; ring
    rw [← e, ← K2]; ring
  by_cases hc0 : c = 0
  · subst hc0
    have hN' : N = a * d := by rw [← w902749]; ring
    have ha0 : a ≠ 0 := by intro h; rw [h, zero_mul] at hN'; linarith
    have w579870 : d ≠ 0 := by intro h; rw [h, mul_zero] at hN'; linarith
    have w350689 := w441851 ha ha0
    have w110546 := w441851 hd w579870
    have w604407 : |a| * |d| = N := by rw [← abs_mul, ← hN']; exact abs_of_pos hN
    have haN : |a| ≤ N := by
      have := le_mul_of_one_le_right (abs_nonneg a) w110546; linarith only [this, w604407]
    have w490760 : |d| ≤ N := by
      have := le_mul_of_one_le_left (abs_nonneg d) w350689; linarith only [this, w604407]
    have hb' : b = d * u - a * x := by linarith
    have w369194 : |b| ≤ N := by
      rw [hb']
      calc |d * u - a * x| ≤ |d * u| + |a * x| := abs_sub _ _
        _ = |d| * |u| + |a| * |x| := by rw [abs_mul, abs_mul]
        _ ≤ |d| * (1 / 2) + |a| * (1 / 2) := by gcongr
        _ ≤ N := by linarith only [haN, w490760]
    refine ⟨by linarith only [haN, hNN, hN1], by linarith only [w369194, hNN, hN1], ?_,
      by linarith only [w490760, hNN, hN1]⟩
    simp only [abs_zero]; positivity
  · have hc1 := w441851 hc hc0
    have w009678 : 1 ≤ c ^ 2 := by
      rw [← sq_abs, sq]; exact one_le_mul_of_one_le_of_one_le hc1 hc1
    have hcc : |c| ≤ c ^ 2 := by
      rw [← sq_abs, sq]; exact le_mul_of_one_le_left (abs_nonneg c) hc1
    have A1 : v * c ^ 2 * y * y ≤ N * y := by
      have e : v * c ^ 2 * y * y = N * y - v * (c * x + d) ^ 2 := by rw [← K1]; ring
      have := mul_nonneg w961853.le (sq_nonneg (c * x + d))
      linarith only [e, this]
    have A2 : v * c ^ 2 * y ≤ N := le_of_mul_le_mul_right A1 hy0
    have hyv : y * v ≤ N := by
      have h := mul_le_mul_of_nonneg_left w009678 (mul_pos hy0 w961853).le
      have e : y * v * c ^ 2 = v * c ^ 2 * y := by ring
      linarith only [h, e, A2]
    have w106496 : 16 / 25 ≤ y * v := by
      have h := mul_le_mul hy w573381 (by norm_num) hy0.le
      linarith only [h]
    have w215824 : c ^ 2 ≤ 2 * N := by
      have h1 := mul_le_mul_of_nonneg_left w106496 (sq_nonneg c)
      have e : c ^ 2 * (y * v) = v * c ^ 2 * y := by ring
      linarith
    have w815254 : 0 ≤ N := by linarith
    have w328037 : y ≤ 5 / 4 * N := by
      have h1 := mul_le_mul_of_nonneg_left w573381 hy0.le
      linarith
    have w974297 : v ≤ 5 / 4 * N := by
      have h1 := mul_le_mul_of_nonneg_left hy w961853.le
      linarith
    have w033666 : (2 * N) ^ 2 = 4 * N ^ 2 := by ring
    have w047994 : (c * x + d) ^ 2 ≤ (2 * N) ^ 2 := by
      have h0 : v * (c * x + d) ^ 2 ≤ N * y := by
        have e : v * (c * x + d) ^ 2 = N * y - v * (c * y) ^ 2 := by rw [← K1]; ring
        have := mul_nonneg w961853.le (sq_nonneg (c * y))
        linarith
      have h1 := mul_le_mul_of_nonneg_right w573381 (sq_nonneg (c * x + d))
      have h2 := mul_le_mul_of_nonneg_left w328037 w815254
      have e : N * (5 / 4 * N) = 5 / 4 * N ^ 2 := by ring
      rw [w033666]; have := sq_nonneg N; linarith
    have w260135 : (a - c * u) ^ 2 ≤ (2 * N) ^ 2 := by
      have h0 : y * (a - c * u) ^ 2 ≤ N * v := by
        have e : y * (a - c * u) ^ 2 = N * v - y * (c * v) ^ 2 := by rw [← w326272]; ring
        have := mul_nonneg hy0.le (sq_nonneg (c * v))
        linarith
      have h1 := mul_le_mul_of_nonneg_right hy (sq_nonneg (a - c * u))
      have h2 := mul_le_mul_of_nonneg_left w974297 w815254
      have e : N * (5 / 4 * N) = 5 / 4 * N ^ 2 := by ring
      rw [w033666]; have := sq_nonneg N; linarith
    have w595136 : 0 ≤ 2 * N := by linarith
    have w413276 : |c * x + d| ≤ 2 * N := by
      have := sq_le_sq.mp w047994; rwa [abs_of_nonneg w595136] at this
    have w565278 : |a - c * u| ≤ 2 * N := by
      have := sq_le_sq.mp w260135; rwa [abs_of_nonneg w595136] at this
    have w490760 : |d| ≤ 3 * N := by
      have e : d = (c * x + d) - c * x := by ring
      calc |d| = |(c * x + d) - c * x| := by rw [← e]
        _ ≤ |c * x + d| + |c * x| := abs_sub _ _
        _ = |c * x + d| + |c| * |x| := by rw [abs_mul]
        _ ≤ 2 * N + |c| * (1 / 2) := by gcongr
        _ ≤ 3 * N := by linarith only [hcc, w215824]
    have haN : |a| ≤ 3 * N := by
      have e : a = (a - c * u) + c * u := by ring
      calc |a| = |(a - c * u) + c * u| := by rw [← e]
        _ ≤ |a - c * u| + |c * u| := abs_add_le _ _
        _ = |a - c * u| + |c| * |u| := by rw [abs_mul]
        _ ≤ 2 * N + |c| * (1 / 2) := by gcongr
        _ ≤ 3 * N := by linarith only [hcc, w215824]
    have w369194 : |b| ≤ 10 * N ^ 2 := by
      have e : b * c = a * d - N := by rw [← w902749]; ring
      have h1 : |b| ≤ |b| * |c| := le_mul_of_one_le_right (abs_nonneg b) hc1
      have h2 : |b| * |c| = |a * d - N| := by rw [← abs_mul, e]
      have h3 : |a * d - N| ≤ |a| * |d| + N := by
        calc |a * d - N| ≤ |a * d| + |N| := abs_sub _ _
          _ = |a| * |d| + N := by rw [abs_mul, abs_of_pos hN]
      have h4 : |a| * |d| ≤ 3 * N * (3 * N) := by
        apply mul_le_mul haN w490760 (abs_nonneg _); linarith only [hN1]
      have w089285 : 3 * N * (3 * N) = 9 * N ^ 2 := by ring
      linarith only [h1, h2, h3, h4, w089285, hNN]
    refine ⟨by linarith only [haN, hNN, hN1], w369194, by linarith only [hcc, w215824, hNN, hN1],
      by linarith only [w490760, hNN, hN1]⟩

theorem w376260 (g : Matrix (Fin 2) (Fin 2) ℝ) (z w : ℂ) (hint : ∀ r s : Fin 2, ∃ m : ℤ, g r s = m)
    (w557112 : 0 < g.det) (hzr : |z.re| ≤ 1 / 2) (hzi : Real.sqrt 3 / 2 ≤ z.im) (hwr : |w.re| ≤ 1 / 2)
    (hwi : Real.sqrt 3 / 2 ≤ w.im)
    (heq : ((g 0 0 : ℝ) : ℂ) * z + ((g 0 1 : ℝ) : ℂ) = w * (((g 1 0 : ℝ) : ℂ) * z + ((g 1 1 : ℝ) : ℂ)))
    (r s : Fin 2) : |g r s| ≤ 10 * g.det ^ 2 := by
  have w461017 : (8 / 5 : ℝ) ≤ Real.sqrt 3 := by
    rw [show (8 / 5 : ℝ) = Real.sqrt ((8 / 5) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hy : 4 / 5 ≤ z.im := by linarith
  have w573381 : 4 / 5 ≤ w.im := by linarith
  have w795422 : g 0 0 * z.re + g 0 1 = g 1 0 * (w.re * z.re - w.im * z.im) + g 1 1 * w.re := by
    have := congrArg Complex.re heq
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.mul_im] at this
    linear_combination this
  have w588651 : g 0 0 * z.im = g 1 0 * (w.re * z.im + w.im * z.re) + g 1 1 * w.im := by
    have := congrArg Complex.im heq
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.mul_im] at this
    linear_combination this
  have hdet' : g.det = g 0 0 * g 1 1 - g 0 1 * g 1 0 := Matrix.det_fin_two g
  rw [hdet'] at w557112 ⊢
  obtain ⟨h1, h2, h3, h4⟩ := w347312 (g 0 0) (g 0 1) (g 1 0) (g 1 1) z.re z.im w.re w.im
    (hint 0 0) (hint 0 1) (hint 1 0) (hint 1 1) w557112 hzr hwr hy w573381 w795422 w588651
  fin_cases r <;> fin_cases s
  · exact h1
  · exact h2
  · exact h3
  · exact h4

theorem w022752 : w211692.Z.w276988 :=
  ⟨10, fun g z w hint w557112 hzr hzi hwr hwi heq r s => w376260 g z w hint w557112 hzr hzi hwr hwi heq r s⟩

end w211692.Z.w510069

namespace w211692.Z.w510069

open Filter

theorem w962997 {β : Type} [Finite β] (P : ℕ → β → Prop) (h : ∀ᶠ m in hyp, ∃ b, P m b) :
    ∃ b, ∀ᶠ m in hyp, P m b := by
  have h' : ∀ᶠ m in ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ),
      ∃ b ∈ (Set.univ : Set β), P m b := by
    filter_upwards [h] with m hm
    obtain ⟨b, hb⟩ := hm
    exact ⟨b, Set.mem_univ _, hb⟩
  obtain ⟨b, -, hb⟩ := (Ultrafilter.eventually_exists_mem_iff (f := Filter.hyperfilter ℕ)
    (P := fun b m => P m b) Set.finite_univ).1 h'
  exact ⟨b, hb⟩

theorem w652070 (y : ℂ) : w099071.w528275 1 y y := by
  obtain ⟨τ, rfl⟩ := w099071.J.w124687 y
  exact ⟨τ, τ, by simp, rfl, rfl⟩

theorem w344086 (τ : UpperHalfPlane) : w211692.w478872 (τ : ℂ) = w099071.w796585 τ := by
  have h : 0 < (τ : ℂ).im := τ.im_pos
  unfold w211692.w478872
  rw [dif_pos h]

theorem w513606 {z : ℂ} (hz : 0 < z.im) : w211692.w478872 z = w099071.w478872 z := by
  have e : z = ((UpperHalfPlane.mk z hz : UpperHalfPlane) : ℂ) := rfl
  rw [e, w344086, w099071.w018188]

theorem w232121 (y : ℂ) :
    ∃ z : ℂ, 0 < z.im ∧ |z.re| ≤ 1 / 2 ∧ 1 ≤ ‖z‖ ∧ w211692.w478872 z = y := by
  obtain ⟨τ, rfl⟩ := w099071.J.w124687 y
  obtain ⟨γ, hγ⟩ := ModularGroup.exists_smul_mem_fd τ
  refine ⟨((γ • τ : UpperHalfPlane) : ℂ), (γ • τ).im_pos, hγ.2, ?_, ?_⟩
  · have h1 : 1 ≤ Complex.normSq ((γ • τ : UpperHalfPlane) : ℂ) := hγ.1
    have h2 := Complex.sq_norm ((γ • τ : UpperHalfPlane) : ℂ)
    by_contra hlt
    rw [not_le] at hlt
    have h3 := norm_nonneg ((γ • τ : UpperHalfPlane) : ℂ)
    nlinarith
  · rw [w344086]
    exact (w099071.J.w191729.2.1 γ τ).1

theorem w413212 {z : ℂ} (hz : 0 < z.im) (hr : |z.re| ≤ 1 / 2) (hn : 1 ≤ ‖z‖) :
    Real.sqrt 3 / 2 ≤ z.im := by
  have h1 : 1 ≤ z.re ^ 2 + z.im ^ 2 := by
    have h := Complex.sq_norm z
    rw [Complex.normSq_apply] at h
    nlinarith [norm_nonneg z]
  have h2 : z.re ^ 2 ≤ 1 / 4 := by
    have h := sq_abs z.re
    nlinarith [abs_nonneg z.re]
  have h3 : (3 : ℝ) ≤ (2 * z.im) ^ 2 := by nlinarith
  have h4 : Real.sqrt 3 ≤ 2 * z.im := by
    calc Real.sqrt 3 ≤ Real.sqrt ((2 * z.im) ^ 2) := Real.sqrt_le_sqrt h3
      _ = 2 * z.im := Real.sqrt_sq (by linarith)
  linarith

theorem w874081 (g : Matrix (Fin 2) (Fin 2) ℤ) (z : ℂ) (hz : 0 < z.im) (hp : w099071.J.v785893 g)
    (hm : w099071.w626052 g z z) (h2 : 2 ≤ g.det) : g 1 0 ≠ 0 := by
  intro h0
  obtain ⟨-, heq⟩ := hm
  rw [h0] at heq
  have w588651 := congrArg Complex.im heq
  have w795422 := congrArg Complex.re heq
  simp only [Int.cast_zero, zero_mul, zero_add, Complex.add_im, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im, Complex.add_re, Complex.mul_re] at w588651 w795422
  have w437290 : ((g 0 0 : ℤ) : ℝ) = ((g 1 1 : ℤ) : ℝ) := by
    have h : (((g 0 0 : ℤ) : ℝ) - ((g 1 1 : ℤ) : ℝ)) * z.im = 0 := by linarith
    rcases mul_eq_zero.1 h with h | h
    · linarith
    · exact absurd h hz.ne'
  have w397599 : g 0 0 = g 1 1 := by exact_mod_cast w437290
  have hb : g 0 1 = 0 := by
    have h : ((g 0 1 : ℤ) : ℝ) = 0 := by rw [w437290] at w795422; linarith
    exact_mod_cast h
  have w557112 : g.det = g 0 0 * g 0 0 := by rw [Matrix.det_fin_two, h0, hb, ← w397599]; ring
  have hu := hp (g 0 0) (fun i j => by
    fin_cases i <;> fin_cases j <;> simp [h0, hb, w397599])
  rcases Int.isUnit_iff.1 hu with h | h <;> rw [w557112, h] at h2 <;> norm_num at h2

end w211692.Z.w510069

namespace w211692.Z.w510069

noncomputable section

def w602759 (c κ : ℝ) : Prop :=
  ∀ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t → ∀ m : ℕ,
    (∀ (x y : ℂ) (N : ℕ), IsAlgebraic (w099071.C.w297251 t) x → IsAlgebraic (w099071.C.w297251 t) y →
        (minpoly (w099071.C.w297251 t) x).natDegree ≤ m → (minpoly (w099071.C.w297251 t) y).natDegree ≤ m →
          ¬ w099071.w974330 x → w099071.w528275 N x y → (N : ℝ) ≤ c * (m : ℝ) ^ (2 * κ)) ∧
      ∀ x : ℂ, IsAlgebraic (w099071.C.w297251 t) x → (minpoly (w099071.C.w297251 t) x).natDegree ≤ m →
        w099071.w974330 x → ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ c * (m : ℝ) ^ (2 * κ) ∧ w099071.w528275 N x x

theorem w909711 (c κ : ℝ) (hb : w283116 c κ) (m : ℕ) : (w099071.C.w195382 m).Finite := by
  obtain ⟨hκ, hc, hF⟩ := hb
  refine (Set.Finite.biUnion (Set.finite_Icc 2 ⌊c * (m : ℝ) ^ κ⌋₊)
    fun N hN => w099071.C.w504419 N hN.1).subset ?_
  rintro x ⟨w672386, hq, w795580⟩
  have hint : IsIntegral ℚ x := (mem_algebraicClosure_iff.1 hq).isIntegral
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {x}) :=
    IntermediateField.adjoin.finiteDimensional hint
  obtain ⟨N, hN2, w729679, hrel⟩ := (hF (IntermediateField.adjoin ℚ {x}) inferInstance).2 x
    (IntermediateField.mem_adjoin_simple_self ℚ x) w672386
  rw [IntermediateField.adjoin.finrank hint] at w729679
  have hle : (N : ℝ) ≤ c * (m : ℝ) ^ κ := w729679.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast w795580)
      (by linarith)) (by linarith))
  exact Set.mem_biUnion ⟨hN2, Nat.le_floor hle⟩ hrel

open Polynomial IntermediateField in
theorem w422301 (c κ : ℝ) (hb : w283116 c κ) : w602759 c κ := by
  have w736210 := w099071.C.w643184
  have w320672 := w099071.G.w526063
  have w388537 := w099071.J.w128835
  have w234689 := w099071.C.w345289
  have w726338 := w099071.C.w063494
  have w795929 := w099071.C.w340488
  obtain ⟨hκ, hc, hF⟩ := hb
  intro r t ht m
  refine ⟨?_, ?_⟩
  · intro x y N hxa hya hdx hdy w641499 w245098
    classical
    have hfin := w909711 c κ ⟨hκ, hc, hF⟩ m
    let b : Polynomial ℚ := ∏ c' ∈ hfin.toFinset, minpoly ℚ c'
    have hbx : aeval x b ≠ 0 := by
      simp only [b, map_prod]
      rw [Finset.prod_ne_zero_iff]
      intro c' hc' h0
      rw [Set.Finite.mem_toFinset] at hc'
      exact w641499 (w099071.C.w238573.w165945 w736210 w320672 w388537 c' x hc'.1
        (w099071.C.w238573.w555196 c' hc'.2.1) h0)
    have hN : 1 ≤ N := by
      rcases Nat.eq_zero_or_pos N with h0 | h0
      · subst h0
        exact absurd w245098 (w099071.w684496 _ _)
      · exact h0
    obtain ⟨q, Ψ, hΨ⟩ := w234689 N hN
    have hxy := (hΨ x y).1 w245098
    obtain ⟨a, x', y', w393885, w252118, w208548, hP⟩ := w726338 r t ht m x y hxa hya hdx hdy b hbx
    have w768060 : w099071.w528275 N (x' : ℂ) (y' : ℂ) := by
      refine (hΨ (x' : ℂ) (y' : ℂ)).2 fun j => ?_
      have h1 := hP (w099071.C.w238573.w280127 (Ψ j)) (by
        rw [w099071.C.w238573.w470427]
        simpa using hxy j)
      rw [w099071.C.w238573.w470427] at h1
      simpa using h1
    have w407409 : ¬ w099071.w974330 (x' : ℂ) := by
      intro w672386
      apply w393885
      simp only [b, map_prod]
      refine Finset.prod_eq_zero (i := (x' : ℂ)) ?_ (minpoly.aeval ℚ (x' : ℂ))
      rw [Set.Finite.mem_toFinset]
      exact ⟨w672386, x'.2, w252118⟩
    have hix := w099071.C.w238573.w555196 (x' : ℂ) x'.2
    have w265220 := w099071.C.w238573.w555196 (y' : ℂ) y'.2
    have : FiniteDimensional ℚ ℚ⟮(x' : ℂ)⟯ := adjoin.finiteDimensional hix
    have : FiniteDimensional ℚ ℚ⟮(y' : ℂ)⟯ := adjoin.finiteDimensional w265220
    have hfd : FiniteDimensional ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) := inferInstance
    have hbound := (hF (ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) hfd).1 (x' : ℂ) (y' : ℂ) N
      ((le_sup_left : ℚ⟮(x' : ℂ)⟯ ≤ _) (mem_adjoin_simple_self ℚ (x' : ℂ)))
      ((le_sup_right : ℚ⟮(y' : ℂ)⟯ ≤ _) (mem_adjoin_simple_self ℚ (y' : ℂ))) w407409 w768060
    have hfr : Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) ≤ m * m := by
      refine (finrank_sup_le _ _).trans ?_
      rw [adjoin.finrank hix, adjoin.finrank w265220]
      exact Nat.mul_le_mul w252118 w208548
    have hpos : 0 < Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) := Module.finrank_pos
    refine hbound.trans ?_
    rw [← w099071.C.w238573.w873766]
    refine w099071.C.w238573.w311125 hc hκ (by exact_mod_cast hpos) ?_
    have : ((Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) : ℕ) : ℝ) ≤ ((m * m : ℕ) : ℝ) :=
      by exact_mod_cast hfr
    simpa [sq] using this
  · intro x hxa hdx w672386
    obtain ⟨w314287, w595136, hm0⟩ := (w388537 x).1 w672386
    have w975747 : x ∈ algebraicClosure ℚ ℂ := w795929 w314287 w595136 x hm0
    have w877104 := w099071.C.w557536 w726338 r t ht m x w975747 hdx
    have hix := w099071.C.w238573.w555196 x w975747
    have hfd : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hix
    obtain ⟨N, hN2, w285842, hmN⟩ := (hF ℚ⟮x⟯ hfd).2 x (mem_adjoin_simple_self ℚ x) w672386
    refine ⟨N, hN2, w285842.trans ?_, hmN⟩
    rw [adjoin.finrank hix]
    have w110546 : 1 ≤ (minpoly ℚ x).natDegree := minpoly.natDegree_pos hix
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast w110546.trans w877104
    refine (w099071.C.w238573.w311125 (M := (m : ℝ)) hc hκ (by exact_mod_cast w110546)
      (by exact_mod_cast w877104)).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm1 (by linarith))
      (by linarith)

end

end w211692.Z.w510069

namespace w211692.Z.w510069

noncomputable section

theorem w601876 (S : Finset ℂ) : ∃ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t ∧
    (∀ i, t i ∈ S) ∧ ∀ s ∈ S, IsAlgebraic (w099071.C.w297251 t) s := by
  obtain ⟨u, -, hu⟩ := exists_maximal_algebraicIndependent (R := ℚ) (∅ : Set ℂ) (S : Set ℂ)
    (Set.empty_subset _) (by
      unfold AlgebraicIndepOn
      exact (algebraicIndependent_empty_iff ℚ ℂ).2 (algebraMap ℚ ℂ).injective)
  have w625383 : u ⊆ S := hu.prop.2
  have hui : AlgebraicIndepOn ℚ id u := hu.prop.1
  have hfin : u.Finite := (S.finite_toSet).subset w625383
  obtain ⟨r, ⟨e⟩⟩ : ∃ r : ℕ, Nonempty (u ≃ Fin r) := by
    have := hfin.fintype
    exact ⟨_, ⟨Fintype.equivFin u⟩⟩
  let t : Fin r → ℂ := fun i => (e.symm i : ℂ)
  have hr : Set.range t = u := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact (e.symm i).2
    · intro hy
      exact ⟨e ⟨y, hy⟩, by simp [t]⟩
  have hti : AlgebraicIndependent ℚ t := by
    have h1 : AlgebraicIndependent ℚ (fun i : u => (i : ℂ)) := hui
    exact h1.comp e.symm e.symm.injective
  refine ⟨r, t, hti, fun i => w625383 (e.symm i).2, fun s hs => ?_⟩
  have w717004 : w099071.C.w297251 t = IntermediateField.adjoin ℚ u := by
    unfold w099071.C.w297251
    rw [hr]
  by_cases w905690 : s ∈ u
  · have hmem : s ∈ w099071.C.w297251 t := by
      rw [w717004]
      exact IntermediateField.subset_adjoin ℚ u w905690
    exact isAlgebraic_algebraMap (⟨s, hmem⟩ : w099071.C.w297251 t)
  · by_contra hna
    have w592256 : Transcendental (Algebra.adjoin ℚ (id '' u)) (id s) := by
      rw [Set.image_id]
      intro halg
      apply hna
      rw [w717004]
      exact (IntermediateField.isAlgebraic_adjoin_iff).2 halg
    have w627888 := hui.insert w592256
    have hle := hu.2 ⟨w627888, Set.insert_subset (Finset.mem_coe.2 hs) w625383⟩ (Set.subset_insert s u)
    exact w905690 (hle (Set.mem_insert s u))

theorem w021977 (K0 : IntermediateField ℚ ℂ) (hK0 : K0.FG) :
    ∃ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t ∧ ∃ e : ℕ, 1 ≤ e ∧
      ∀ (L : IntermediateField K0 ℂ), FiniteDimensional K0 L → ∀ y ∈ L,
        IsAlgebraic (w099071.C.w297251 t) y ∧
          (minpoly (w099071.C.w297251 t) y).natDegree ≤ e * Module.finrank K0 L := by
  obtain ⟨S, hS⟩ := hK0
  obtain ⟨r, t, ht, htS, halg⟩ := w601876 S
  subst hS
  refine ⟨r, t, ht, ?_⟩
  have w379302 : w099071.C.w297251 t ≤ IntermediateField.adjoin ℚ (S : Set ℂ) := by
    unfold w099071.C.w297251
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact IntermediateField.subset_adjoin ℚ _ (htS i)
  have w425961 : FiniteDimensional (w099071.C.w297251 t) (IntermediateField.extendScalars w379302) := by
    rw [IntermediateField.extendScalars_adjoin w379302]
    exact IntermediateField.finiteDimensional_adjoin (fun s hs => (halg s hs).isIntegral)
  set K0 := IntermediateField.adjoin ℚ (S : Set ℂ) with w950928
  refine ⟨IntermediateField.relfinrank (w099071.C.w297251 t) K0, ?_, ?_⟩
  · rw [IntermediateField.relfinrank_eq_finrank_of_le w379302]
    exact Module.finrank_pos
  intro L hL y hy
  let L' : IntermediateField ℚ ℂ := L.restrictScalars ℚ
  have hKL : K0 ≤ L' := fun k hk => L.algebraMap_mem (⟨k, hk⟩ : K0)
  have w855606 : IntermediateField.extendScalars hKL = L := by
    ext z; exact Iff.rfl
  have w813154 : IntermediateField.relfinrank K0 L' = Module.finrank K0 L := by
    rw [IntermediateField.relfinrank_eq_finrank_of_le hKL, w855606]
  have hmul := IntermediateField.relfinrank_mul_relfinrank w379302 hKL
  rw [w813154] at hmul
  have w204204 : w099071.C.w297251 t ≤ L' := w379302.trans hKL
  set B := IntermediateField.extendScalars w204204 with w332491
  have hB : Module.finrank (w099071.C.w297251 t) B =
      IntermediateField.relfinrank (w099071.C.w297251 t) K0 * Module.finrank K0 L := by
    rw [hmul, IntermediateField.relfinrank_eq_finrank_of_le w204204]
  have w986481 : 0 < IntermediateField.relfinrank (w099071.C.w297251 t) K0 := by
    rw [IntermediateField.relfinrank_eq_finrank_of_le w379302]
    exact Module.finrank_pos
  have hpos : 0 < Module.finrank (w099071.C.w297251 t) B := by
    rw [hB]; exact Nat.mul_pos w986481 Module.finrank_pos
  have w490016 : FiniteDimensional (w099071.C.w297251 t) B := Module.finite_of_finrank_pos hpos
  have w310462 : y ∈ B := hy
  let w201393 : B := ⟨y, w310462⟩
  have hint : IsIntegral (w099071.C.w297251 t) w201393 := IsIntegral.of_finite _ _
  have w159613 : minpoly (w099071.C.w297251 t) y = minpoly (w099071.C.w297251 t) w201393 :=
    minpoly.algebraMap_eq (algebraMap B ℂ).injective w201393
  refine ⟨?_, ?_⟩
  · have h2 : IsIntegral (w099071.C.w297251 t) (algebraMap B ℂ w201393) := hint.algebraMap
    exact h2.isAlgebraic
  · haveI : Module.Free (w099071.C.w297251 t) B := Module.Free.of_divisionRing _ _
    rw [w159613, ← hB]
    exact minpoly.natDegree_le w201393

end

end w211692.Z.w510069

namespace w211692.Z.w510069

noncomputable section

theorem w169223 {K E E' : Type} [Field K] [Field E] [Field E'] [Algebra K E] [Algebra K E']
    (f : E →ₐ[K] E') (s : Set E) : w211692.v857391 K (f '' s) = w211692.v857391 K s := by
  have hinj : Function.Injective f := f.toRingHom.injective
  apply le_antisymm
  · unfold w211692.v857391
    obtain ⟨I', w635261, hI', w288478⟩ :=
      Matroid.le_eRk_iff.1 (le_refl ((AlgebraicIndependent.matroid K E').eRk (f '' s)))
    have heq : f '' (f ⁻¹' I' ∩ s) = I' := by
      apply le_antisymm
      · rintro _ ⟨x, ⟨hx, -⟩, rfl⟩; exact hx
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := w635261 hy
        exact ⟨x, ⟨hy, hx⟩, rfl⟩
    refine Matroid.le_eRk_iff.2 ⟨f ⁻¹' I' ∩ s, Set.inter_subset_right, ?_, ?_⟩
    · rw [AlgebraicIndependent.matroid_indep_iff] at hI' ⊢
      rw [← heq] at hI'
      have h1 := (algebraicIndependent_image hinj.injOn).2 hI'
      exact AlgebraicIndependent.of_comp f h1
    · rw [← w288478]
      calc (f ⁻¹' I' ∩ s).encard = (f '' (f ⁻¹' I' ∩ s)).encard := (hinj.encard_image _).symm
        _ = I'.encard := by rw [heq]
  · unfold w211692.v857391
    obtain ⟨I, hIs, hI, hIc⟩ :=
      Matroid.le_eRk_iff.1 (le_refl ((AlgebraicIndependent.matroid K E).eRk s))
    refine Matroid.le_eRk_iff.2 ⟨f '' I, Set.image_mono hIs, ?_, by rw [hinj.encard_image, hIc]⟩
    rw [AlgebraicIndependent.matroid_indep_iff] at hI ⊢
    have h1 : AlgebraicIndependent K (fun x : I => f (x : E)) := hI.map' hinj
    exact (algebraicIndependent_image hinj.injOn).1 h1

def w749604 (σ : ℕ → ℂ →+* ℂ) : v895175 ℂ →+* v895175 ℂ where
  toFun := Filter.Germ.map' (fun f m => σ m (f m)) (by
    intro f g h
    filter_upwards [h] with m hm
    simp [hm])
  map_one' := congrArg Filter.Germ.ofFun (funext fun m => (σ m).map_one)
  map_mul' := fun u v => Filter.Germ.inductionOn₂ u v fun u v =>
    congrArg Filter.Germ.ofFun (funext fun m => (σ m).map_mul (u m) (v m))
  map_zero' := congrArg Filter.Germ.ofFun (funext fun m => (σ m).map_zero)
  map_add' := fun u v => Filter.Germ.inductionOn₂ u v fun u v =>
    congrArg Filter.Germ.ofFun (funext fun m => (σ m).map_add (u m) (v m))

theorem w902471 (σ : ℕ → ℂ →+* ℂ) (f : ℕ → ℂ) :
    w749604 σ (Filter.Germ.ofFun f : v895175 ℂ) = Filter.Germ.ofFun (fun m => σ m (f m)) := rfl

theorem w934034 (K0 : IntermediateField ℚ ℂ) (σ : ℕ → ℂ →ₐ[K0] ℂ) (s : Set (v895175 ℂ)) :
    w981450 K0 (w749604 (fun m => (σ m).toRingHom) '' s) = w981450 K0 s := by
  letI : Algebra K0 (v895175 ℂ) := (w260469.comp (algebraMap K0 ℂ)).toAlgebra
  have hcomm : ∀ k : K0, w749604 (fun m => (σ m).toRingHom) (algebraMap K0 (v895175 ℂ) k) =
      algebraMap K0 (v895175 ℂ) k := by
    intro k
    show w749604 (fun m => (σ m).toRingHom) (Filter.Germ.ofFun (fun _ => algebraMap K0 ℂ k)) =
      Filter.Germ.ofFun (fun _ => algebraMap K0 ℂ k)
    rw [w902471]
    exact congrArg Filter.Germ.ofFun (funext fun m => (σ m).commutes k)
  let Ψ : v895175 ℂ →ₐ[K0] v895175 ℂ := { w749604 (fun m => (σ m).toRingHom) with commutes' := hcomm }
  exact w169223 Ψ s

theorem w765018 {n : ℕ} (K0 : IntermediateField ℚ ℂ) (σ : ℕ → ℂ →ₐ[K0] ℂ)
    (x : ℕ → Fin n → ℂ) :
    Set.range (w141639 (fun m i => σ m (x m i))) =
      w749604 (fun m => (σ m).toRingHom) '' Set.range (w141639 x) := by
  rw [← Set.range_comp]
  rfl

theorem w235239 {n : ℕ} (K0 : IntermediateField ℚ ℂ) (σ : ℕ → ℂ →ₐ[K0] ℂ)
    (x : ℕ → Fin n → ℂ) :
    w981450 K0 (Set.range (w141639 (fun m i => σ m (x m i)))) = w981450 K0 (Set.range (w141639 x)) := by
  rw [w765018, w934034]

end

end w211692.Z.w510069

namespace w211692.Z.w510069

noncomputable section

theorem w484238 {n : ℕ} (y : Fin n → ℂ) (r : ℕ) (h : w608633 y r) :
    ∃ p : Finset (Fin n) × Finset (Fin n) × (Fin n → Fin n),
      p.1.card ≤ r ∧ v088177 p.1 p.2.1 p.2.2 y := by
  classical
  unfold w608633 w211692.w497635 at h
  obtain ⟨T, hT, hi⟩ := h
  let w145145 : Finset (Fin n) := Finset.univ.filter (fun i => w099071.w974330 (y i))
  have w906346 : ∀ i, i ∈ w145145 ↔ w099071.w974330 (y i) := fun i => by simp [w145145]
  have hex : ∀ i, ∃ j, ((i ∈ w145145 ∨ i ∈ T) → j = i) ∧
      (i ∉ w145145 → j ∈ T ∧ j ∉ w145145 ∧ ∃ N : ℕ, w099071.w528275 N (y j) (y i)) := by
    intro i
    by_cases hc : i ∈ w145145
    · exact ⟨i, fun _ => rfl, fun h => absurd hc h⟩
    by_cases w941877 : i ∈ T
    · exact ⟨i, fun _ => rfl, fun _ => ⟨w941877, hc, 1, w652070 _⟩⟩
    rcases hi i with ⟨c, w672386, w144612⟩ | ⟨j, hj, N, hN⟩
    · exact absurd ((w906346 i).2 (by rw [w144612 y (Set.mem_singleton y)]; exact w672386)) hc
    · refine ⟨j, fun h => ?_, fun _ => ⟨hj, fun hjc => hc ((w906346 i).2 ?_), N,
        hN y (Set.mem_singleton y)⟩⟩
      · rcases h with h | h
        · exact absurd h hc
        · exact absurd h w941877
      · exact (w099071.J.w546346 N _ _ (hN y (Set.mem_singleton y))).1 ((w906346 j).1 hjc)
  choose a ha using hex
  exact ⟨⟨T, w145145, a⟩, hT, w906346, fun i hi => (ha i).1 (Or.inl hi), fun i hi => (ha i).1 (Or.inr hi),
    fun i hi => (ha i).2 hi⟩

theorem w897675 {n : ℕ} {T w145145 : Finset (Fin n)} {a : Fin n → Fin n} {y : Fin n → ℂ}
    (h : v088177 T w145145 a y) : (∀ i, a (a i) = a i) ∧ (∀ i, a i ∈ w145145 → i ∈ w145145) := by
  obtain ⟨-, w906346, hT, hoff⟩ := h
  refine ⟨fun i => ?_, fun i hai => ?_⟩
  · by_cases hi : i ∈ w145145
    · rw [w906346 i hi, w906346 i hi]
    · exact hT _ (hoff i hi).1
  · by_contra hi
    exact (hoff i hi).2.1 hai

theorem w727179 {n : ℕ} {T w145145 : Finset (Fin n)} {a : Fin n → Fin n} {y : Fin n → ℂ}
    (σ : ℂ →+* ℂ) (h : v088177 T w145145 a y) : v088177 T w145145 a (fun i => σ (y i)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun i => (h1 i).trans ((w211692.Z.w197219.w877271 σ).2 (y i)).symm, h2, h3, fun i hi => ?_⟩
  obtain ⟨ha, hac, N, hN⟩ := h4 i hi
  exact ⟨ha, hac, N, ((w211692.Z.w197219.w877271 σ).1 N _ _).2 hN⟩

def w451361 {n : ℕ} (K0 : IntermediateField ℚ ℂ) (x : ℕ → Fin n → ℂ) :
    Ideal (MvPolynomial (Fin n) K0) where
  carrier := w546887 K0 x
  add_mem' := fun {F G} hF hG => by
    have hF' : ∀ᶠ m in hyp, MvPolynomial.aeval (x m) F = 0 := hF
    have hG' : ∀ᶠ m in hyp, MvPolynomial.aeval (x m) G = 0 := hG
    show ∀ᶠ m in hyp, MvPolynomial.aeval (x m) (F + G) = 0
    filter_upwards [hF', hG'] with m h1 h2
    rw [map_add, h1, h2, add_zero]
  zero_mem' := Filter.Eventually.of_forall fun m => map_zero _
  smul_mem' := fun c {F} hF => by
    have hF' : ∀ᶠ m in hyp, MvPolynomial.aeval (x m) F = 0 := hF
    show ∀ᶠ m in hyp, MvPolynomial.aeval (x m) (c * F) = 0
    filter_upwards [hF'] with m h
    rw [map_mul, h, mul_zero]

theorem w164239 {n : ℕ} (K0 : IntermediateField ℚ ℂ) (x : ℕ → Fin n → ℂ) :
    ∃ w413139 : Finset (MvPolynomial (Fin n) K0),
      ∀ F, F ∈ w546887 K0 x ↔ F ∈ Ideal.span (w413139 : Set (MvPolynomial (Fin n) K0)) := by
  obtain ⟨w413139, w391614⟩ := IsNoetherian.noetherian (w451361 K0 x)
  refine ⟨w413139, fun F => ?_⟩
  rw [show Ideal.span (w413139 : Set (MvPolynomial (Fin n) K0)) = w451361 K0 x from w391614]
  exact Iff.rfl

theorem w982449 {n : ℕ} {K0 : IntermediateField ℚ ℂ}
    (w413139 : Finset (MvPolynomial (Fin n) K0)) (y : Fin n → ℂ)
    (h : ∀ F ∈ w413139, MvPolynomial.aeval y F = 0) : y ∈ w211692.w122918 (w754429 w413139) := by
  intro F hF
  unfold w754429 at hF
  obtain ⟨G, hG, rfl⟩ := Finset.mem_image.1 hF
  rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
  exact h G hG

theorem v938577 {n : ℕ} {K0 : IntermediateField ℚ ℂ} (σ : ℂ →ₐ[K0] ℂ) (y : Fin n → ℂ)
    (F : MvPolynomial (Fin n) K0) :
    MvPolynomial.aeval (fun i => σ (y i)) F = σ (MvPolynomial.aeval y F) :=
  (MvPolynomial.comp_aeval_apply y σ F).symm

theorem w272156 (A : ℝ) : ∃ D : ℝ, ∀ d : ℝ, D < d → A * Real.sqrt d < d := by
  refine ⟨A ^ 2 + 1, fun d hd => ?_⟩
  have w579870 : 0 < d := by nlinarith [sq_nonneg A]
  have hs : |A| < Real.sqrt d := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg A) (by linarith)
  have hs0 : 0 < Real.sqrt d := Real.sqrt_pos.2 w579870
  calc A * Real.sqrt d ≤ |A| * Real.sqrt d := mul_le_mul_of_nonneg_right (le_abs_self A) hs0.le
    _ < Real.sqrt d * Real.sqrt d := mul_lt_mul_of_pos_right hs hs0
    _ = d := Real.mul_self_sqrt w579870.le

theorem w624692 (c κ e d : ℝ) (_hc : 0 ≤ c) (hκ : 0 < κ) (he : 0 ≤ e) (hd : 0 ≤ d) :
    (10 * (c * (e * d) ^ (2 * κ)) ^ 2) ^ (1 / (8 * κ)) =
      ((10 * c ^ 2) ^ (1 / (8 * κ)) * Real.sqrt e) * Real.sqrt d := by
  have hM : 0 ≤ e * d := mul_nonneg he hd
  have h1 : (c * (e * d) ^ (2 * κ)) ^ 2 = c ^ 2 * (e * d) ^ (4 * κ) := by
    rw [mul_pow, ← Real.rpow_natCast ((e * d) ^ (2 * κ)) 2, ← Real.rpow_mul hM,
      show (2 * κ * ((2 : ℕ) : ℝ)) = 4 * κ by push_cast; ring]
  rw [h1, ← mul_assoc, Real.mul_rpow (by positivity) (Real.rpow_nonneg hM _), ← Real.rpow_mul hM,
    show 4 * κ * (1 / (8 * κ)) = 1 / 2 by field_simp; ring, ← Real.sqrt_eq_rpow,
    Real.sqrt_mul he]
  ring

theorem w690439 {c κ e : ℝ} (hc : 1 ≤ c) (hκ : 0 < κ) (he : 1 ≤ e) (D : ℝ) :
    ∃ B : ℕ, ∀ d : ℝ, 0 ≤ d → (B : ℝ) < c * (e * d) ^ (2 * κ) → D < d := by
  refine ⟨⌈c * (e * max D 0) ^ (2 * κ)⌉₊, fun d hd h => ?_⟩
  have h1 : c * (e * max D 0) ^ (2 * κ) < c * (e * d) ^ (2 * κ) := lt_of_le_of_lt (Nat.le_ceil _) h
  have h2 : (e * max D 0) ^ (2 * κ) < (e * d) ^ (2 * κ) := lt_of_mul_lt_mul_left h1 (by linarith)
  have h3 : e * max D 0 < e * d :=
    (Real.rpow_lt_rpow_iff (by positivity) (by positivity) (by linarith)).1 h2
  have h4 : max D 0 < d := lt_of_mul_lt_mul_left h3 (by linarith)
  exact lt_of_le_of_lt (le_max_left _ _) h4

end

end w211692.Z.w510069

namespace w211692.Z.w510069

noncomputable section

theorem w922172 {n : ℕ} (K0 : IntermediateField ℚ ℂ) (w413139 : Finset (MvPolynomial (Fin n) K0))
    (T w145145 : Finset (Fin n)) (a : Fin n → Fin n) (ε w068218 : ℝ)
    (w000191 : ∀ T' : ℝ, 1 ≤ T' → ∀ (N : Fin n → ℕ) (w421579 : Finset (Fin n → ℂ)),
      (∀ z ∈ w421579, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
        (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ T') ∧
          (∀ i, (g i).det = N i) ∧ w211692.w046545 (w754429 w413139) a w145145 g z) →
      w068218 * T' ^ ε < (w421579.card : ℝ) →
        ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
          w650034 (w754429 w413139) a w145145 g z ∧ z 0 ∈ w421579)
    (w253539 : Fin n → ℂ) (hfd : FiniteDimensional K0 (IntermediateField.adjoin K0 (Set.range w253539)))
    (w800729 : v088177 T w145145 a w253539) (w391614 : ∀ F ∈ w413139, MvPolynomial.aeval w253539 F = 0)
    (w403459 : Fin n → ℕ) (X : ℝ) (hX : 1 ≤ X)
    (hrel : ∀ i, w099071.w528275 (w403459 i) (w253539 (a i)) (w253539 i)) (w205478 : ∀ i ∈ w145145, 2 ≤ w403459 i)
    (hNX : ∀ i, (w403459 i : ℝ) ≤ X)
    (hineq : w068218 * (10 * X ^ 2) ^ ε <
      (Module.finrank K0 (IntermediateField.adjoin K0 (Set.range w253539)) : ℝ)) :
    ∃ y : Fin n → ℂ, (∃ σ : ℂ →ₐ[K0] ℂ, y = fun i => σ (w253539 i)) ∧
      ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
        w650034 (w754429 w413139) a w145145 g z ∧ w211692.w289926 (z 0) = y := by
  classical
  set L := IntermediateField.adjoin K0 (Set.range w253539) with w842274
  have w857003 : ∀ i, w253539 i ∈ L := fun i => IntermediateField.subset_adjoin K0 _ ⟨i, rfl⟩
  let w626597 : (L →ₐ[K0] ℂ) → Fin n → ℂ := fun ι i => ι ⟨w253539 i, w857003 i⟩
  have w855606 : ∀ ι : L →ₐ[K0] ℂ, ∃ σ : ℂ →ₐ[K0] ℂ, w626597 ι = fun i => σ (w253539 i) := by
    intro ι
    have : Algebra.IsAlgebraic K0 L := Algebra.IsAlgebraic.of_finite K0 L
    obtain ⟨σ, hσ⟩ := w099071.C.w643184.1 K0 L (L.val) ι
    exact ⟨σ, funext fun i => (congrArg (fun f : L →ₐ[K0] ℂ => f ⟨w253539 i, w857003 i⟩) hσ).symm⟩
  have hlift := fun (w : ℂ) => w232121 w
  choose w954871 w723805 w958665 w493069 w444947 using hlift
  let w391663 : (Fin n → ℂ) → (Fin n → ℂ) := fun y i => w954871 (y i)
  have w261566 : ∀ y, w211692.w289926 (w391663 y) = y := fun y => funext fun i => w444947 (y i)
  let w421579 : Finset (Fin n → ℂ) := Finset.univ.image (fun ι => w391663 (w626597 ι))
  have hinj : Function.Injective (fun ι : L →ₐ[K0] ℂ => w391663 (w626597 ι)) := by
    intro ι ι' h
    have h1 : w626597 ι = w626597 ι' := by
      have h2 := congrArg w211692.w289926 h
      simp only [w261566] at h2
      exact h2
    refine IntermediateField.algHom_ext_of_eq_adjoin (↥K0) w842274 ?_
    rintro _ ⟨i, rfl⟩
    exact congrFun h1 i
  have hcard : (w421579.card : ℝ) = Module.finrank K0 L := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, AlgHom.card]
  have w402172 : ∀ z ∈ w421579, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ 10 * X ^ 2) ∧
        (∀ i, (g i).det = w403459 i) ∧ w211692.w046545 (w754429 w413139) a w145145 g z := by
    intro z hz
    obtain ⟨ι, -, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨σ, hσ⟩ := w855606 ι
    have w549404 : ∀ i, w099071.w528275 (w403459 i) (w626597 ι (a i)) (w626597 ι i) := by
      intro i
      rw [hσ]
      exact ((w211692.Z.w197219.w877271 σ.toRingHom).1 _ _ _).2 (hrel i)
    have hg : ∀ i, ∃ g : Matrix (Fin 2) (Fin 2) ℤ, w099071.J.v785893 g ∧ g.det = (w403459 i : ℤ) ∧
        w099071.w626052 g (w391663 (w626597 ι) (a i)) (w391663 (w626597 ι) i) := by
      intro i
      have h1 : w099071.w528275 (w403459 i) (w099071.w478872 (w391663 (w626597 ι) (a i))) (w099071.w478872 (w391663 (w626597 ι) i)) := by
        rw [← w513606 (w723805 _), ← w513606 (w723805 _)]
        show w099071.w528275 (w403459 i) (w211692.w478872 (w954871 (w626597 ι (a i)))) (w211692.w478872 (w954871 (w626597 ι i)))
        rw [w444947, w444947]
        exact w549404 i
      exact w099071.J.w306484 (w403459 i) _ _ (w723805 _) (w723805 _) h1
    choose w015617 w220496 w003901 w998494 using hg
    have w296507 : ∀ i, ((w015617 i).map (Int.cast : ℤ → ℝ)).det = (w403459 i : ℝ) := by
      intro i
      have h := w003901 i
      rw [Matrix.det_fin_two] at h ⊢
      simp only [Matrix.map_apply]
      have h' : (((w015617 i 0 0 * w015617 i 1 1 - w015617 i 0 1 * w015617 i 1 0 : ℤ)) : ℝ) = ((w403459 i : ℤ) : ℝ) := by
        rw [h]
      push_cast at h'
      exact h'
    have heqR : ∀ i, ((((w015617 i).map (Int.cast : ℤ → ℝ)) 0 0 : ℝ) : ℂ) * w391663 (w626597 ι) (a i) +
        ((((w015617 i).map (Int.cast : ℤ → ℝ)) 0 1 : ℝ) : ℂ) =
        w391663 (w626597 ι) i * (((((w015617 i).map (Int.cast : ℤ → ℝ)) 1 0 : ℝ) : ℂ) * w391663 (w626597 ι) (a i) +
          ((((w015617 i).map (Int.cast : ℤ → ℝ)) 1 1 : ℝ) : ℂ)) := by
      intro i
      have h := (w998494 i).2
      simp only [Matrix.map_apply, Complex.ofReal_intCast]
      exact h
    refine ⟨fun i => (w015617 i).map (Int.cast : ℤ → ℝ), fun i r s => ⟨⟨w015617 i r s, rfl⟩, ?_⟩,
      w296507, ?_, fun i => ⟨w958665 _, w493069 _, w723805 _, ?_, heqR i, fun hi => ⟨w800729.2.1 i hi, ?_⟩⟩⟩
    · have hb := w376260 ((w015617 i).map (Int.cast : ℤ → ℝ)) (w391663 (w626597 ι) (a i)) (w391663 (w626597 ι) i)
        (fun r s => ⟨w015617 i r s, rfl⟩) (by rw [w296507]; exact_mod_cast (by
          have := (w998494 i).1; rw [w003901 i] at this; exact_mod_cast this))
        (w958665 _) (w413212 (w723805 _) (w958665 _) (w493069 _)) (w958665 _)
        (w413212 (w723805 _) (w958665 _) (w493069 _)) (heqR i) r s
      rw [w296507] at hb
      have w595136 : (0 : ℝ) ≤ w403459 i := Nat.cast_nonneg _
      have hsq : (w403459 i : ℝ) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ w595136 (hNX i) 2
      linarith
    · exact w982449 w413139 _ (by
        rw [w261566, hσ]
        intro F hF
        rw [v938577, w391614 F hF, map_zero])
    · rw [w296507]
      have := (w998494 i).1
      rw [w003901 i] at this
      exact_mod_cast this
    · have hai := w800729.2.1 i hi
      have hM := w998494 i
      rw [hai] at hM
      have h2 : (2 : ℤ) ≤ (w015617 i).det := by rw [w003901 i]; exact_mod_cast w205478 i hi
      have := w874081 (w015617 i) (w391663 (w626597 ι) i) (w723805 _) (w220496 i) hM h2
      simp only [Matrix.map_apply]
      exact_mod_cast this
  have w857782 : (1 : ℝ) ≤ 10 * X ^ 2 := by nlinarith
  have hlt : w068218 * (10 * X ^ 2) ^ ε < (w421579.card : ℝ) := by rw [hcard]; exact hineq
  obtain ⟨g, z, w691869, w333658⟩ := w000191 _ w857782 w403459 w421579 w402172 hlt
  obtain ⟨ι, -, hι⟩ := Finset.mem_image.1 w333658
  obtain ⟨σ, hσ⟩ := w855606 ι
  refine ⟨w626597 ι, ⟨σ, hσ⟩, g, z, w691869, ?_⟩
  rw [← hι, w261566]

end

end w211692.Z.w510069

namespace w211692.Z.w510069

noncomputable section

theorem w685256 : w211692.Z.w326272 := by
  intro c κ hb w755951 n K0 hK0 x r hrn w359813 halg
  classical
  have hκ : 1 ≤ κ := hb.1
  have hc : 1 ≤ c := hb.2.1
  have hL := w422301 c κ hb
  obtain ⟨w022064, t, ht, e, he1, w795580⟩ := w021977 K0 hK0
  obtain ⟨w413139, w391614⟩ := w164239 K0 x
  have w758392 : ∀ᶠ m in hyp, ∀ F ∈ w413139, MvPolynomial.aeval (x m) F = 0 :=
    (Filter.eventually_all_finset w413139).2 fun F hF => (w391614 F).2 (Ideal.subset_span hF)
  have w555552 : ∀ᶠ m in hyp, ∃ p : Finset (Fin n) × Finset (Fin n) × (Fin n → Fin n),
      p.1.card ≤ r ∧ v088177 p.1 p.2.1 p.2.2 (x m) := by
    filter_upwards [w359813.1] with m hm
    exact w484238 (x m) r hm.1
  obtain ⟨⟨T, w145145, a⟩, w196787⟩ := w962997 _ w555552
  obtain ⟨m0, hm0⟩ := w196787.exists
  have w351038 : T.card ≤ r := hm0.1
  obtain ⟨w824370, w751686⟩ := w897675 hm0.2
  let w293545 : ℕ → ℕ := fun m => Module.finrank K0 (IntermediateField.adjoin K0 (Set.range (x m)))
  let w936480 : ℕ → ℕ := fun m => e * w293545 m
  have w126027 : ∀ᶠ m in hyp,
      FiniteDimensional K0 (IntermediateField.adjoin K0 (Set.range (x m))) := by
    filter_upwards [halg] with m hm
    refine IntermediateField.finiteDimensional_adjoin (fun y hy => ?_)
    obtain ⟨i, rfl⟩ := hy
    exact (hm i).isIntegral
  have w015891 : ∀ᶠ m in hyp, ∀ i, ∃ N : ℕ, w099071.w528275 N (x m (a i)) (x m i) ∧
      (i ∈ w145145 → 2 ≤ N) ∧ (N : ℝ) ≤ c * (w936480 m : ℝ) ^ (2 * κ) := by
    filter_upwards [w126027, w196787] with m hfd w800729
    obtain ⟨-, w198483, w317988, -, hoff⟩ := w800729
    intro i
    have hd := fun j => w795580 _ hfd (x m j) (IntermediateField.subset_adjoin K0 _ ⟨j, rfl⟩)
    by_cases hi : i ∈ w145145
    · have hai : a i = i := w317988 i hi
      obtain ⟨N, hN2, w285842, w194011⟩ :=
        (hL w022064 t ht (w936480 m)).2 (x m i) (hd i).1 (hd i).2 ((w198483 i).1 hi)
      exact ⟨N, by rw [hai]; exact w194011, fun _ => hN2, w285842⟩
    · obtain ⟨-, hac, N, hN⟩ := hoff i hi
      have w641499 : ¬ w099071.w974330 (x m (a i)) := fun h => hac ((w198483 (a i)).2 h)
      exact ⟨N, hN, fun h => absurd h hi,
        (hL w022064 t ht (w936480 m)).1 _ _ N (hd (a i)).1 (hd i).1 (hd (a i)).2 (hd i).2 w641499 hN⟩
  obtain ⟨i0, -, w802658⟩ : ∃ i ∈ (Finset.univ : Finset (Fin n)), i ∉ T :=
    Finset.exists_mem_notMem_of_card_lt_card (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  have w365994 : ∀ B : ℕ, ∀ᶠ m in hyp, (B : ℝ) < c * (w936480 m : ℝ) ^ (2 * κ) := by
    intro B
    by_contra hB
    have hB' : ∀ᶠ m in hyp, c * (w936480 m : ℝ) ^ (2 * κ) ≤ B := by
      have h1 := (Ultrafilter.eventually_not (f := Filter.hyperfilter ℕ)).2 hB
      filter_upwards [h1] with m hm
      exact not_lt.1 hm
    have hfix : ∀ᶠ m in hyp, ∃ N : Fin (B + 1),
        w099071.w528275 (N : ℕ) (x m (a i0)) (x m i0) ∧ (i0 ∈ w145145 → 2 ≤ (N : ℕ)) := by
      filter_upwards [w015891, hB'] with m hN hb'
      obtain ⟨N, h1, h2, h3⟩ := hN i0
      have h4 : (N : ℝ) ≤ B := h3.trans hb'
      have h5 : N ≤ B := by exact_mod_cast h4
      exact ⟨⟨N, by omega⟩, h1, h2⟩
    obtain ⟨N, hN⟩ := w962997 _ hfix
    have w869464 : a i0 ≠ i0 ∨ 2 ≤ (N : ℕ) := by
      by_cases hi : i0 ∈ w145145
      · obtain ⟨m1, hm1⟩ := hN.exists
        exact Or.inr (hm1.2 hi)
      · left
        intro h
        have h1 : a i0 ∈ T := (hm0.2.2.2.2 i0 hi).1
        rw [h] at h1
        exact w802658 h1
    have hno := w359813.2 (N : ℕ) (a i0) i0 w869464
    obtain ⟨m1, hm1, w304552⟩ := (hN.and hno).exists
    exact w304552 hm1.1
  have w336326 : 0 < κ := by linarith
  obtain ⟨w068218, w744938⟩ := w755951 n (w754429 w413139) a w145145 w824370 w751686 (1 / (8 * κ)) (by positivity)
  obtain ⟨D, hD⟩ := w272156 (w068218 * ((10 * c ^ 2) ^ (1 / (8 * κ)) * Real.sqrt e))
  obtain ⟨B, hB⟩ := w690439 hc w336326 (show (1 : ℝ) ≤ e by exact_mod_cast he1) D
  have w096550 : ∀ᶠ m in hyp,
      w068218 * (10 * (c * (w936480 m : ℝ) ^ (2 * κ)) ^ 2) ^ (1 / (8 * κ)) < (w293545 m : ℝ) := by
    filter_upwards [w365994 B] with m hm
    have w426712 : (w936480 m : ℝ) = (e : ℝ) * (w293545 m : ℝ) := by
      show ((e * w293545 m : ℕ) : ℝ) = _
      push_cast
      ring
    rw [w426712] at hm ⊢
    have w296089 := hB (w293545 m) (Nat.cast_nonneg _) hm
    rw [w624692 c κ e (w293545 m) (by linarith) w336326 (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← mul_assoc]
    exact hD _ w296089
  have hP : ∀ᶠ m in hyp, ∃ y : Fin n → ℂ, (∃ σ : ℂ →ₐ[K0] ℂ, y = fun i => σ (x m i)) ∧
      ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
        w650034 (w754429 w413139) a w145145 g z ∧ w211692.w289926 (z 0) = y := by
    filter_upwards [w126027, w196787, w758392, w015891, w096550] with m hfd w800729 hgs hN w660186
    choose w403459 w786931 w884177 w470058 using hN
    have hX : (1 : ℝ) ≤ c * (w936480 m : ℝ) ^ (2 * κ) := by
      have w110546 : 0 < w293545 m := Module.finrank_pos
      have w844882 : 0 < w936480 m := Nat.mul_pos (by omega) w110546
      have hM1 : (1 : ℝ) ≤ (w936480 m : ℝ) := by exact_mod_cast w844882
      have h1 := Real.one_le_rpow hM1 (by linarith : (0 : ℝ) ≤ 2 * κ)
      nlinarith
    exact w922172 K0 w413139 T w145145 a (1 / (8 * κ)) w068218 w744938 (x m) hfd w800729.2 hgs w403459 _ hX w786931
      (fun i hi => w884177 i hi) w470058 w660186
  have hex : ∀ m, ∃ y : Fin n → ℂ, (∃ σ : ℂ →ₐ[K0] ℂ, y = fun i => σ (x m i)) ∧
      ((∃ y' : Fin n → ℂ, (∃ σ : ℂ →ₐ[K0] ℂ, y' = fun i => σ (x m i)) ∧
        ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
          w650034 (w754429 w413139) a w145145 g z ∧ w211692.w289926 (z 0) = y') →
        ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
          w650034 (w754429 w413139) a w145145 g z ∧ w211692.w289926 (z 0) = y) := by
    intro m
    by_cases h : ∃ y' : Fin n → ℂ, (∃ σ : ℂ →ₐ[K0] ℂ, y' = fun i => σ (x m i)) ∧
        ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
          w650034 (w754429 w413139) a w145145 g z ∧ w211692.w289926 (z 0) = y'
    · obtain ⟨y', w664326, hy'⟩ := h
      exact ⟨y', w664326, fun _ => hy'⟩
    · exact ⟨x m, ⟨AlgHom.id K0 ℂ, rfl⟩, fun h' => absurd h' h⟩
  choose x' w736749 w947445 using hex
  choose σ hσ using w736749
  have w038371 : x' = fun m i => σ m (x m i) := funext fun m => hσ m
  refine ⟨x', T, w145145, a, w413139, fun m => ⟨σ m, hσ m⟩, ?_, ?_, w351038, ?_, ?_⟩
  · rw [w038371]
    exact (w211692.Z.w197219.w422658 n K0 x r 0 σ).1 w359813
  · rw [w038371]
    exact w235239 K0 σ x
  · intro F
    rw [w038371, (w211692.Z.w197219.w422658 n K0 x r 0 σ).2]
    exact w391614 F
  · filter_upwards [hP, w196787] with m hg w800729
    obtain ⟨g, z, w691869, hz⟩ := w947445 m hg
    refine ⟨?_, g, z, w691869, hz⟩
    rw [hσ m]
    exact w727179 (σ m).toRingHom w800729.2

theorem w282834 : w211692.Z.v952115 := w211692.Z.w836807 w099071.G.w317324 w685256

end

end w211692.Z.w510069
