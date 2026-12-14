module
public import P.M16063
public import P.M35996

public section

namespace w439130.w250134.w618655
open w357961 NumberField Module w351061 w439130.V.w618655 w439130.V.w618655.v477383 w439130.V.v801307 MvPolynomial
open w439130.w966260.v542217 (v483322)
open w066971 w867636
open w439130.v896959 (w168457 w627752)
open Fintype (card)

private lemma w879351 {F : Type} [Field F] [NumberField F] (x y : F) :
    w351061.ht (x / y) ≤ w351061.ht x + w351061.ht y := by
  have h := Height.logHeight₁_mul_le x y⁻¹
  rw [Height.logHeight₁_inv, ← div_eq_mul_inv] at h
  unfold w351061.ht
  rw [← add_div]
  gcongr

private lemma w189765 {x : ℝ} (hx : 1 ≤ x) : Real.log ⌈Real.exp x⌉₊ ≤ 2 * x := by
  have hpos : (0 : ℝ) < ⌈Real.exp x⌉₊ := (Real.exp_pos x).trans_le (Nat.le_ceil _)
  rw [Real.log_le_iff_le_exp hpos]
  have h2 : 2 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hsq : Real.exp (2 * x) = Real.exp x * Real.exp x := by
    rw [two_mul, Real.exp_add]
  have hlt := Nat.ceil_lt_add_one (Real.exp_pos x).le
  nlinarith

private lemma w113987 {G : ℕ → ℕ} (hG : w767388 G) {g a b c : ℕ} (h : c + b + a ≤ g) :
    13 * a + 4 * a * b + c + 5 ≤ G (5 * g + 2) + 2 ∧ 2 * g + 2 * a + 6 ≤ G (5 * g + 2) + 2 ∧
      G (G (5 * g + 2) + 2) ≤ G^[99] g ∧
      2 * g * ((g + 1) * G (5 * g + 2) + 4 * g * g) ≤ G^[99] g := by
  have w462571 := hG.2 (5 * g + 2)
  have hsq : (5 * g + 2 + 2) ^ 2 ≤ (5 * g + 2 + 2) ^ (5 * g + 2 + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hab : a * b ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨-, -, -, hmono, w252694, w004267, -⟩ := w174552 G hG
  have up : ∀ {i j x}, x ≤ G^[i] g → i ≤ j → x ≤ G^[j] g := fun hx hij =>
    hx.trans (hmono _ _ g g hij le_rfl)
  have hg : ∀ i, g ≤ G^[i] g := fun i => up (i := 0) le_rfl (Nat.zero_le i)
  have hc : ∀ {m}, m ≤ 10 ^ 9 → ∀ i, 3 ≤ i → m ≤ G^[i] g := fun hm i hi => up (hm.trans (w004267 g)) hi
  have w485891 : 5 * g ≤ G^[4] g := (w252694 3 g 5 g (hc (by norm_num) 3 le_rfl) (hg 3)).2.1
  have hgm : 5 * g + 2 ≤ G^[5] g := (w252694 4 g _ 2 w485891 (hc (by norm_num) 4 (by norm_num))).1
  have hX : G (5 * g + 2) ≤ G^[6] g := (w252694 5 g _ _ hgm hgm).2.2.2.2.2
  have hg₁ : G (5 * g + 2) + 2 ≤ G^[7] g := (w252694 6 g _ 2 hX (hc (by norm_num) 6 (by norm_num))).1
  have w624352 : G (G (5 * g + 2) + 2) ≤ G^[8] g := (w252694 7 g _ _ hg₁ hg₁).2.2.2.2.2
  have hg1 : g + 1 ≤ G^[7] g := (w252694 6 g g 1 (hg 6) (hc (by norm_num) 6 (by norm_num))).1
  have h1 : (g + 1) * G (5 * g + 2) ≤ G^[8] g := (w252694 7 g _ _ hg1 (up hX (by norm_num))).2.1
  have h4 : 4 * g ≤ G^[7] g := (w252694 6 g 4 g (hc (by norm_num) 6 (by norm_num)) (hg 6)).2.1
  have w202164 : 4 * g * g ≤ G^[8] g := (w252694 7 g _ _ h4 (hg 7)).2.1
  have hs : (g + 1) * G (5 * g + 2) + 4 * g * g ≤ G^[9] g := (w252694 8 g _ _ h1 w202164).1
  have h2 : 2 * g ≤ G^[9] g :=
    up ((w252694 6 g 2 g (hc (by norm_num) 6 (by norm_num)) (hg 6)).2.1) (by norm_num)
  exact ⟨by nlinarith, by nlinarith, up w624352 (by norm_num),
    up (w252694 9 g _ _ h2 hs).2.1 (by norm_num)⟩

private lemma w603639 {G : ℕ → ℕ} (w727006 : w291650) (merge : w583528 G) {ζ φ : Type}
    [Fintype ζ] [Fintype φ] {g : ℕ} (hcard : card ζ + card φ ≤ g) {F : Type} [Field F]
    [NumberField F] (hd : finrank ℚ F ≤ g) {J r : ℝ} {z : φ → ζ → F} {β : φ → F}
    {a : InfinitePlace F → φ} {b : FinitePlace F → φ} (hr : w627752 F ≤ r) (w422802 : r ≤ J)
    (hz : ∀ f i, w351061.ht (z f i) ≤ g * J) (hβ : ∀ f, β f ≠ 0 ∧ w351061.ht (β f) ≤ g * J)
    (hfin : ∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1)
    (hinf : ∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ Real.exp r) :
    ∃ N ≤ G (5 * g + 2), ∃ (n : φ × Bool → Bool → 𝓞 F) (w : φ × Bool → Bool → ζ → 𝓞 F)
      (y c : φ × Bool → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ w168457 (n f s) ≤ ν ∧
        ∀ i, (w f s i : F) = n f s * z f.1 i ∧ w168457 (w f s i) ≤ ν + 2 * r) ∧
      (∀ f, w168457 (y f) ≤ ν' ∧ w168457 (c f) ≤ N * J) ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ w168457 U ≤ N * J ∧
      M ≠ 0 ∧ w168457 M ≤ N * w627752 F ∧ w168457 μ ≤ N * J ∧ ∑ f, (y f : F) * n f true ^ (2 * g) / β f.1 ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ (2 * g) / β f.1 =
        U * (∑ f, (c f : F) * n f false ^ (2 * g) / β f.1 +
          μ * ∑ f, (y f : F) * n f true ^ (2 * g) / β f.1) ∧
      finrank ℚ F * (ν' + 2 * g * ν) + w136331 β a b ≤ v023688 (Algebra.norm ℤ U) + N * w627752 F := by
  obtain ⟨hD1, hlh⟩ := w727006 F
  have hr1 : 1 ≤ r := hD1.trans hr
  set q : ℕ := ⌈Real.exp r⌉₊
  have hq : Real.exp r ≤ q := Nat.le_ceil _
  have w190203 : (0 : ℝ) < q := (Real.exp_pos _).trans_le hq
  have w302002 : w168457 (q : 𝓞 F) ≤ 2 * r := by
    obtain ⟨-, -, -, -, -, -, -, -, -, hint⟩ := hlh 0 0
    have h := hint q
    rw [Int.cast_natCast] at h
    rw [h, w439130.v023688, Int.cast_natCast, abs_of_nonneg w190203.le, max_eq_right (by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity))]
    exact w189765 hr1
  have w328321 : w351061.ht (q : F) ≤ 2 * r := by
    obtain ⟨-, -, -, -, -, w774704, -⟩ := hlh (q : 𝓞 F) 0
    simpa using w774704.trans w302002
  let z' : φ × Bool → ζ → F := fun f i => if f.2 then z f.1 i / q else z f.1 i
  have hz' : ∀ f i, w351061.ht (z' f i) ≤ ((g : ℝ) + 2) * J := by
    rintro ⟨f, _ | _⟩ i
    · simp only [z', Bool.false_eq_true, ↓reduceIte]
      nlinarith [hz f i]
    · simp only [z', ↓reduceIte]
      nlinarith [w879351 (z f i) q, hz f i]
  have ha' : ∀ (v : InfinitePlace F) i, v (z' (a v, true) i) ≤ 1 := by
    intro v i
    simp only [z', ↓reduceIte, map_div₀, InfinitePlace.map_natCast]
    exact (div_le_one w190203).mpr ((hinf v i).trans hq)
  have hb' : ∀ (w : FinitePlace F) i, w (z' (b w, false) i) ≤ 1 := by
    simpa [z'] using hfin
  have w654637 : card ζ + card (φ × Bool) + finrank ℚ F + 2 * g ≤ 5 * g + 2 := by
    rw [Fintype.card_prod, Fintype.card_bool]
    omega
  have w624850 : (g : ℝ) + 2 ≤ ((5 * g + 2 : ℕ) : ℝ) := by
    push_cast
    linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  obtain ⟨N, w729679, hN⟩ := merge ζ (φ × Bool) _ (2 * g) _ _ w654637 w624850
  obtain ⟨n, w, y, c, U, M, μ, ν, ν', hn, hyc, hν, hν', -, w898940, hM, w104236, w573652, hΘ, hrel, w472461⟩ :=
    hN F rfl J z' (fun f => β f.1) (fun v => (a v, true)) (fun w => (b w, false))
      (hr.trans w422802) hz' (fun f => ⟨(hβ f.1).1, (hβ f.1).2.trans (by nlinarith)⟩) hb' ha'
  let w' : φ × Bool → Bool → ζ → 𝓞 F := fun f s i => if f.2 then (q : 𝓞 F) * w f s i else w f s i
  have hw' : ∀ f s i, (w' f s i : F) = n f s * z f.1 i ∧ w168457 (w' f s i) ≤ ν + 2 * r := by
    rintro ⟨f, _ | _⟩ s i
    · refine ⟨by simpa [w', z'] using ((hn (f, false) s).2.2 i).1, ?_⟩
      simp only [w', Bool.false_eq_true, ↓reduceIte]
      linarith [((hn (f, false) s).2.2 i).2]
    · have h : (w (f, true) s i : F) = n (f, true) s * (z f i / q) := ((hn (f, true) s).2.2 i).1
      have hq' : (q : F) ≠ 0 := Nat.cast_ne_zero.mpr (by exact_mod_cast w190203.ne')
      refine ⟨?_, ?_⟩
      · calc ((w' (f, true) s i : 𝓞 F) : F) = (q : F) * (w (f, true) s i : F) := by
              simp only [w', ↓reduceIte]
              push_cast
              ring
          _ = _ := by rw [h]; field_simp
      · simp only [w', ↓reduceIte]
        linarith [(hlh (q : 𝓞 F) (w (f, true) s i)).1, ((hn (f, true) s).2.2 i).2]
  refine ⟨N, w729679, n, w', y, c, U, M, μ, ν, ν', fun f s => ⟨(hn f s).1, (hn f s).2.1,
    fun i => hw' f s i⟩, hyc, hν, hν', w898940, hM, w104236, w573652, hΘ, hrel, ?_⟩
  have horder : w439130.V.w136331 (fun f => β f.1) (fun v => (a v, true)) (fun w => (b w, false)) =
      w136331 β a b := rfl
  rw [horder] at w472461
  push_cast at w472461
  exact w472461

private lemma w810395 {g d N X E J r L O P γ ν ν' g₁ : ℝ} (hg : 0 ≤ g) (hd : d ≤ g)
    (w595136 : 0 ≤ N) (hNX : N ≤ X) (w831488 : 1 ≤ L) (hLr : L ≤ r) (w939143 : E * r = J)
    (hT : 2 * g * ((g + 1) * X + 4 * g * g) ≤ E) (hg₁ : 2 * g ≤ g₁) (w632629 : 0 < J)
    (w861628 : γ * J = N * L + ν' + 2 * g * (ν + 2 * r)) (hP : P < d * γ * J + J / g₁)
    (w472461 : d * (ν' + 2 * g * ν) + O ≤ P + N * L) : g * O < J := by
  have w356450 : d * γ * J = d * (N * L + ν' + 2 * g * (ν + 2 * r)) := by rw [mul_assoc, w861628]
  have hO : O < (d + 1) * N * L + 4 * d * g * r + J / g₁ := by linarith
  rcases hg.eq_or_lt with hg0 | w453817
  · rw [← hg0, zero_mul]
    exact w632629
  have w501104 : 0 < g₁ := by linarith
  have h1 : (d + 1) * N * L ≤ (g + 1) * X * r :=
    mul_le_mul (mul_le_mul (by linarith) hNX w595136 (by linarith)) hLr (by linarith) (by nlinarith)
  have h2 : 4 * d * g * r ≤ 4 * g * g * r := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  have h3 : g * (J / g₁) ≤ J / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ w501104 two_pos]
    nlinarith
  have h4 := mul_le_mul_of_nonneg_right hT (by linarith : (0 : ℝ) ≤ r)
  rw [w939143] at h4
  have h5 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) w453817.le
  calc g * O < g * ((d + 1) * N * L + 4 * d * g * r + J / g₁) := mul_lt_mul_of_pos_left hO w453817
    _ ≤ J := by linarith

theorem w903419 : w118601 := by
  intro w727006 w564485 G G' hL merge w673397 ι ζ φ _ _ _ S z β g hcard hS w694793 F _ _ hd J t a b w513829
    w579418 hz hβ hfin hinf
  obtain ⟨hsize, hnum, w624352, w351366⟩ := w113987 hL.1 (a := card φ) (b := card ζ)
    (c := card ι) (by omega)
  obtain ⟨hD1, hlh⟩ := w727006 F
  have w400209 : (1 : ℝ) ≤ G' g := by
    obtain ⟨hlt, -, -, hmono, -⟩ := w174552 G hL.1
    have h1 : G^[1] g ≤ G^[99] g := hmono 1 99 g g (by norm_num) le_rfl
    have h2 := hlt g
    simp only [Function.iterate_one] at h1
    exact_mod_cast (show 1 ≤ G' g by have := hL.2 g; omega)
  have w076856 : (0 : ℝ) < G' g := by linarith
  have w632629 : 0 < J := by nlinarith
  obtain ⟨r, w125413⟩ : ∃ r : ℝ, r = J / G' g := ⟨_, rfl⟩
  have w939143 : (G' g : ℝ) * r = J := by rw [w125413, mul_div_cancel₀ _ w076856.ne']
  have hr : w627752 F ≤ r := by rw [w125413, le_div_iff₀ w076856]; linarith
  have w422802 : r ≤ J := by nlinarith
  have w896121 : ∀ (v : InfinitePlace F) i, v (t (z (a v) i)) ≤ Real.exp r := by
    intro v i
    by_cases h0 : v (t (z (a v) i)) = 0
    · rw [h0]
      exact (Real.exp_pos r).le
    · have w463900 : Real.log (v (t (z (a v) i))) ≤ r := by
        rw [w125413, le_div_iff₀ w076856]
        linarith [hinf v i]
      calc _ ≤ |v (t (z (a v) i))| := le_abs_self _
        _ = Real.exp (Real.log _) := (Real.exp_log_eq_abs h0).symm
        _ ≤ Real.exp r := Real.exp_le_exp.2 w463900
  obtain ⟨N, w729679, n, w, y, c, U, M, μ, ν, ν', hn, hyc, hν, hν', w898940, hM, w104236, w573652, hΘ, hrel,
    w472461⟩ := w603639 w727006 merge (by omega) hd hr w422802 hz hβ hfin w896121
  let x : w066971 ζ φ → 𝓞 F := Sum.elim (fun q => n q.1 q.2) <|
    Sum.elim (fun q => w q.1 q.2.1 q.2.2) <| Sum.elim y <| Sum.elim c ![U, M, μ]
  have hzero' := w074873 (S := S) (z := z) (A := 2 * g) w579418 (fun f => (hβ f).1)
    (fun f s => (hn f s).1) (fun f s i => ((hn f s).2.2 i).1) hM rfl hΘ hrel
  have hNX : (N : ℝ) ≤ G (5 * g + 2) := by exact_mod_cast w729679
  have w595136 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hxs : ∀ l, w168457 (x l) ≤ ((G (5 * g + 2) + 2 : ℕ) : ℝ) * J := by
    have w333736 : (N : ℝ) * w627752 F ≤ N * J := mul_le_mul_of_nonneg_left (hr.trans w422802) w595136
    have w619423 : (N : ℝ) * J + 2 * J ≤ ((G (5 * g + 2) + 2 : ℕ) : ℝ) * J := by
      push_cast
      nlinarith
    rintro (⟨f, s⟩ | ⟨f, s, i⟩ | f | f | j)
    · exact ((hn f s).2.1.trans hν).trans (by linarith)
    · exact ((hn f s).2.2 i).2.trans (by linarith)
    · exact ((hyc f).1.trans hν').trans (by linarith)
    · exact (hyc f).2.trans (by linarith)
    · fin_cases j
      · exact w898940.trans (by linarith)
      · exact w104236.trans (by linarith)
      · exact w573652.trans (by linarith)
  let τ : w066971 ζ φ → ℝ := fun l => w168457 (x l) / J
  set γ : ℝ := (N * w627752 F + ν' + 2 * g * (ν + 2 * r)) / J with hγ
  have w098827 := w053598 (S := S) (z := z) (β := β) (k' := G (5 * g + 2) + 2)
    (τ := τ) (s := (ν + 2 * r) / J) (γ := γ) w564485 w694793 (by omega) (fun f => ⟨?_, fun i => ?_⟩)
    (fun f => ?_)
  rotate_left
  · exact div_le_div_of_nonneg_right ((hn f true).2.1.trans (by linarith)) w632629.le
  · exact div_le_div_of_nonneg_right ((hn f true).2.2 i).2 w632629.le
  · have key : w168457 M + w168457 (y f) + 2 * g * (ν + 2 * r) ≤ N * w627752 F + ν' + 2 * g * (ν + 2 * r) := by
      linarith [(hyc f).1]
    calc w168457 M / J + w168457 (y f) / J + 2 * (g : ℕ) * ((ν + 2 * r) / J)
        = (w168457 M + w168457 (y f) + 2 * g * (ν + 2 * r)) / J := by ring
      _ ≤ γ := div_le_div_of_nonneg_right key w632629.le
  obtain ⟨f₀, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hΘ
  have w221587 : 0 ≤ ν := (hlh _ 0).2.2.2.1.trans (hn f₀ true).2.1
  have w854187 : 0 ≤ ν' := (hlh _ 0).2.2.2.1.trans (hyc f₀).1
  have w528902 : 0 ≤ γ := by
    have : 0 ≤ (N : ℝ) * w627752 F := mul_nonneg w595136 (by linarith)
    exact div_nonneg (add_nonneg (add_nonneg this w854187) (mul_nonneg (by positivity)
      (by linarith))) w632629.le
  have w852667 : ((G (G (5 * g + 2) + 2) : ℕ) : ℝ) * w627752 F ≤ J :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast w624352.trans (hL.2 g)) (by linarith)).trans w513829
  have hU : v023688 (Algebra.norm ℤ U) < _ := w673397 (w066971 ζ φ) (w867636 ι φ)
    (w411201 S z β (2 * g)) w696722 (G (5 * g + 2) + 2) (by rw [w655828]; exact hsize)
    (w636149 hS (by omega) (by rw [Fintype.card_prod, Fintype.card_bool]; omega))
    F (by omega) J γ x _ τ w852667 hzero'
    (fun l => ⟨by rw [div_mul_cancel₀ _ w632629.ne'], by rw [div_le_iff₀ w632629]; exact hxs l⟩) w528902 w098827
  have hT : ((2 * g * ((g + 1) * G (5 * g + 2) + 4 * g * g) : ℕ) : ℝ) ≤ G' g := by
    exact_mod_cast w351366.trans (hL.2 g)
  push_cast at hT
  refine w810395 (Nat.cast_nonneg g) (by exact_mod_cast hd) w595136 hNX hD1 hr w939143 hT
    (g₁ := ((G (5 * g + 2) + 2 : ℕ) : ℝ)) (γ := γ) (P := v023688 (Algebra.norm ℤ U))
    (by exact_mod_cast (show 2 * g ≤ G (5 * g + 2) + 2 by omega)) w632629
    (by rw [hγ, div_mul_cancel₀ _ w632629.ne']) (by rw [add_mul, one_div_mul_eq_div] at hU; exact hU)
    w472461

end w439130.w250134.w618655
