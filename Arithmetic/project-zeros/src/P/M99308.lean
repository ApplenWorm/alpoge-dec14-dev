module
public import P.M03453
public import P.M23067
public import P.M22294
public import P.M45275
public import P.M61051
public import P.M31082
public import P.M48199
public import P.M72247
public import P.M83755

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w616383

open w920300.v468098

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857 w920300.w142571

section Aux

variable {w : w883580.w178017}

private theorem w059306 {Γ : Type} [Fintype Γ] {y y' : w889322 w Γ} {R R' o o' : ℝ} (h : w790130 y R o)
    (hy : ∀ X, y.Y X = y'.Y X) (hR : R ≤ R') (ho : o ≤ o') : w790130 y' R' o' := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, hu.mono hR, by rw [← hy X]; exact hd.trans ho⟩

private theorem w220135 {sc : w816080} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {st : σ → ℕ → ℝ → ℝ≥0} (ζ : ∀ α, w551197 w sc (q α) (st α)) (hζ : ∀ α, w648824.w464626 (ζ α)) {S K : ℝ}
    (hS : 100 ≤ S) (hΛ : S ^ 10 ≤ sc.ω.Λ) (hK0 : 0 ≤ K)
    (hRS : (Fintype.card σ : ℝ) * (sc.G + 1) ≤ S) (hBS : (Fintype.card σ : ℝ) * (sc.G + K) ≤ S)
    (hK : 10 ^ 4 * ((Fintype.card σ : ℝ) * (sc.G + 1) + 1) * Real.log S ≤ K) :
    v542217 (w889322.v361912 fun α => (ζ α).tow889322) (Fintype.card σ * (sc.G + 1))
      (Fintype.card σ * (sc.G + K)) (Fintype.card σ * ((1 / sc.T) + 1 / S)) := by
  intro X hX
  have w111153 : ∀ α, w369767 fun o => X o α := w883580.w644756 (X := fun α o => X o α) hX
  have hS0 : 0 < S := by linarith
  have w736210 : 0 ≤ sc.G := by linarith [sc.w487912, sc.w935568]
  have he0 : 0 ≤ (1 / sc.T) := by have := sc.w487912; positivity
  have hL : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hinv : ∀ n : ℝ, 0 ≤ n → n / S ≤ n := fun n hn => div_le_self hn (by linarith)
  let N := Fintype.card σ
  let rel : w.A.M.F → ℕ → Prop := fun x n => (n = 0 → x = 0) ∧ (1 ≤ n → n ≤ N →
    w.v090508 x (n * sc.G + ((n : ℝ) - 1) / S) (n * sc.G + ((n : ℝ) - 1) * K) (n * (1 / sc.T) + ((n : ℝ) - 1) / S))
  have hbase : rel 0 0 := ⟨fun _ => rfl, fun h => absurd h (by norm_num)⟩
  have w424931 : ∀ (x : w.A.M.F) (a : ℕ) (y : w.A.M.F) (b : ℕ), rel x a → rel y b → rel (box x y) (a + b) := by
    intro x a y b hx hy
    obtain ⟨hx0, hx1⟩ := hx
    obtain ⟨hy0, hy1⟩ := hy
    refine ⟨fun hab => ?_, fun h1 hN => ?_⟩
    · rw [hx0 (by omega), hy0 (by omega), w305512]
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      rw [hx0 rfl, w305512]
      simpa using hy1 (by omega) (by omega)
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb
      rw [hy0 rfl, w360789]
      simpa using hx1 ha (by omega)
    have hxa := hx1 ha (by omega)
    have hyb := hy1 hb (by omega)
    have w350689 : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have w091931 : (a : ℝ) + b ≤ N := by exact_mod_cast hN
    have w595136 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have hra := hinv ((a : ℝ) - 1) (by linarith)
    have w877478 := hinv ((b : ℝ) - 1) (by linarith)
    have w906192 : 0 ≤ ((a : ℝ) - 1) / S := div_nonneg (by linarith) hS0.le
    have w828066 : 0 ≤ ((b : ℝ) - 1) / S := div_nonneg (by linarith) hS0.le
    have w533920 : (a : ℝ) * sc.G + ((a : ℝ) - 1) / S ≤ S := by nlinarith
    have hRb : (b : ℝ) * sc.G + ((b : ℝ) - 1) / S ≤ S := by nlinarith
    have w674354 : (a : ℝ) * sc.G + ((a : ℝ) - 1) * K ≤ S := by nlinarith
    have w287275 : (b : ℝ) * sc.G + ((b : ℝ) - 1) * K ≤ S := by nlinarith
    have hA := w920300.w502244.w658928.w275606 (w := w) sc.ω hS w533920 hRb w674354 w287275 hΛ hxa hyb
    refine w883580.w178017.v090508.mono _ hA (le_of_eq ?_) ?_ (le_of_eq ?_)
    · push_cast; ring
    · have hsum : (a : ℝ) * sc.G + ((a : ℝ) - 1) / S + ((b : ℝ) * sc.G + ((b : ℝ) - 1) / S) + 1 ≤
          (N : ℝ) * (sc.G + 1) + 1 := by nlinarith
      have w854993 : 10 ^ 4 * ((a : ℝ) * sc.G + ((a : ℝ) - 1) / S + ((b : ℝ) * sc.G + ((b : ℝ) - 1) / S) + 1) *
          Real.log S ≤ K := le_trans (by gcongr) hK
      push_cast
      nlinarith
    · push_cast; ring
  have hrel := w134641 (r := rel) hbase w424931 (s := Finset.univ) (u := fun α => (ζ α).Y fun o => X o α)
    (c := fun _ => 1) (fun α _ => ⟨by simp, fun _ _ => by
      have := (hζ α).approx _ (w111153 α)
      simpa using this⟩)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hrel
  show w.v090508 (w381257 Finset.univ fun α => (ζ α).Y fun o => X o α) _ _ _
  rcases Nat.eq_zero_or_pos N with hN | hN
  · rw [hrel.1 hN]
    have hN' : (Fintype.card σ : ℝ) = 0 := by exact_mod_cast hN
    rw [hN']
    exact ⟨0, by simpa using IsRat.v665726 w.w727006, by simp⟩
  · have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hr := hinv ((N : ℝ) - 1) (by linarith)
    refine w883580.w178017.v090508.mono _ (hrel.2 hN le_rfl) ?_ ?_ ?_
    · show (N : ℝ) * sc.G + ((N : ℝ) - 1) / S ≤ N * (sc.G + 1)
      nlinarith
    · show (N : ℝ) * sc.G + ((N : ℝ) - 1) * K ≤ N * (sc.G + K)
      nlinarith
    · show (N : ℝ) * (1 / sc.T) + ((N : ℝ) - 1) / S ≤ N * ((1 / sc.T) + 1 / S)
      have : ((N : ℝ) - 1) / S ≤ N * (1 / S) := by
        rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) hS0.le
      linarith


end Aux

private theorem w590167 {sc : w816080} {M : ℝ} (w102513 : (10 : ℝ) ^ 9 ≤ sc.T) (w626430 : 10 ^ 6 * sc.T ^ 3 ≤ sc.G)
    (w743664 : sc.T ≤ sc.G) (w344452 : M ≤ sc.T ^ (1 / 1000 : ℝ)) (w463283 : M ≤ sc.T) :
    M * (1 / sc.T + 1 / sc.G ^ 3) + 6 * (1 / sc.G ^ 2) ≤ 4 * w648824.v670591 sc 5 := by
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) w102513
  have w404670 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos w857782
  obtain ⟨w116081, -⟩ := w834721 (M := M) (e := 0) w102513 w626430 w743664 w463283 le_rfl (by positivity)
  have w018434 : 1 / sc.T ≤ w648824.v670591 sc 5 := by
    unfold w648824.v670591
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w451415 : M * (1 / sc.T) ≤ w648824.v670591 sc 5 := by
    have h1 : M * (1 / sc.T) ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, ← one_div]
      exact mul_le_mul_of_nonneg_right w344452 (by positivity)
    have h2 : sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-1 : ℝ) = sc.T ^ ((1 / 1000 : ℝ) + -1) :=
      (Real.rpow_add w404670 _ _).symm
    have h3 : sc.T ^ ((1 / 1000 : ℝ) + -1) ≤ w648824.v670591 sc 5 := by
      unfold w648824.v670591
      exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
    linarith only [h1, h2, h3]
  have e : M * (1 / sc.T + 1 / sc.G ^ 3) + 6 * (1 / sc.G ^ 2) =
      M * (1 / sc.T) + (M * (0 + 1 / sc.G ^ 3) + 6 * (1 / sc.G ^ 2)) := by ring
  rw [e]
  linarith only [w451415, w116081, w018434]

set_option maxHeartbeats 800000 in
theorem w824610 : ∃ c : ℕ, ∀ {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U w683295 US zc : ℝ} {w272274 Q q₁ w397086 : ℕ} [NeZero w272274] [NeZero Q] [NeZero q₁]
    [NeZero w397086] {R₀ : ℕ},
    v037641 h η β r k₀ → w111917 c Θ w sc h η β r Φ k₀ z lo U w683295 US zc 0 0 0 0 0 →
    Real.log w272274 ≤ US → Real.log q₁ ≤ US → w841399 h * w288658 β r * sc.G ^ 2 + 2 ≤ R₀ →
    ∀ J : ∀ x : w386538 Φ β r, w.w514595 sc w272274 ((w772776 (β := β) h η k₀ x).w321324 h η),
    ∀ ζ : ∀ x : w386538 Φ β r, w551197 w sc q₁ ((w772776 (β := β) h η k₀ x).w321324 h η), (∀ x, w648824.w464626 (ζ x)) →
    ∀ i : Fin 3,
      w790130 (w803705 (β := β) (some (w592841 i)) Q (w889322.v361912 fun x => (J x).tow223076.tow889322))
              (R₀ / (Real.toNNReal (w841399 h * w288658 β r) : ℝ)) (4 * w648824.v670591 sc 5) ∧
        w790130 (w803705 (β := β) (some (w592841 i)) w397086 (w889322.v361912 fun x => (ζ x).tow889322))
          (R₀ / (Real.toNNReal (w841399 h * w288658 β r) : ℝ)) (4 * w648824.v670591 sc 5) := by
  refine ⟨4000, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U w683295 US zc w272274 Q q₁ w397086 _ _ _ _ R₀ hN hR w403622 hl₁ hR₁ J ζ hζ
  have hE := hR.env
  have w401770 : 0 < w288658 β r := by
    have := hN.w879364
    unfold w288658
    omega
  set t : ℝ≥0 := Real.toNNReal (w841399 h * w288658 β r) with w467053
  obtain ⟨w102513, w523725, w112154, w626430⟩ := w614177 hE.w350050.1 hE.w935568 hE.w919198
  obtain ⟨hu0, w109153, w070823, w391890⟩ := w054082 hE.w350050.1
  set u : ℝ := sc.T ^ (1 / 1000 : ℝ) with hu
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) w102513
  have w404670 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos w857782
  have w743664 := sc.w935568
  have w417284 : (1 : ℝ) ≤ sc.G := w857782.trans w743664
  have w736210 : (0 : ℝ) < sc.G := lt_of_lt_of_le one_pos w417284
  have w529805 : sc.T ≤ sc.G ^ 2 := w743664.trans (le_self_pow₀ w417284 (by norm_num))
  set M : ℝ := (Fintype.card (w386538 Φ β r) : ℝ) with w357003
  have w344452 : M ≤ u := hE.w219237
  have w463283 : M ≤ sc.T := w344452.trans w070823
  have w839736 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have w522455 : Real.log w272274 ≤ u := w403622.trans hR.w716809
  have w199363 : ∀ {L : ℝ}, L ≤ u → M * L ≤ u * u := fun hL =>
    (mul_le_mul_of_nonneg_left hL w839736).trans (mul_le_mul_of_nonneg_right w344452 hu0)
  have w726565 : u * u ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul w070823 w070823 hu0 w404670.le
  have w728137 : ∀ n : ℕ, Real.log (∏ _α : w386538 Φ β r, (n : ℝ)) = M * Real.log n := by
    intro n
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]
  have hβ := hN.w751549
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.w879364
  have w498171 : (r : ℝ) ≤ w021946 β r := by
    have h1 : 60 * (r : ℝ) / β ≤ w021946 β r := Nat.le_ceil _
    have h2 : (r : ℝ) ≤ 60 * r / β := by
      rw [le_div_iff₀ hβ]
      have := mul_le_mul_of_nonneg_left hN.w496059 hr0
      linarith only [this, hr0]
    linarith only [h1, h2]
  have w758833 : (20 : ℝ) ≤ Θ := by
    have h1 := hR.w146718
    have h2 : (20 : ℝ) ≤ 1 / β := by rw [le_div_iff₀ hβ]; linarith only [hN.w496059]
    linarith only [h1, h2]
  have w671688 : Θ ^ 2 ≤ sc.T := le_trans (pow_le_pow_right₀ (by linarith only [w758833]) (by norm_num)) hE.w412723
  have w887066 : (w288658 β r : ℝ) = w021946 β r + 2 * r := by simp [w288658]
  have w313956 : (w021946 β r : ℝ) + 2 * r ≤ sc.T := by
    have w076686 : (w021946 β r : ℝ) ≤ Θ := hR.w776342
    have h3 := mul_le_mul_of_nonneg_right w758833 (by linarith only [w758833] : (0 : ℝ) ≤ Θ)
    have e : Θ * Θ = Θ ^ 2 := by ring
    linarith only [w076686, h3, e, w671688, w498171, w758833]
  have w653026 : (1 : ℝ) ≤ w288658 β r := by rw [w887066]; linarith only [w498171, hr1]
  have w123418 : (w288658 β r : ℝ) ≤ sc.T := by rw [w887066]; exact w313956
  have w832663 : 0 < w841399 h * w288658 β r := by
    unfold w841399; have := hN.h_pos; positivity
  have ht : 0 < t := by rw [w467053]; exact Real.toNNReal_pos.mpr w832663
  have w733085 : (t : ℝ) = w841399 h * w288658 β r := Real.coe_toNNReal _ w832663.le
  have w415140 : sc.T ≤ (t : ℝ) := by
    rw [w733085]
    refine w112154.trans ?_
    unfold w841399
    have := hN.h_pos
    nlinarith only [w653026, this]
  have w018434 : 1 / sc.T ≤ w648824.v670591 sc 5 := by
    unfold w648824.v670591
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w307251 : sc.G ^ 2 ≤ R₀ / (t : ℝ) := by
    rw [le_div_iff₀ (by rw [w733085]; exact w832663), w733085]
    have e : sc.G ^ 2 * (w841399 h * w288658 β r) = w841399 h * w288658 β r * sc.G ^ 2 := by ring
    linarith only [e, hR₁]
  have htT : (1 / t : ℝ) ≤ w648824.v670591 sc 5 := (one_div_le_one_div_of_le w404670 w415140).trans w018434
  have w817782 : Real.log sc.G ≤ sc.G := (Real.log_le_sub_one_of_pos w736210).trans (by linarith only)
  have w378882 : sc.T / (1 / sc.G ^ 2) = sc.T * sc.G ^ 2 := by field_simp
  have w406982 : Real.log (sc.T / (1 / sc.G ^ 2)) ≤ 3 * sc.G := by
    rw [w378882]
    have h2 : sc.T * sc.G ^ 2 ≤ sc.G ^ 3 := by
      have := mul_le_mul_of_nonneg_right w743664 (sq_nonneg sc.G)
      have e : sc.G * sc.G ^ 2 = sc.G ^ 3 := by ring
      linarith only [this, e]
    calc Real.log (sc.T * sc.G ^ 2) ≤ Real.log (sc.G ^ 3) := Real.log_le_log (by positivity) h2
      _ = 3 * Real.log sc.G := by rw [Real.log_pow]; norm_num
      _ ≤ 3 * sc.G := by linarith only [w817782]
  have w262360 : 0 ≤ Real.log (sc.T / (1 / sc.G ^ 2)) := by
    apply Real.log_nonneg
    rw [w378882]
    exact one_le_mul_of_one_le_of_one_le w857782 (one_le_pow₀ w417284)
  obtain ⟨w169531, w546018, w956140, w479963, w549701⟩ := w830655 (T := sc.T) (G := sc.G) (M := M) (ρ := (w288658 β r : ℝ))
    (L := Real.log (sc.T / (1 / sc.G ^ 2))) w102513 w626430 w743664 w839736 w463283 w653026 w123418 w262360 w406982
  set K : ℝ := 10 ^ 4 * (M * (sc.G + 1) + 1) * Real.log (sc.G ^ 3) with hK
  obtain ⟨hK0, w343127, w285132⟩ := w168126 (T := sc.T) (G := sc.G) (M := M) (ρ := (w288658 β r : ℝ))
    w102513 w626430 w743664 w839736 w463283 w653026 w123418 hK
  have w441559 : sc.e ≤ (sc.T ^ 2)⁻¹ :=
    hE.w174030.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 (by norm_num)))
  obtain ⟨w116081, w092801⟩ := w834721 (M := M) w102513 w626430 w743664 w463283 sc.w126749.le w441559
  have hr : v477383.w142918 (sc.G ^ 20) (sc.G ^ 2) (1 / sc.G ^ 2) := by
    refine ⟨?_, ?_, ?_, ?_, le_rfl, ?_, ⟨sc.ω, ?_⟩⟩
    · linarith only [le_self_pow₀ w417284 (show 20 ≠ 0 by norm_num), w102513, w743664]
    · linarith only [le_self_pow₀ w417284 (show 2 ≠ 0 by norm_num), w102513, w743664]
    · exact pow_le_pow_right₀ w417284 (by norm_num)
    · rw [← pow_mul]; exact pow_le_pow_right₀ w417284 (by norm_num)
    · rw [div_le_one (by positivity)]; exact one_le_pow₀ w417284
    · rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ w417284 (by norm_num)) hE.w694232
  have hpi := w575884 (w := w) (sc := sc) J (S := sc.G ^ 3) (K := K)
    (by linarith only [le_self_pow₀ w417284 (show 3 ≠ 0 by norm_num), w102513, w743664])
    (by rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ w417284 (by norm_num)) hE.w694232) hK0 w546018 w343127 le_rfl
  have w206000 := w220135 (w := w) (sc := sc) ζ hζ (S := sc.G ^ 3) (K := K)
    (by linarith only [le_self_pow₀ w417284 (show 3 ≠ 0 by norm_num), w102513, w743664])
    (by rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ w417284 (by norm_num)) hE.w694232) hK0 w546018 w343127 le_rfl
  have w337467 : 0 ≤ w648824.v670591 sc 5 := Real.rpow_nonneg w404670.le _
  have w802240 := w590167 w102513 w626430 w743664 w344452 w463283
  intro i
  refine ⟨?_, ?_⟩
  · have hH : Real.log (∏ _α : w386538 Φ β r, (w272274 : ℝ)) ≤ sc.T ^ 2 := by
      rw [w728137]; exact (w199363 w522455).trans w726565
    have hl := w920300.v468098.w414654.w298626 hr (some (w592841 i)) Q (Y := w889322.v361912 fun x => (J x).tow223076.tow889322)
      (σ := sc.T) hN.w879364 w857782 w529805 hH (w123418.trans w529805) w169531 w956140 w285132 hpi
    exact w059306 (w920300.w502244.w325189 hl) (fun _ => rfl) (w479963.trans w307251)
      (by linarith only [w116081, w018434, w337467])
  · have hH : Real.log (∏ _α : w386538 Φ β r, (q₁ : ℝ)) ≤ sc.T ^ 2 := by
      rw [w728137]; exact (w199363 (hl₁.trans hR.w716809)).trans w726565
    have hl := w920300.v468098.w414654.w298626 hr (some (w592841 i)) w397086 (Y := w889322.v361912 fun x => (ζ x).tow889322)
      (σ := sc.T) hN.w879364 w857782 w529805 hH (w123418.trans w529805) w169531 w956140 w285132 w206000
    exact w059306 (w920300.w502244.w325189 hl) (fun _ => rfl) (w479963.trans w307251) w802240

end w920300.w616383
