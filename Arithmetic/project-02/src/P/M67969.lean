import P.M39371
import P.M37035

noncomputable section

namespace w439130.w705092.Cone
open MvPolynomial NumberField Height Module Real w439130.V.w618655 w374723 v746865

private theorem w211533 {e e' : ℕ} {σ F : Type} [CommRing F] {t : σ → F} (h : e ≤ e')
    (ht : w536890 e t) : w536890 e' t := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := ht
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem w968506 {g g' : ℕ} {ι K : Type} [CommRing K] {y : ι → K} {x : K} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x :=
  w211533 h hx

private theorem w175912 {n : ℕ} {X : w523590 n} {E : Type} [Field E] {z : w267866 X.K E} {e e' : ℕ} (h : e ≤ e')
    (hz : X.w597018 z e') : X.w597018 z e :=
  fun f hf => hz f (w968506 h hf)

private theorem w930194 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b + b + 2 ≤ G b ∧ b * b ≤ G b := by
  have h1 : (b + 2) ^ 2 ≤ G b := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)
  constructor <;> nlinarith

private theorem w671822 {K F : Type} [Field K] [Field F] (z : w267866 K F) : z.val 1 = 1 := by
  unfold w267866.val
  split_ifs with h
  · exact z.φ.map_one
  · exact absurd z.A.one_mem h

private theorem w146851 {E : Type} [Field E] [NumberField E] (w : w877358 E) : w.norm 1 = 1 := by
  cases w <;> simp [w877358.norm]

private theorem w932937 (hP : w110534) {E : Type} [Field E] [NumberField E] (w : w877358 E)
    {a b : ℕ} (h : a ≤ b) : log (w.bound (v038148 a)) ≤ log (w.bound (v038148 b)) := by
  have hk : 0 < b.factorial / a.factorial := Nat.div_pos (Nat.factorial_le h) a.factorial_pos
  have he : v038148 b = v038148 a * ⟨_, hk⟩ := by
    apply PNat.eq
    simp only [PNat.mk_coe, v038148]
    exact (Nat.mul_div_cancel' (Nat.factorial_dvd_factorial h)).symm
  obtain ⟨h1, hm, -⟩ := (hP E).2.1 w (v038148 a) ⟨_, hk⟩
  obtain ⟨h2, -⟩ := (hP E).2.1 w ⟨_, hk⟩ 1
  rw [he, hm]
  apply Real.log_le_log (by linarith)
  nlinarith

theorem w497058 : w525346 := by
  intro hP w877461 G G' hL hV w982678 hF s n X E _ _ z hS hd hz ℓ hℓ hfr
  have hG := hL.1
  obtain ⟨d, y, T, hinj, hy0, hy1, hgen, hyT, w726112⟩ := (w877461 n X).2 s hS
  set w544493 := finrank ℚ E with w177687
  set s₀ := (s + 1) * G (2 * s + 2) with hs₀
  have hb := w930194 hG
  have w747348 : 2 * s + 2 ≤ G s := by have := hb s; omega
  have w583709 : G (2 * s + 2) ≤ G (G s) := hG.1 w747348
  have hAB : G s ≤ G (G s) := by have := hb (G s); omega
  have hBC : G (G s) ≤ G (G (G s)) := by have := hb (G (G s)); omega
  have w462446 : s₀ ≤ G (G (G s)) :=
    (Nat.mul_le_mul (show s + 1 ≤ G (G s) by omega) w583709).trans (hb (G (G s))).2
  have w810668 : s₀ + w544493 ≤ G (G (G (G s))) := by have := hb (G (G (G s))); omega
  have w623347 : G (s₀ + w544493) ≤ G (G (G (G (G s)))) := hG.1 w810668
  have w355749 : G (G (s₀ + w544493)) ≤ G^[6] s := hG.1 w623347
  have w055075 : w544493 + G (s₀ + w544493) ≤ G^[6] s := by
    change _ ≤ G (G (G (G (G (G s)))))
    have := hb s; have := hb (G (G (G s))); have := hb (G (G (G (G s)))); have := hb (G (G (G (G (G s))))); omega
  have w911673 : G^[6] s ≤ G' s :=
    (hG.1.monotone_iterate_of_le_map (by have := hb s; omega) (by norm_num : 6 ≤ 99)).trans (hL.2 s)
  have w331920 : G (s₀ + w544493) ≤ G^[6] s := by have := hb (G (G (G (G (G s))))); change _ ≤ G _; omega
  have w493100 : G (2 * s + 2) ≤ G^[6] s := by
    have := hb (G (G (G (G (G s))))); have := hb (G (G (G (G s)))); have := hb (G (G (G s)))
    change _ ≤ G _; omega
  have w914767 : 2 * s + 2 < G (2 * s + 2) := by have := hb (2 * s + 2); omega
  have hss : 2 * s + 2 ≤ s₀ := by
    have : G (2 * s + 2) ≤ s₀ := Nat.le_mul_of_pos_left _ (Nat.succ_pos s)
    omega
  have w922698 : X.w597018 z (G (s₀ + w544493)) := w175912 (w331920.trans w911673) hz
  have hz2 : X.w597018 z (G (G (s₀ + w544493))) := w175912 (w355749.trans w911673) hz
  have hz3 : X.w597018 z (G (2 * s + 2)) := w175912 (w493100.trans w911673) hz
  let x : Fin (d + 1) → X.K := fun b => y b.succ
  have hx0 : x 0 = 1 := by simp [x, ← hy1, Fin.succ_zero_eq_one]
  have w288221 : ∀ b, x b ≠ 0 := fun b h => Fin.succ_ne_zero b (hinj (h.trans hy0.symm))
  have w003738 : gen x = ⊤ := by
    rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    cases i using Fin.cases with
    | zero => rw [hy0]; exact zero_mem _
    | succ b => exact IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩
  have hτ : ∀ l, ∃ b, x b = X.τ l := by
    intro l
    have hT : T l ≠ 0 := by
      intro h
      apply hS.1.ne_zero l
      rw [← hyT]
      simp [h, hy0]
    exact ⟨(T l).pred hT, by simp [x, ← hyT]⟩
  have hxF : X.w889322 s₀ x := ⟨by have := w726112.1; omega, fun b => w968506 hss (w726112.2 b.succ)⟩
  have hn : n ≤ G (s₀ + w544493) := by have := hS.2.1; have := hb (s₀ + w544493); omega
  have w137697 := (hF s₀ n d X x hx0 w288221 w003738 hτ hxF E z w922698).resolve_left (hV _ n X E z hn hz2).1 ℓ hℓ
    (fun w => by
      obtain ⟨u, ⟨hu1, hu2⟩, hw⟩ := hfr w
      exact ⟨u, ⟨fun l => w968506 (by omega) (hu1 l), hu2⟩,
        hw.trans (by linarith [w932937 hP w (show s ≤ s₀ by omega)])⟩)
  obtain ⟨c, w968205, w863149, hc⟩ := w982678 (2 * s + 2) n X E z (by have := hS.2.1; omega) hz3
  have hx1 : (z.val ∘ x) ≠ 0 := fun h => by
    have := congrFun h 0
    simp [hx0, w671822] at this
  have w220495 : ∀ w : w877358 E, 0 ≤ log (⨆ i, w.norm ((z.val ∘ x) i)) ∧
      log (⨆ i, w.norm ((z.val ∘ x) i)) ≤ c w := by
    intro w
    have h1 : 1 ≤ ⨆ i, w.norm ((z.val ∘ x) i) := by
      have h0 : w.norm ((z.val ∘ x) 0) = 1 := by simp [hx0, w671822, w146851]
      exact h0 ▸ le_ciSup (f := fun i => w.norm ((z.val ∘ x) i)) (Set.finite_range _).bddAbove 0
    refine ⟨Real.log_nonneg h1, ?_⟩
    rw [Real.log_le_iff_le_exp (by linarith)]
    refine ciSup_le fun i => ?_
    rcases ((hP E).1 w ((z.val ∘ x) i) 0).2.2.1.eq_or_lt with h0 | hpos
    · rw [← h0]; exact (Real.exp_pos _).le
    · rw [← Real.log_le_iff_le_exp hpos]
      exact (hc w).2 _ (w726112.2 i.succ)
  have w226872 : logHeight (z.val ∘ x) ≤ ∑ᶠ w, c w := by
    rw [(hP E).2.2.2.2 (Fin (d + 1)) (z.val ∘ x) hx1]
    refine finsum_le_finsum (w968205.subset fun w hw => ?_) w968205 fun w => (w220495 w).2
    simp only [Function.mem_support] at hw ⊢
    intro w351557
    exact hw (le_antisymm (w351557 ▸ (w220495 w).2) (w220495 w).1)
  have w462086 : 0 ≤ ∑ᶠ w, c w := finsum_nonneg fun w => (hc w).1
  have w793207 : (0 : ℝ) < G (2 * s + 2) := by exact_mod_cast (Nat.zero_lt_of_lt w914767)
  have hdr : (w544493 : ℝ) ≤ s := by exact_mod_cast hd
  have w706330 : 0 ≤ (w544493 : ℝ) + X.v319926 z := by
    by_contra hneg
    have hneg := not_le.mp hneg
    have : (G (2 * s + 2) : ℝ) * (w544493 + X.v319926 z) < 0 := mul_neg_of_pos_of_neg w793207 hneg
    linarith
  have w242310 : ((s₀ : ℕ) : ℝ) = (s + 1) * G (2 * s + 2) := by simp [hs₀]
  have w036682 : 1 / ((s₀ : ℝ) + 1) * logHeight (z.val ∘ x) ≤ X.v319926 z / (s + 1) + w544493 := by
    have hpos : (0 : ℝ) < (s + 1) * G (2 * s + 2) := by positivity
    calc 1 / ((s₀ : ℝ) + 1) * logHeight (z.val ∘ x)
        ≤ 1 / ((s₀ : ℝ) + 1) * (G (2 * s + 2) * (w544493 + X.v319926 z)) := by
          apply mul_le_mul_of_nonneg_left (w226872.trans w863149) (by positivity)
      _ ≤ 1 / ((s + 1) * G (2 * s + 2)) * (G (2 * s + 2) * (w544493 + X.v319926 z)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [w242310]
          exact one_div_le_one_div_of_le hpos (by linarith)
      _ = (w544493 + X.v319926 z) / (s + 1) := by field_simp
      _ ≤ X.v319926 z / (s + 1) + w544493 := by
          rw [add_div, add_comm]
          have : (w544493 : ℝ) / (s + 1) ≤ w544493 :=
            div_le_self (Nat.cast_nonneg _) (by linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)])
          linarith
  have hconst : (w544493 : ℝ) + G (s₀ + w544493) ≤ G' s := by exact_mod_cast w055075.trans w911673
  linarith
