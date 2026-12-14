module

public import P.M74735
public import P.M25581

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.v645675
open w903466

variable {A : v746865} {d : v622112 A} {C : ℝ} {n C₀ : ℕ}

theorem v106699 {l : ℝ} (hl : 2 ≤ l) (a b : ℕ) : l ^ a + l ^ b ≤ l ^ (a + b + 1) := by
  have ha : l ^ a ≤ l ^ (a + b) := pow_le_pow_right₀ (by linarith) (by omega)
  have hb : l ^ b ≤ l ^ (a + b) := pow_le_pow_right₀ (by linarith) (by omega)
  have h0 : 0 ≤ l ^ (a + b) := by positivity
  rw [pow_succ]
  nlinarith

theorem w151611 {k : ℕ} {f : Fin k → ℝ} {c : ℝ} (h : ∀ v, f v ≤ c) : ∑ v, f v ≤ k * c :=
  calc ∑ v, f v ≤ ∑ _v : Fin k, c := Finset.sum_le_sum fun v _ => h v
    _ = k * c := by simp

theorem w289122 (P : Nat.Primes) (y : A.M.F) (a : (A.res P).M.F) :
    dist (A.w420401 P y.w219048) a ≤ |y.v463997| + dist (A.w420401 P y) a := by
  have hc : dist (A.w420401 P y.w219048) (A.w420401 P y) ≤ |y.v463997| := by
    calc _ ≤ dist y.w219048 y := w586893 P _ _
      _ = |y.v463997| := w979750 (w280452 A) y
  linarith [dist_triangle (A.w420401 P y.w219048) (A.w420401 P y) a]

theorem w471876 {P : Nat.Primes} {lam η : ℝ} (S : w379801 (p := P) (A.res P) n lam η)
    (y : A.M.F) (x : S.W.M.F) : |w225675 y - w225675 x| ≤ dist (A.w420401 P y) (S.v133105 x) := by
  rw [← (w194888 P y).2, ← (S.w839020 x).2]
  exact w324380 _ _

theorem w976932 (hA : w339979 d C) {k R Q : ℕ} {z : Fin k → A.M.F} (hf hz) (hQ : 1 ≤ Q)
    (hm : ∀ v, |(z v).v463997| ≤ 2) :
    let h := (w220366 z R hf hz).v892529 (v385319 (Q, 1))
    |h.v463997| ≤ 2 * k ∧ IsRat d h.w219048 (k * R + 2 * k) (d.D h) := by
  intro h
  have off := w892685 (w220366 z R hf hz) (fun _ => rfl) hQ
  have hh : h = (w220366 z R hf hz).v565840.v892529 (v385319 (Q, 1)) := (w904492.v999155.w775319 _ off).symm
  have w850081 : |h.v463997| ≤ 2 * k := by
    rw [hh, w904492.v999155.w818702 _ off.1]
    calc |∑ v, (z v).v463997| ≤ ∑ v, |(z v).v463997| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ k * 2 := w151611 hm
      _ = 2 * k := mul_comm _ _
  have hR : w032032 h (k * R) := by
    have := (w438137.2 (w904492.v999155.w093978 (w220366 z R hf hz).tov999155 off.1)).2
    rw [← hh] at this
    have e : (((w220366 z R hf hz).tov999155.w492462 : ℕ) : ℝ) = k * R := by
      simp [w904492.v999155.w492462, w220366, w480057]
    rwa [e] at this
  refine ⟨w850081, IsRat.mono (IsRat.w219048 hA (v746865.w893040 _ hf _) hR) ?_ le_rfl⟩
  linarith

theorem w949222 (hn : 0 < n) (κ : ℕ) : ∀ᶠ s : Sc in v620471, √(v489123 s.v066965) / (16 * √n * √s.t) ≤ 1 / 16 ∧
    12 * s.t ^ κ ≤ lo s.v066965 s.lam * (√(v489123 s.v066965) / (16 * √n * √s.t)) ∧ s.v066965 ≤ 1 / √s.t := by
  filter_upwards [w484879, w580555, w889128, w861565 (768 * (n : ℝ)) (κ + 2)] with s hw hp hW hl
  have w846707 : 0 < s.t := by linarith [hp.1]
  have hsn : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hsn' : √(n : ℝ) ≤ n := by nlinarith [Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) n)]
  have hst : 1 ≤ √s.t := Real.one_le_sqrt.mpr (by linarith [hp.1])
  have hst' : √s.t ≤ s.t := by nlinarith [Real.mul_self_sqrt w846707.le]
  have hti : s.t⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hp.1
  refine ⟨by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [hw.2], ?_, ?_⟩
  · have hD : 16 * √(n : ℝ) * √s.t ≤ 16 * n * s.t := by gcongr
    calc 12 * s.t ^ κ ≤ s.lam / 2 * (s.t⁻¹ / 2 / (16 * n * s.t)) := by
          rw [show s.lam / 2 * (s.t⁻¹ / 2 / (16 * n * s.t)) = s.lam / (64 * n * s.t ^ 2) by
            field_simp; ring, le_div_iff₀ (by positivity)]
          linarith [show 12 * s.t ^ κ * (64 * n * s.t ^ 2) = 768 * n * s.t ^ (κ + 2) by ring]
      _ ≤ lo s.v066965 s.lam * (√(v489123 s.v066965) / (16 * √(n : ℝ) * √s.t)) := by
          gcongr
          all_goals first | exact hW.w406919 | exact hw.1 | linarith [hW.w406919]
  · calc s.v066965 = s.t⁻¹ ^ 2 := rfl
      _ ≤ s.t⁻¹ := by nlinarith [inv_nonneg.2 w846707.le]
      _ ≤ 1 / √s.t := by rw [← one_div]; exact one_div_le_one_div_of_le (by positivity) hst'

structure v232698 (d : v622112 A) {s : Sc} (𝒮 : w889322 A n C₀ s) (j k : ℕ) (α ε₁ ε₂ D₁ D₂ : ℝ) where
  X : w131897 → ℤ
  Y : w131897 → ℤ
  w015129 : Loc X
  w442218 : Loc Y
  y₁ : A.M.F
  y₂ : A.M.F
  w211068 : IsRat d y₁ (s.t + 1) D₁
  w402857 : IsRat d y₂ (s.t + 1) D₂
  w135209 : w076961 𝒮 ε₁ ε₁ y₁ (fun p => (𝒮 p).T.w950745 j α) X
  lift₂ : w076961 𝒮 ε₂ ε₂ y₂ (fun p => (𝒮 p).T.G j) Y
  g : Fin k → w328301
  E₁ : ∀ p : w353565 C₀ s.J, w131897 → ZMod ((p.1 : ℕ) ^ n)
  E₂ : ∀ p : w353565 C₀ s.J, w131897 → ZMod ((p.1 : ℕ) ^ n)
  w405995 : ∀ p, w369767 (v908891 (E₁ p) (E₂ p))
  hat : ∀ p v, w648824 s (v642264 (E₁ p) (E₂ p) (v272779 k v)) (w205776 (g v) X) ∧ w648824 s (E₂ p) (w205776 (g v) Y)

abbrev v232698.x {s : Sc} {𝒮 : w889322 A n C₀ s} {j k α ε₁ ε₂ D₁ D₂} (U : v232698 d 𝒮 j k α ε₁ ε₂ D₁ D₂)
    (p : w353565 C₀ s.J) (v : Fin k) : (𝒮 p).W.M.F :=
  w501155 (𝒮 p).T j α (v642264 (U.E₁ p) (U.E₂ p) (v272779 k v)) (U.E₂ p)

private theorem w601872 (g : w328301) {z : A.M.F} {R : ℕ} (h : w904492.w327685 z R) :
    w904492.w327685 (g • z) R := by
  refine ⟨fun a => congrArg ((A.act.hom g).app Unit) (h.1 a), ?_, ?_⟩
  · change (A.act.hom g).app Unit (z.step _) = ⊤
    rw [h.2.1]
    exact map_top _
  · change (A.act.hom g).app Unit (z.step _) = ⊥
    rw [h.2.2]
    exact map_bot _

private theorem w498954 : ∀ᶠ s : Sc in v620471, 1 ≤ lo s.v066965 s.lam ∧ lo s.v066965 s.lam ≤ s.lam := by
  filter_upwards [w889128, w580555] with s hw hp
  exact ⟨by linarith [hw.w406919, hp.1, hp.2.1], hw.lo_le⟩

variable (hA : w339979 d C) (h₀ : 10 ≤ C₀)
include hA h₀

theorem w759759 : ∃ C' : ℕ, ∀ᶠ s : Sc in v620471, ∀ (𝒮 : w889322 A n C₀ s) (j k : ℕ)
    (α ε₁ ε₂ D₁ D₂ : ℝ) (U : v232698 d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → α ∈ Set.Icc (0 : ℝ) 1 →
    D₁ ≤ s.J ^ 3 → D₂ ≤ s.J ^ 3 → ∃ (z : Fin k → A.M.F) (R : ℕ), (∀ v, A.w152852 (z v)) ∧
      (∀ v, w904492.w327685 (z v) R) ∧ (R : ℝ) ≤ s.lam ^ 2 ∧
      (∀ v, |(z v).v463997| ≤ 2) ∧ ∑ v, d.D (z v) ≤ k * (lo s.v066965 s.lam * (D₁ + D₂ + s.lam ^ C')) ∧
      w953472 (ε₁ + ε₂ + s.w109547 1) fun p => ∀ v,
        dist (A.w420401 p.1 (z v)) ((𝒮 p).v133105 (U.x p v)) ≤ lo s.v066965 s.lam * (ε₁ + ε₂) + 3 := by
  obtain ⟨C', hC'⟩ := w907836 hA h₀
  refine ⟨C', ?_⟩
  filter_upwards [hC', w498954] with s hs w888618
  have hlo : 0 ≤ lo s.v066965 s.lam := by linarith [w888618.1]
  intro 𝒮 j k α ε₁ ε₂ D₁ D₂ U hj hα w731726 w027689
  obtain ⟨z, R, hf, hz, hR, hm, hD, good⟩ := hs U.y₁ U.y₂ D₁ D₂ U.w211068 U.w402857 w731726 w027689
  refine ⟨fun v => U.g v • z, R, fun v => hf.v481252 _, fun v => w601872 _ hz, hR,
    fun v => by rw [(w099116 _ _).2]; exact hm, w151611 fun v => (d.w316874 _ hf).trans_le hD, ?_⟩
  refine ((U.w135209.v873474 U.lift₂).v873474 good).mono le_rfl ?_
  rintro p ⟨⟨h₁, h₂⟩, h₃⟩ v
  beta_reduce
  rw [w484024]
  refine w012465 (𝒮 p) hj hα U.w015129 U.w442218 (fun E E' hE w745764 => ?_) (U.g v) (U.hat p v).1
    (U.hat p v).2
  rw [w501155, w379801.w460046, w379801.w046540]
  refine (h₃ _ _).trans ?_
  gcongr
  exacts [h₁ E hE, h₂ E' w745764]

theorem w973904 (C₁ : ℝ) : ∃ C' : ℕ, ∀ᶠ s : Sc in v620471, ∀ (𝒮 : w889322 A n C₀ s) (j k Q : ℕ)
    (α ε₁ ε₂ D₁ D₂ : ℝ) (U : v232698 d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → 1 ≤ k → k ≤ s.lam → 1 ≤ Q →
    Real.log Q ≤ C₁ * s.J → α ∈ Set.Icc (0 : ℝ) 1 → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    ∃ (h : A.M.F) (a : Fin k → ℝ), IsRat d h (s.lam ^ 4)
        (k * lo s.v066965 s.lam * (D₁ + D₂ + s.lam ^ C') + Real.log Q * (w225675 h * (∑ v, a v - w225675 h))) ∧
      w953472 (ε₁ + ε₂ + 3 * s.w109547 1) fun p =>
        (∀ v, k * |a v - w225675 (U.x p v)| ≤ k * (lo s.v066965 s.lam * (ε₁ + ε₂) + 6)) ∧
        dist (A.w420401 p.1 h) ((𝒮 p).v133105 (w512847 p.1 (v272779 k) (U.x p) Q)) ≤
          k * (lo s.v066965 s.lam * (ε₁ + ε₂) + 6) := by
  obtain ⟨C₂, hC₂⟩ := w759759 hA h₀
  obtain ⟨C₃, w512983⟩ := w822944 hA 2
  refine ⟨C₂ + C₃ + 1, ?_⟩
  filter_upwards [hC₂, w512983, w463521 hA h₀ C₁, w498954, w580555, w687751 1 2, w687751 1 (C₂ + 2)]
    with s hL hH hF hlo hp hJ2 hJC
  intro 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj hk w794563 hQ w119461 hα w731726 w027689
  obtain ⟨w342257, w326185, w308795⟩ := hp
  have w667311 : 2 ≤ s.lam := by linarith
  have w513829 : 2 ≤ s.J := by linarith
  have w846345 : s.J ^ 2 / 2 ≤ s.J ^ 3 := by
    nlinarith [pow_le_pow_right₀ (show (1 : ℝ) ≤ s.J by linarith) (show 2 ≤ 3 by norm_num)]
  obtain ⟨z, R, hf, hz, hR, hm, hD, good⟩ :=
    hL 𝒮 j k α ε₁ ε₂ D₁ D₂ U hj hα (w731726.trans w846345) (w027689.trans w846345)
  have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have w471911 : (k : ℝ) ≤ s.lam ^ 2 := w794563.trans (by nlinarith)
  obtain ⟨w850081, w775088⟩ := w976932 hA hf hz hQ hm
  have w837062 : d.D ((w220366 z R hf hz).v892529 (v385319 (Q, 1))) ≤ ∑ v, d.D (z v) + Real.log Q *
      (w225675 ((w220366 z R hf hz).v892529 (v385319 (Q, 1))).w219048 * (∑ v, w225675 (z v).w219048 -
        w225675 ((w220366 z R hf hz).v892529 (v385319 (Q, 1))).w219048)) + s.lam ^ C₃ :=
    hH _ R Q hQ (fun _ => rfl) (fun _ => rfl) rfl w471911 hR
  have w881833 : ∑ v, d.D (z v) ≤ s.J ^ 4 := by
    have hY : 0 ≤ s.J ^ 2 + s.lam ^ C₂ := by positivity
    have hX : lo s.v066965 s.lam * (D₁ + D₂ + s.lam ^ C₂) ≤ s.lam * (s.J ^ 2 + s.lam ^ C₂) := by
      calc _ ≤ lo s.v066965 s.lam * (s.J ^ 2 + s.lam ^ C₂) := by gcongr; linarith [hlo.1]; linarith
        _ ≤ _ := by gcongr; exact hlo.2
    have w747348 : s.J ≤ s.J ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    have w583709 : 2 * s.J ^ 3 ≤ s.J ^ 4 := by
      rw [pow_succ]; nlinarith [pow_nonneg (show (0 : ℝ) ≤ s.J by linarith) 3]
    have w462446 : s.lam ^ 2 * s.J ^ 2 ≤ s.J * s.J ^ 2 := by gcongr; linarith
    calc ∑ v, d.D (z v) ≤ k * (lo s.v066965 s.lam * (D₁ + D₂ + s.lam ^ C₂)) := hD
      _ ≤ k * (s.lam * (s.J ^ 2 + s.lam ^ C₂)) := by gcongr
      _ ≤ s.lam * (s.lam * (s.J ^ 2 + s.lam ^ C₂)) := by gcongr
      _ = s.lam ^ 2 * s.J ^ 2 + s.lam ^ (C₂ + 2) := by ring
      _ ≤ s.J ^ 4 := by nlinarith
  refine ⟨((w220366 z R hf hz).v892529 (v385319 (Q, 1))).w219048, fun v => w225675 (z v).w219048, w775088.mono ?_ ?_, ?_⟩
  · have w087246 : (k : ℝ) * R ≤ s.lam * s.lam ^ 2 := by gcongr
    have w105579 : 2 * s.lam ≤ s.lam ^ 3 := by rw [pow_succ]; nlinarith
    have w358612 : 2 * s.lam ^ 3 ≤ s.lam ^ 4 := by
      rw [pow_succ]; nlinarith [pow_nonneg (show (0 :     ℝ) ≤ s.lam by linarith) 3]
    have w862949 : s.lam * s.lam ^ 2 = s.lam ^ 3 := by ring
    linarith
  · have key : k * lo s.v066965 s.lam * s.lam ^ C₂ + s.lam ^ C₃ ≤
        k * lo s.v066965 s.lam * s.lam ^ (C₂ + C₃ + 1) := by
      have h1 := v106699 w667311 C₂ C₃
      have h2 : 1 ≤ k * lo s.v066965 s.lam := by nlinarith [hlo.1]
      have h3 : 0 ≤ s.lam ^ C₃ := by positivity
      nlinarith
    nlinarith [w837062, hD, key]
  · refine (good.v873474 (hF 𝒮 z R Q hf hz hQ w794563 hR w119461 w881833)).mono (by linarith) ?_
    rintro p ⟨hg, hr⟩
    have w532320 : (0 : ℝ) ≤ k := by linarith
    refine ⟨fun v => ?_, ?_⟩
    · have e1 := (w471876 (𝒮 p) (z v).w219048 (U.x p v)).trans (w289122 p.1 _ _)
      exact mul_le_mul_of_nonneg_left (by linarith [hg v, hm v]) w532320
    · have e1 := w289122 p.1 ((w220366 z R hf hz).v892529 (v385319 (Q, 1)))
        ((𝒮 p).v133105 (w512847 p.1 (v272779 k) (U.x p) Q))
      have e2 := hr (U.x p)
      have w694113 := w151611 hg
      have w033666 : (k : ℝ) * (lo s.v066965 s.lam * (ε₁ + ε₂) + 6) =
        k * (lo s.v066965 s.lam * (ε₁ + ε₂) + 3) + 3 * k := by ring
      linarith

theorem w841226 (C₁ : ℝ) (κ : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in v620471, ∀ (𝒮 : w889322 A n C₀ s) (j k Q : ℕ)
    (α ε₁ ε₂ D₁ D₂ : ℝ) (U : v232698 d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → 5 ≤ k → k ≤ 2 * s.t ^ κ → 1 ≤ Q →
    Real.log Q ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 → k * (ε₁ + ε₂) ≤ √(v489123 s.v066965) / (16 * √n * √s.t) →
    D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    ∃ w, IsRat d w (s.lam ^ 4) (D₁ + D₂ + s.v739766 * Real.log Q + s.lam ^ C') ∧
      w953472 (ε₁ + ε₂ + 3 * s.w109547 1) fun p => dist (A.w420401 p.1 w) ((𝒮 p).v133105
        ((𝒮 p).T.w950745 j (α - 1 / k) (v642264 (U.E₁ p) (U.E₂ p) Q) ⊞₂ (𝒮 p).T.w950745 j (1 / k) (U.E₂ p))) ≤
        ε₁ + ε₂ + 12 * s.w109547 1 + 2 * s.v066965 * √(v489123 s.v066965) / k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, .of_forall fun _ _ _ _ _ _ _ _ _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  obtain ⟨C₂, hC₂⟩ := w973904 hA h₀ C₁
  refine ⟨C₂, ?_⟩
  filter_upwards [hC₂, w889128, w580555, w861565 2 κ, w194841 8, w949222 hn κ, w759494 h₀]
    with s hC hw hp hκ w754594 hb w683593
  intro 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj hk w053627 hQ w119461 hα hα' hε w731726 w027689
  obtain ⟨w342257, w326185, w308795⟩ := hp
  obtain ⟨hb1, hb2, w924906⟩ := hb
  have w810295 : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have w794563 : (k : ℝ) ≤ s.lam := by linarith
  have hlo := hw.w406919
  have w971163 : 0 < lo s.v066965 s.lam := by linarith
  obtain ⟨h, a, w775088, w892596⟩ :=
    hC 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj (by omega) w794563 hQ w119461 ⟨by linarith, hα'⟩ w731726 w027689
  set u := √(v489123 s.v066965) / (16 * √(n : ℝ) * √s.t) with hu
  have w316566 : ε₁ + ε₂ ≤ 1 / 16 := by rcases le_or_gt (ε₁ + ε₂) 0 with h0 | h0 <;> nlinarith
  have hβ : (k : ℝ) * (lo s.v066965 s.lam * (ε₁ + ε₂) + 6) ≤
      lo s.v066965 s.lam * √(v489123 s.v066965) / (8 * √(n : ℝ) * √s.t) := by
    have e1 : (k : ℝ) * (lo s.v066965 s.lam * (ε₁ + ε₂)) ≤ lo s.v066965 s.lam * u := by
      rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hε w971163.le
    have e2 : lo s.v066965 s.lam * √(v489123 s.v066965) / (8 * √(n : ℝ) * √s.t) = 2 * (lo s.v066965 s.lam * u) := by
      rw [hu]; field_simp; ring
    rw [e2]; nlinarith
  have hkp : ∀ p : w353565 C₀ s.J, k ≤ ((p.1 : ℕ)) := fun p => by
    exact_mod_cast (show (k : ℝ) ≤ ((p.1 : ℕ) : ℝ) by
      linarith [le_self_pow₀ (show 1 ≤ s.J by linarith) (show C₀ ≠ 0 by omega), p.2.1])
  have hti : s.w109547 1 = s.lam⁻¹ := by simp [Sc.w109547]
  have w531659 : ε₁ + ε₂ + 3 * s.w109547 1 < 1 := by
    rw [hti]
    have : s.lam⁻¹ ≤ 1 / 8 := by rw [one_div]; exact inv_anti₀ (by norm_num) w754594
    linarith
  obtain ⟨p₀, ha₀, hd₀⟩ := w892596.w284972 w531659 w683593
  have hH : w225675 h * (∑ v, a v - w225675 h) ≤ (1 + 3 / √s.t) * (k * lo s.v066965 s.lam ^ 2 * v489123 s.v066965) :=
    w682598 (hw := hw) (hl := by linarith) (hj := hj) (hk := hk) (hkp := hkp p₀) (hα := hα)
      (hα' := hα') (hE := U.w405995 p₀) (Q := (Q : ℤ)) (𝒮 p₀).T (by linarith) w924906 hβ ha₀
      ((w471876 (𝒮 p₀) h _).trans hd₀)
  set c : ℝ≥0 := ((k : ℝ≥0) * w170394 s.v066965 s.lam)⁻¹ with hc
  have w652731 : (c : ℝ) = ((k : ℝ) * lo s.v066965 s.lam)⁻¹ := by
    simp [hc, w170394, Real.coe_toNNReal _ w971163.le]
  have w667721 : 0 < (k : ℝ) * lo s.v066965 s.lam := by positivity
  refine ⟨c • h, (w775088.smul hA c).mono ?_ ?_, w892596.mono le_rfl fun p hp => ?_⟩
  · rw [w652731]
    have : ((k : ℝ) * lo s.v066965 s.lam)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    have : 0 ≤ s.lam ^ 4 := by positivity
    nlinarith
  · rw [w652731, mul_add, ← mul_assoc, inv_mul_cancel₀ w667721.ne', one_mul]
    have w463900 : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ)
    have : ((k : ℝ) * lo s.v066965 s.lam)⁻¹ * (Real.log Q * (w225675 h * (∑ v, a v - w225675 h))) ≤
        s.v739766 * Real.log Q := by
      rw [mul_left_comm, mul_comm s.v739766]
      refine mul_le_mul_of_nonneg_left ?_ w463900
      rw [inv_mul_le_iff₀ w667721, Sc.v739766]
      calc _ ≤ (1 + 3 / √s.t) * (k * lo s.v066965 s.lam ^ 2 * v489123 s.v066965) := hH
        _ = _ := by ring
    linarith
  · rw [v746865.w817772]
    have hd : dist (A.w420401 p.1 h) ((𝒮 p).v133105 (w512847 p.1 (v272779 k) (U.x p) Q)) ≤
        k * lo s.v066965 s.lam * (ε₁ + ε₂ + 6 / lo s.v066965 s.lam) := by
      refine hp.2.trans (le_of_eq ?_)
      field_simp
    have := w781696 (𝒮 p) (hw := hw) (hl := by linarith) (hj := hj) (hk := hk) (hkp := hkp p)
      (hα := hα) (hα' := hα') (hE := U.w405995 p) (Q := (Q : ℤ)) hd
    refine this.trans ?_
    have : 6 / lo s.v066965 s.lam ≤ 12 * s.w109547 1 := by
      rw [hti, div_le_iff₀ w971163]
      have : 0 < s.lam := by linarith
      field_simp
      linarith
    linarith

end w357961.w080701.v645675
