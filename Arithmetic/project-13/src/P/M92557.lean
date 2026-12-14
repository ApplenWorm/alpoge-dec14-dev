import P.M54950

section

open Filter
open scoped NNReal
noncomputable section
namespace w439130.E.w969710
open w357961 w357961.w080701 w357961.w560388 w903466
open w439130.w181769 (v080436 v594492 w485201)
open w439130.E.w999802 (w875686 v732368 w302649 v559251)

namespace w272270

variable [K : v080436] {A : v746865} {d : v622112 A} {C : ℝ} {n : ℕ} {s : Sc} [w181769.w488775 (n : ℝ)]
  [w181769.w488775 ((10 : ℕ) : ℝ)] [w181769.w488775 C]

theorem v493944 (num : w999802.w826989) (zero : w999802.w189056) (succ : w999802.w893764)
    (small : w999802.w625417) (𝒮 : w439130.w181769.w889322 A n 10 s) (hA : d.w339979 C)
    (adm : v732368 n 6 s)
    (w042600 : ∀ p, w875686 (𝒮 p)) {j : ℕ} (hj : j ≤ n) (V : w131897 → ℤ) (hV : w323743 s n 10 V)
    (sz : ∀ ω, |(V ω : ℝ)| ≤ s.v115716 n 10 (ex n j)) :
    ∃ y, IsRat d y (v594492 s + 1) (s.lam ^ 256) ∧
        w439130.w181769.w076961 𝒮 (w485201 s 6) (w485201 s 6) y (fun p => (𝒮 p).T.G j) V := by
  have pos := w439130.w181769.w412563.1 w439130.w181769.w580555 s adm.ok
  have e : ((s.w900349 : ℝ≥0) : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith [pos.1, pos.2.1])
  have low : ∀ p, ∃ (D : v873289 (𝒮 p).W) (L : w057328 D (w439130.w181769.v066965 s) s.w900349), ∀ j, (𝒮 p).T.G j =
      (L.G j).up n :=
    fun p => by rw [e]; exact w042600 p
  choose D L link using low
  let T : w302649 6 𝒮 := ⟨D, L, fun p => (w481693 (num adm p).2.2.1).some, link⟩
  have all : ∀ k j, k ≤ j → j ≤ n → v559251 d T k j := fun k => by
    induction k with
    | zero => exact fun j _ hj => zero T hA adm j hj
    | succ k ih =>
      rintro (_ | j) hk hj
      · omega
      · exact succ T hA adm k j (by omega) hj (ih _ (by omega) hj) (ih _ (by omega) (by omega))
  exact small T hA adm j hj (all j j le_rfl hj) V hV sz

end w272270

theorem w354107 : w272270 := by
  intro num zero succ small K A d C n s _ _ _ 𝒮 hA adm w042600 j hj z hz hz'
  have facts := w439130.w181769.w412563.1 ((w439130.w181769.v412612 (n := n) hA (le_refl 10)).and
    ((w439130.w181769.w904956 n (C₀ := 10) (by omega)).and
        ((w439130.w181769.w537993 n (C₀ := 10) (by omega)).and
    ((w439130.w181769.w639933 1 6 (w439130.w181769.w056155 (by norm_num))
        (by have := adm.exponent; omega)).and
    (w439130.w181769.w705811.and (w439130.w181769.w163605 1 (w439130.w181769.w056155 (by norm_num))))))))
        s adm.ok
  obtain ⟨w592256, w104601, ⟨hΔ, -, hbase⟩, hti, ⟨pos, -⟩, w513829⟩ := facts
  have hL := w355114 (J := s.J) (z := z) (by linarith) (by linarith) 0
  have one : (1 : ℝ) ≤ s.v929462 n 10 := le_trans (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith [one_le_pow₀ (n := 10) w513829])) (one_le_pow₀ w513829)) hbase
  have size : Real.exp z ≤ s.v115716 n 10 (ex n j) :=
    calc Real.exp z ≤ Real.exp ((30 : ℕ) * s.w637976 n 10) := Real.exp_le_exp.2 (by exact_mod_cast hz')
      _ = (s.v929462 n 10 : ℝ) ^ 30 := by rw [Real.exp_nat_mul, Sc.w637976, Real.exp_log (by linarith)]
      _ ≤ (s.v929462 n 10 : ℝ) ^ ex n j := pow_le_pow_right₀ one (by unfold ex; omega)
      _ ≤ _ := by exact_mod_cast Nat.le_add_right _ 2
  obtain ⟨y, hy, hl⟩ := w272270.v493944 num zero succ small 𝒮 hA adm w042600 hj _ (w104601 z _ hz hL)
    fun ω => (w592819 (by linarith) 0 ω).trans size
  exact w592256 𝒮 _ y _ z _ _ _ _ (fun p => ⟨((𝒮 p).T.w907751 j hj).eqv, (𝒮 p).T.w515524 j hj⟩) hz hL hy hl
    (by linarith [pos 6]) (by linarith)

end w439130.E.w969710

end

end

noncomputable section
namespace w439130.E.w969710
open w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 w485201 v739766)

private theorem w595755 {R x u e r : ℝ} (hx : 1 ≤ x) (hu : 0 ≤ u) (he : e ≤ u) (hr : r ≤ R - 1) :
    e + r * ((5 * x - 4) * u + 4 * u) ≤ (5 * (R * x) - 4) * u := by
  have h₁ : r * (5 * x * u) ≤ (R - 1) * (5 * x * u) :=
    mul_le_mul_of_nonneg_right hr (mul_nonneg (by linarith) hu)
  nlinarith [mul_nonneg (sub_nonneg.2 hx) hu]

private theorem v050269 {R x L r : ℝ} (hx : 1 ≤ x) (hL : 0 ≤ L) (hr : r ≤ R - 1) :
    L + r * ((2 * x - 1) * L + L) ≤ (2 * (R * x) - 1) * L := by
  have h₁ : r * (2 * x * L) ≤ (R - 1) * (2 * x * L) :=
    mul_le_mul_of_nonneg_right hr (mul_nonneg (by linarith) hL)
  nlinarith [mul_nonneg (sub_nonneg.2 hx) hL]

private theorem w162328 {J Δ : ℝ} (w513829 : 1 ≤ J) (hΔ : 1 ≤ 30 * Δ) :
    2 * J ≤ 30 * Δ * (5 / 3) ^ ⌊2 * Real.log J + 3⌋₊ := by
  have w463900 : 0 ≤ Real.log J := Real.log_nonneg w513829
  have hN : 2 * Real.log J + 2 ≤ ⌊2 * Real.log J + 3⌋₊ := by
    linarith [Nat.lt_floor_add_one (2 * Real.log J + 3)]
  have w755921 : Real.exp (1 / 2) ≤ 5 / 3 := by
    refine (sq_le_sq₀ (Real.exp_pos _).le (by norm_num)).1 ?_
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  have w462571 : (1 : ℝ) ≤ (5 / 3) ^ ⌊2 * Real.log J + 3⌋₊ := one_le_pow₀ (by norm_num)
  calc 2 * J ≤ Real.exp 1 * J := by gcongr; linarith [Real.exp_one_gt_d9]
    _ = Real.exp (Real.log J + 1) := by rw [Real.exp_add, Real.exp_log (by linarith)]; ring
    _ ≤ Real.exp (⌊2 * Real.log J + 3⌋₊ * (1 / 2)) := by gcongr; linarith
    _ ≤ (5 / 3) ^ ⌊2 * Real.log J + 3⌋₊ := by rw [Real.exp_nat_mul]; gcongr
    _ ≤ 30 * Δ * (5 / 3) ^ ⌊2 * Real.log J + 3⌋₊ := le_mul_of_one_le_left (by positivity) hΔ

private theorem w415417 [K : v080436] {n : ℕ} [w439130.w181769.w488775 (n : ℝ)]
    [w439130.w181769.w488775 ((10 : ℕ) : ℝ)]
    {s : Sc} (hs : v080436.v364617 s) : 16 ≤ v594492 s ∧ v594492 s ≤ s.lam ∧ 20 ≤ s.w637976 n 10 ∧ 0 ≤ v739766 s ∧
      v739766 s ≤ s.lam ∧ s.lam ^ 219 + v739766 s * (n * (s.w637976 n 10 + 1)) ≤ s.lam ^ 256 ∧
          (n : ℝ) ≤ s.lam ∧
      s.lam ^ 530 ≤ s.J := by
  have ht := w439130.w181769.w412563.1
      (w439130.w181769.w028810 16 (w439130.w181769.w056155 (by norm_num))) s hs
  obtain ⟨w342257, w326185, -⟩ := w439130.w181769.w412563.1 w439130.w181769.w580555 s hs
  obtain ⟨hΔ, w298515, -⟩ := w439130.w181769.w412563.1
      (w439130.w181769.w537993 n (C₀ := 10) (by norm_num)) s hs
  obtain ⟨σ₀, σ⟩ := w439130.w181769.w412563.1 w439130.w181769.w607795 s hs
  change 0 ≤ v739766 s at σ₀
  change v739766 s ≤ s.lam at σ
  have hn := w439130.w181769.w412563.1 (w439130.w181769.w861565 _ 1 (w439130.w181769.w015482 n 10)
    (w439130.w181769.v836415 (by intro _ _; omega))) s hs
  have hT := w439130.w181769.w989761 n
  have hl : 2 ≤ s.lam := by linarith
  have w766912 : (n : ℝ) * (s.w637976 n 10 + 1) ≤ s.lam := by
    refine le_trans ?_ hn
    push_cast at w298515 ⊢
    rw [pow_one]
    have h₀ : (0 : ℝ) ≤ n := n.cast_nonneg
    nlinarith [mul_le_mul_of_nonneg_left w298515 h₀]
  have h₂ : s.lam ^ 2 ≤ s.lam ^ 219 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h₃ : 2 * s.lam ^ 219 ≤ s.lam ^ 256 := by
    calc 2 * s.lam ^ 219 ≤ s.lam * s.lam ^ 219 := by gcongr
      _ = s.lam ^ 220 := by ring
      _ ≤ s.lam ^ 256 := pow_le_pow_right₀ (by linarith) (by norm_num)
  refine ⟨ht, w326185, hΔ, σ₀, σ, ?_, by linarith [hs.1], hs.w008682 K.w093699⟩
  have := mul_le_mul σ w766912 (by positivity) (by linarith)
  nlinarith [sq s.lam]

private theorem w160576 {J lam σ n i w h : ℝ} (hl : 2 ≤ lam) (w513829 : lam ^ 530 ≤ J)
    (hσ : σ ≤ lam) (hn : n ≤ lam) (hi₀ : 0 ≤ i) (hi : i ≤ n) (hw₀ : 0 ≤ w) (hw : w ≤ 2 * J)
    (hh : h ≤ lam ^ 257) : σ * i * w + h ≤ J ^ 2 / 2 := by
  have w605702 : 4 * lam ^ 258 ≤ J := by
    calc 4 * lam ^ 258 ≤ lam ^ 272 * lam ^ 258 := by
          gcongr
          calc (4 : ℝ) = 2 ^ 2 := by norm_num
            _ ≤ lam ^ 2 := by gcongr
            _ ≤ lam ^ 272 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ = lam ^ 530 := by ring
      _ ≤ J := w513829
  have h₁ : σ * i * w ≤ lam * lam * (2 * J) := by
    gcongr
    linarith
  have h₂ : 2 * lam ^ 2 ≤ lam ^ 258 := by
    calc 2 * lam ^ 2 ≤ lam ^ 256 * lam ^ 2 := by
          gcongr
          exact (show (2 : ℝ) ≤ lam ^ 1 by simpa using hl).trans
              (pow_le_pow_right₀ (by linarith) (by norm_num))
      _ = lam ^ 258 := by ring
  have h₃ : lam ^ 257 ≤ lam ^ 258 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h₄ : 0 ≤ lam ^ 258 := by positivity
  have hJ1 : 1 ≤ J := le_trans (by nlinarith) w605702
  nlinarith [mul_le_mul_of_nonneg_left w605702 (show 0 ≤ J by linarith)]

theorem w908942 : w817868 := by
  intro least w263080 K A d C n s _ _ _ 𝒮 hA adm hF hR
  have hs := adm.ok
  obtain ⟨ht, w326185, hΔ, σ₀, σ, hσ, hnl, w055339⟩ := w415417 (n := n) hs
  have wide : w386538 n s := ⟨adm.order, by have := adm.exponent; omega, hs⟩
  have hl : 2 ≤ s.lam := by linarith
  have w513829 : 1 ≤ s.J := le_trans (one_le_pow₀ (by linarith)) w055339
  set L := s.lam ^ 256 with hL
  have w706792 : 0 ≤ L := by positivity
  set R := 2 * Real.log s.J + 4
  have hR1 : 1 ≤ R := by linarith [Real.log_nonneg w513829]
  set N := ⌊2 * Real.log s.J + 3⌋₊
  have w751008 : (N : ℝ) ≤ R - 1 := by
    have := Nat.floor_le (show 0 ≤ 2 * Real.log s.J + 3 by linarith [Real.log_nonneg w513829])
    linarith
  set u := w349483 (v594492 s) with hu
  set v := √(v594492 s) with w573381
  have w085552 : 4 ≤ v := Real.le_sqrt_of_sq_le (by linarith)
  have w920957 : v * v = v594492 s := Real.mul_self_sqrt (by linarith)
  have w961853 : 0 < v := by linarith
  have w407711 : 0 ≤ u := by
    rw [hu, w349483, ← w573381]
    exact div_nonneg (pow_nonneg (inv_nonneg.2 (by linarith)) _) w961853.le
  have w708613 : w485201 s 5 = v * u := by
    rw [hu, w349483, w485201, ← w573381]
    field_simp
  have w459803 : 2 * w485201 s 6 ≤ u := by
    have w911673 : w485201 s 6 = w485201 s 5 * (v⁻¹ * v⁻¹) := by
      rw [w485201, w485201, ← w920957]
      ring
    have h5 : u = w485201 s 5 * v⁻¹ := by rw [w708613]; field_simp
    have hb : v⁻¹ ≤ 1 / 4 := by rw [← one_div]; gcongr
    have hb₀ : 0 ≤ v⁻¹ := by positivity
    have he₀ : 0 ≤ w485201 s 5 := by rw [w485201]; positivity
    rw [w911673, h5]
    nlinarith [mul_nonneg (mul_nonneg he₀ hb₀) (show 0 ≤ 1 - 2 * v⁻¹ by linarith)]
  have w252723 : 0 ≤ w485201 s 6 := by rw [w485201]; positivity
  have w462571 : ∀ i ≤ n, 5 * R ^ i * u ≤ w485201 s 5 := fun i hi => by
    rw [w708613]
    have h₁ : R ^ i ≤ R ^ n := pow_le_pow_right₀ hR1 hi
    have h₂ : 5 * R ^ n ≤ v := hR
    nlinarith [mul_le_mul_of_nonneg_right h₁ w407711]
  have w244452 : ∀ i ≤ n, 2 * R ^ i * L ≤ s.lam ^ 257 := fun i hi => by
    have h₁ : R ^ i ≤ R ^ n := pow_le_pow_right₀ hR1 hi
    have h₂ : 5 * R ^ n ≤ v := hR
    have h₃ : v ≤ v594492 s := by nlinarith
    have : 2 * R ^ i ≤ s.lam := by linarith
    calc 2 * R ^ i * L ≤ s.lam * L := by gcongr
      _ = s.lam ^ 257 := by rw [hL]; ring
  have w755921 : ∀ (i w h : ℝ), 0 ≤ i → i ≤ n → 0 ≤ w → w ≤ 2 * s.J → h ≤ s.lam ^ 257 →
      v739766 s * i * w + h ≤ s.J ^ 2 / 2 := fun i w h hi₀ hi hw₀ hw hh =>
    w160576 hl w055339 σ hnl hi₀ hi hw₀ hw hh
  have main : ∀ j ≤ n, ∀ z : ℝ, 10 * s.w637976 n 10 ≤ z → z ≤ 2 * s.J →
      w439130.w181769.w978549 d 𝒮 (fun p => (𝒮 p).T.G j) z ((5 * R ^ j - 4) * u)
          (v739766 s * j * z + (2 * R ^ j - 1) * L) := by
    intro j
    induction j with
    | zero =>
      intro _ z hz₁ hz₂
      have h0 := w439130.w181769.w412563.1
          (w439130.w181769.w441047 (n := n) hA le_rfl 2 6) s hs 𝒮 z hz₁ hz₂
      refine w439130.w181769.w603088 h0 (by simp; linarith) ?_
      simp only [pow_zero, Nat.cast_zero, mul_zero, zero_mul, zero_add]
      linarith [one_le_pow₀ (M₀ := ℝ) (n := 256) (by linarith : (1 : ℝ) ≤ s.lam)]
    | succ j ih =>
      intro hj z hz₁ hz₂
      have hx : 1 ≤ R ^ j := one_le_pow₀ hR1
      have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
      let P : ℕ → ℝ → ℝ → Prop := fun r _ w => w439130.w181769.w978549 d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) w
        (2 * w485201 s 6 + r * ((5 * R ^ j - 4) * u + 4 * u))
        (v739766 s * ((j : ℝ) + 1) * w + L + r * ((2 * R ^ j - 1) * L + L))
      have hE : ∀ r : ℕ, r ≤ N → 2 * w485201 s 6 + r * ((5 * R ^ j - 4) * u + 4 * u) ≤
          (5 * R ^ (j + 1) - 4) * u :=
        fun r hr => by
          rw [pow_succ, mul_comm _ R]
          exact w595755 hx w407711 (by linarith) ((Nat.cast_le.2 hr).trans w751008)
      have hH : ∀ r : ℕ, r ≤ N → L + r * ((2 * R ^ j - 1) * L + L) ≤ (2 * R ^ (j + 1) - 1) * L :=
        fun r hr => by
          rw [pow_succ, mul_comm _ R]
          exact v050269 hx w706792 ((Nat.cast_le.2 hr).trans w751008)
      have base : ∀ (r : ℕ) (w : ℝ), 10 * s.w637976 n 10 ≤ w → w ≤ 30 * s.w637976 n 10 → P r 1 w :=
          fun r w h₁ h₂ => by
        refine w439130.w181769.w603088 (least 𝒮 hA adm hF (j + 1) hj w (by linarith) h₂) ?_ ?_
        · have : 0 ≤ (r : ℝ) * ((5 * R ^ j - 4) * u + 4 * u) :=
            mul_nonneg r.cast_nonneg (by nlinarith)
          linarith
        · have : 0 ≤ (r : ℝ) * ((2 * R ^ j - 1) * L + L) := mul_nonneg r.cast_nonneg (by nlinarith)
          have : 0 ≤ v739766 s * ((j : ℝ) + 1) * w := mul_nonneg (by positivity) (by linarith)
          linarith
      have step : ∀ r < N, ∀ (α w : ℝ), 30 * s.w637976 n 10 ≤ w → w ≤ 2 * s.J → 1 - r * 0 ≤ α → α ≤ 1 →
          P r α (w / 2 + s.w637976 n 10) → P (r + 1) (α - 0) w := fun r hr α w h₁ h₂ _ _ H => by
        obtain ⟨-, q₁, q₂⟩ := v645675.w401774 (show 0 ≤ w by linarith)
        have hr' : (r : ℝ) ≤ R - 1 := (Nat.cast_le.2 hr.le).trans w751008
        have H₂ := ih (by omega) (w - Real.log (w288375 w)) (by linarith) (by linarith)
        have e₁ := hE r hr.le
        have d₁ := hH r hr.le
        have p₁ := w462571 (j + 1) hj
        have p₀ := w462571 j (by omega)
        have g₁ := w244452 (j + 1) hj
        have g₀ := w244452 j (by omega)
        have i₀ : (5 * R ^ j - 4) * u = 5 * R ^ j * u - 4 * u := by ring
        have i₁ : (5 * R ^ (j + 1) - 4) * u = 5 * R ^ (j + 1) * u - 4 * u := by ring
        have i₂ : (2 * R ^ j - 1) * L = 2 * R ^ j * L - L := by ring
        have i₃ : (2 * R ^ (j + 1) - 1) * L = 2 * R ^ (j + 1) * L - L := by ring
        have hε₂ : (5 * R ^ j - 4) * u ≤ w485201 s 5 := by linarith
        have w731726 : v739766 s * ((j : ℝ) + 1) * (w / 2 + s.w637976 n 10) + L + r *
            ((2 * R ^ j - 1) * L + L) ≤
            s.J ^ 2 / 2 := by
          have := w755921 ((j : ℝ) + 1) (w / 2 + s.w637976 n 10) (L + r * ((2 * R ^ j - 1) * L + L))
              (by positivity) hj'
            (by linarith) (by linarith) (by linarith)
          linarith
        have w027689 := w755921 j (w - Real.log (w288375 w)) ((2 * R ^ j - 1) * L) j.cast_nonneg (by linarith)
            (by linarith)
          (by linarith) (by linarith)
        have D := w263080 (j := j) 𝒮 w (2 * w485201 s 6 + r * ((5 * R ^ j - 4) * u + 4 * u))
            ((5 * R ^ j - 4) * u)
          (v739766 s * ((j : ℝ) + 1) * (w / 2 + s.w637976 n 10) + L + r * ((2 * R ^ j - 1) * L + L))
          (v739766 s * j * (w - Real.log (w288375 w)) + (2 * R ^ j - 1) * L) hA wide hF (by omega) h₁ h₂
          (by linarith) hε₂ w731726 w027689 H H₂
        refine w439130.w181769.w603088 D (le_of_eq (by push_cast; ring)) ?_
        have w890153 := mul_le_mul_of_nonneg_left (v645675.w673677 (Δ := s.w637976 n 10) j.cast_nonneg hj'
          (by linarith) q₁ q₂) σ₀
        push_cast
        linear_combination w890153 + hσ
      obtain ⟨α, -, -, HP⟩ := v645675.w282843 (P := P) (Z := 2 * s.J) (h := 0) (N := N)
          (by linarith) le_rfl
        base step N le_rfl z hz₁ hz₂ (hz₂.trans (w162328 w513829 (by linarith)))
      refine w439130.w181769.w603088 HP (hE N le_rfl) ?_
      push_cast
      linarith [hH N le_rfl]
  exact main

end w439130.E.w969710

end
