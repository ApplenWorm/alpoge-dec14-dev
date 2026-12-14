import P.M54950
import P.M46390
import P.M86183
import P.M13863
import P.M71891

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w969710
open w357961 w357961.w080701 w903466
open w357961.w080701.v645675 (v272779 w501155 w220366)
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)

namespace w601711

theorem w941356 (t : ℝ) : (v333875 t : ℝ) = 2 + (w124642 t : ℝ) / 2 := by
  simp [v333875]

theorem v728609 {t l : ℝ} (ht : 10 ^ 6 ≤ t) (hl : t ^ 20 ≤ l) : ((w124642 t + 2 : ℕ) : ℝ) ≤ l := by
  have h1 : (1 : ℝ) ≤ t := by linarith
  have hc : (w124642 t : ℝ) < t ^ 7 + 1 := Nat.ceil_lt_add_one (by positivity)
  have a : t ≤ t ^ 13 := le_self_pow₀ h1 (by norm_num)
  have b : 1 ≤ t ^ 7 := one_le_pow₀ h1
  have e : t ^ 20 = t ^ 7 * t ^ 13 := by ring
  push_cast
  nlinarith

theorem w849655 (H : ℕ) (c : ℝ) :
    ∑ v : Fin (H + 2), (2 + (v467792 v : ℝ) * c) = 2 * ((H : ℝ) + 2) + (2 + (H : ℝ) / 2) * c := by
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, w809233.w887932]
  simp
  ring

theorem w965740 {N S T a L B : ℝ} (hN : 0 ≤ N) (hT : 0 ≤ T) (ha : 0 ≤ a) (hS : S ≤ T * a)
    (hL : S - N ≤ L)
    (hB : a * L ≤ B) (hB0 : 0 ≤ B) : N * (S - N) ≤ T * B := by
  rcases le_total (S - N) 0 with h | h
  · nlinarith [mul_le_mul_of_nonneg_left h hN, mul_nonneg hT hB0]
  · calc N * (S - N) ≤ (T * a) * L := mul_le_mul (by linarith) hL h (by positivity)
      _ = T * (a * L) := by ring
      _ ≤ T * B := mul_le_mul_of_nonneg_left hB hT

theorem w657519 {H r ν : ℝ} (hH : 0 ≤ H) (hr : r ≤ ν + 5) :
    2 * (H + 2) + (2 + H / 2) * r ≤ (2 + H / 2) * (ν + 14) := by
  nlinarith [mul_le_mul_of_nonneg_left hr (show 0 ≤ 2 + H / 2 by positivity)]

theorem v582706 {H R l : ℝ} (hk : H + 2 ≤ l) (hR : R ≤ l ^ 2) (w221876 : 0 ≤ R) (hl : 3 ≤ l) :
    (H + 2) * R + 2 * (H + 2) ≤ l ^ 4 := by
  have a1 : (H + 2) * R ≤ l * l ^ 2 := mul_le_mul hk hR w221876 (by positivity)
  have a2 : l ≤ l ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have a3 := mul_le_mul_of_nonneg_right hl (show 0 ≤ l ^ 3 by positivity)
  nlinarith

theorem w382677 {T c l J D₁ D₂ : ℝ} (w404670 : 0 ≤ T) (hT : T ≤ l) (hc0 : 0 ≤ c) (hc : c ≤ l)
    (w731726 : D₁ ≤ J ^ 2 / 2) (w027689 : D₂ ≤ J ^ 2 / 2) (hl : 2 ≤ l) (w764479 : l ^ 7 ≤ J) :
        T * (c * (D₁ + D₂ + l ^ 5)) ≤ J ^ 4 := by
  have w392591 : l ^ 2 ≤ l ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have w513829 : 2 ≤ J := (le_self_pow₀ (by linarith) (by norm_num)).trans' hl |>.trans w764479
  calc T * (c * (D₁ + D₂ + l ^ 5)) ≤ T * (c * (J ^ 2 + l ^ 5)) := by gcongr; linarith
    _ ≤ l * (l * (J ^ 2 + l ^ 5)) := by gcongr
    _ = l ^ 2 * J ^ 2 + l ^ 7 := by ring
    _ ≤ J * J ^ 2 + J := by gcongr; linarith
    _ ≤ J ^ 4 := by
        have e1 := mul_le_mul_of_nonneg_right w513829 (show 0 ≤ J * J ^ 2 by positivity)
        have e2 : J ≤ J * J ^ 2 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by linarith))
        have w694113 : J ^ 4 = J * (J * J ^ 2) := by ring
        linarith

theorem w813744 {D S L F T c l D₁ D₂ σ : ℝ} (hD : D ≤ S + L * F + l ^ 15)
    (hS : S ≤ T * (c * (D₁ + D₂ + l ^ 5))) (hF : L * F ≤ L * (T * c * σ)) (w236722 : 1 ≤ T * c)
    (hl : 2 ≤ l) :
    D ≤ T * c * (D₁ + D₂ + σ * L + l ^ 21) := by
  have c1 : l ^ 5 + l ^ 15 ≤ l ^ 21 := v645675.v106699 hl 5 15
  have c2 : l ^ 15 ≤ T * c * l ^ 15 := le_mul_of_one_le_left (by positivity) w236722
  have w915672 := mul_le_mul_of_nonneg_left c1 (show 0 ≤ T * c by linarith)
  nlinarith

end w601711

open w601711 in
theorem w572136 : w601711 := by
  intro w654594 w351979 red lines w316019 w898510 K A d C n j Q s _ _ _ 𝒮 ε₁ ε₂ D₁ D₂ U hA hW hj hQ w463900 he₁
      he₂ w731726 w027689
  obtain ⟨hT, w789970, hbe, -⟩ := hW.ok
  have ht : 10 ^ 6 ≤ v594492 s := (w439130.w181769.w056155 le_rfl).trans hT
  have hl : v594492 s ^ 20 ≤ s.lam := (pow_le_pow_right₀ (by linarith) hW.exponent).trans w789970
  have t1 : (1 : ℝ) ≤ v594492 s := by linarith
  have w599581 : 10 ^ 6 ≤ s.lam := ht.trans ((le_self_pow₀ t1 (by norm_num)).trans hl)
  have hw := w439130.w181769.w412563.1 w439130.w181769.w889128 s hW.ok
  have w683593 := w439130.w181769.w412563.1 (w439130.w181769.w759494 (C₀ := 10) le_rfl) s hW.ok
  have w764479 : s.lam ^ 7 ≤ s.J :=
    (pow_le_pow_right₀ (by linarith) (by have := K.w093699; omega)).trans hbe
  have w392591 : s.lam ≤ s.lam ^ 7 := le_self_pow₀ (by linarith) (by norm_num)
  have w513829 : 10 ^ 6 ≤ s.J := by linarith
  have hk : ((w124642 (v594492 s) + 2 : ℕ) : ℝ) ≤ s.lam := v728609 ht hl
  have hk' : (w124642 (v594492 s) : ℝ) + 2 ≤ s.lam := by exact_mod_cast hk
  have w404670 : (v333875 (v594492 s) : ℝ) = 2 + (w124642 (v594492 s) : ℝ) / 2 := w941356 _
  have w152520 : (0 : ℝ) ≤ w124642 (v594492 s) := Nat.cast_nonneg _
  have hlo : s.lam / 2 ≤ lo (v066965 s) s.lam := hw.w406919
  have w888618 : lo (v066965 s) s.lam ≤ s.lam := hw.lo_le
  have w352372 : 1 ≤ (v333875 (v594492 s) : ℝ) * lo (v066965 s) s.lam := by rw [w404670]; nlinarith
  obtain ⟨y, z, R, r, hR, w573381, hDz, w305471⟩ := w351979 U hA hW hj w731726 w027689
  choose hf hz w850081 hy hzy w924030 using w573381
  have w673276 : ∑ v, d.D (z v) ≤ s.J ^ 4 := hDz.trans (w382677 (by rw [w404670]; positivity)
    (by rw [w404670]; linarith) (by linarith) w888618 w731726 w027689 (by linarith) w764479)
  have w418967 := red z R Q hf hz hA hW.ok hQ hk hR w463900 w673276
  obtain ⟨w371883, w775088⟩ := v645675.w976932 hA hf hz hQ w850081
  obtain ⟨_, rfl, w774704⟩ := w439130.w181769.w822944 hA 2
  have w053627 : ((w124642 (v594492 s) + 2 : ℕ) : ℝ) ≤ s.lam ^ 2 :=
      hk.trans (le_self_pow₀ (by linarith) two_ne_zero)
  have hhf := w439130.w181769.w412563.1 w774704 s hW.ok (w220366 z R hf hz) R Q hQ (fun _ => rfl)
      (fun _ => rfl) rfl w053627 hR
  generalize (w220366 z R hf hz).v892529 (v385319 (Q, 1)) = h₀ at w371883 w775088 hhf w418967
  change d.D h₀ ≤ ∑ v, d.D (z v) + Real.log Q *
      (w225675 h₀.w219048 * (∑ v, w225675 (z v).w219048 - w225675 h₀.w219048)) + s.lam ^ 15
    at hhf
  push_cast at w371883
  have hε0 : 0 ≤ ε₁ + ε₂ := add_nonneg (v645675.w147666 U.w135209 w683593)
      (v645675.w147666 U.lift₂ w683593)
  have w270717 : w485201 s 5 ≤ 10⁻¹ := by
    have h1 : (v594492 s)⁻¹ ≤ 10⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    exact (pow_le_of_le_one (by positivity) (h1.trans (by norm_num)) (by norm_num)).trans h1
  have hti : s.w109547 1 ≤ 10⁻¹ := by
    rw [Sc.w109547, pow_one]
    exact inv_anti₀ (by norm_num) (by linarith)
  obtain ⟨p, w752278, w643903⟩ := (w305471.v873474 w418967).w284972 (by linarith) w683593
  have w080981 := w654594 hW p
  have w992630 : ε₁ + ε₂ ≤ 2 * (v594492 s)⁻¹ ^ 5 := by
    have w574061 : w485201 s 5 = (v594492 s)⁻¹ ^ 5 := rfl
    linarith
  obtain ⟨hν, w813991, w728137⟩ := w898510 w080981 hj hε0 w992630
  have w706694 := (lines (𝒮 p) w080981 hj (U.w405995 p)).2
  have w799057 := w316019 (r := r) (r₀ := 2) (fun v => A.w420401 p.1 (y v))
      (fun v => A.w420401 p.1 (z v).w219048) (Q : ℤ)
    w080981 hν w706694 w813991 fun v => ⟨(w194888 p.1 (y v)).2.trans (hy v),
        (w752278 v).trans (by linarith),
      (w194888 p.1 _).1.trans (w560912.w432460 (w280452 A) _),
      by rw [← v746865.w817772]; exact (w586893 p.1 _ _).trans (w924030 v)⟩
  have hr : r ≤ w771743 (v066965 s) s.lam j + (lo (v066965 s) s.lam * (ε₁ + ε₂) + 5) := by
    have h1 : w225675 (A.w420401 p.1 (y 0)) ≤ dist (A.w420401 p.1 (y 0)) ((𝒮 p).v133105 (U.x p 0)) + w225675
        ((𝒮 p).v133105 (U.x p 0)) :=
      dist_triangle _ _ _
    have h2 : w225675 ((𝒮 p).v133105 (U.x p 0)) = w771743 (v066965 s) s.lam j := (w706694 _).1
    rw [(w194888 p.1 (y 0)).2, hy 0] at h1
    linarith [w752278 0]
  have hS : ∑ v, w225675 (z v).w219048 ≤ 2 * ((w124642 (v594492 s) : ℝ) + 2) +
      (2 + (w124642 (v594492 s) : ℝ) / 2) * r := by
    rw [← w849655]
    refine Finset.sum_le_sum fun v _ => ?_
    have h1 : w225675 (z v).w219048 ≤ dist (z v).w219048 (v467792 v • y v) + w225675 (v467792 v • y v) :=
        dist_triangle _ _ _
    rw [w889675, hy v] at h1
    linarith [w924030 v]
  have hza : ∑ v, dist (A.w420401 p.1 (z v)) (A.w420401 p.1 (z v).w219048) ≤
      2 * ((w124642 (v594492 s) : ℝ) + 2) := by
    refine (Finset.sum_le_sum (g := fun _ => (2 : ℝ)) fun v _ => ?_).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring)
    rw [dist_comm]
    exact (v645675.w289122 p.1 _ _).trans (by rw [dist_self]; linarith [w850081 v])
  have hD := (v645675.w289122 p.1 h₀ _).trans
      (add_le_add w371883 ((w643903 fun v => A.w420401 p.1 (z v).w219048).trans
    (add_le_add hza le_rfl)))
  have w240097 : w225675 (w512847 p.1 (v272779 _) (fun v => A.w420401 p.1 (z v).w219048) (Q : ℤ)) ≤
      w225675 h₀.w219048 + dist (A.w420401 p.1 h₀.w219048)
              (w512847 p.1 (v272779 _) (fun v => A.w420401 p.1 (z v).w219048) (Q : ℤ)) := by
    have h1 := dist_triangle (w512847 p.1 (v272779 _) (fun v => A.w420401 p.1 (z v).w219048) (Q : ℤ))
        (A.w420401 p.1 h₀.w219048) 0
    have h2 : dist (A.w420401 p.1 h₀.w219048) 0 = w225675 h₀.w219048 := (w194888 p.1 _).2
    have h3 := dist_comm (w512847 p.1 (v272779 _) (fun v => A.w420401 p.1 (z v).w219048) (Q : ℤ))
        (A.w420401 p.1 h₀.w219048)
    show dist _ 0 ≤ _
    linarith
  have hsa : ∑ v, w225675 (A.w420401 p.1 (z v).w219048) = ∑ v, w225675 (z v).w219048 :=
    Finset.sum_congr rfl fun v _ => (w194888 p.1 _).2
  rw [hsa] at w799057
  have w188591 : w053433 (v594492 s) (v066965 s) s.lam (w771743 (v066965 s) s.lam j)
      (lo (v066965 s) s.lam * (ε₁ + ε₂) + 6) (2 * 2) +
      5 * ((w124642 (v594492 s) : ℝ) + 2) =
      w053433 (v594492 s) (v066965 s) s.lam (w771743 (v066965 s) s.lam j)
          (lo (v066965 s) s.lam * (ε₁ + ε₂) + 6) 9 := by
    unfold w053433
    ring
  have hdiff : ∑ v, w225675 (z v).w219048 - w225675 h₀.w219048 ≤
      w053433 (v594492 s) (v066965 s) s.lam (w771743 (v066965 s) s.lam j)
          (lo (v066965 s) s.lam * (ε₁ + ε₂) + 6) 9 := by
    linarith
  have hT : (0 : ℝ) ≤ v333875 (v594492 s) := by rw [w404670]; positivity
  have w971163 : 0 ≤ lo (v066965 s) s.lam := by linarith
  have hX : ∑ v, w225675 (z v).w219048 ≤ v333875 (v594492 s) *
      (w771743 (v066965 s) s.lam j + lo (v066965 s) s.lam * (ε₁ + ε₂) + 14) := by
    rw [w404670]
    have := w657519 w152520 (show r ≤ w771743 (v066965 s) s.lam j + lo (v066965 s) s.lam *
        (ε₁ + ε₂) + 5 by linarith)
    linarith
  have w721472 : 0 ≤ v489123 (v066965 s) := by linarith [hw.w622578, hw.pos]
  have w784412 : (v333875 (v594492 s) : ℝ) * lo (v066965 s) s.lam * v739766 s =
      v333875 (v594492 s) * ((1 + 3 / √(v594492 s)) * lo (v066965 s) s.lam ^ 2 * v489123 (v066965 s)) := by
    rw [w439130.w181769.v739766]
    ring
  have hfac : w225675 h₀.w219048 * (∑ v, w225675 (z v).w219048 - w225675 h₀.w219048) ≤
      v333875 (v594492 s) * lo (v066965 s) s.lam * v739766 s := by
    rw [w784412]
    refine w965740 dist_nonneg hT (by have := mul_nonneg w971163 hε0; linarith) hX hdiff w728137
        (by positivity)
  have w119461 := mul_le_mul_of_nonneg_left hfac (Real.log_natCast_nonneg Q)
  refine ⟨h₀.w219048, w775088.mono ?_ (hhf.trans ?_), ?_⟩
  · push_cast
    exact v582706 hk' hR (Nat.cast_nonneg _) (by linarith)
  · exact w813744 le_rfl hDz w119461 w352372 (by linarith)
  · refine (w305471.v873474 w418967).mono (by linarith) fun q ⟨h₁, h₂⟩ => ?_
    have hkp : w124642 (v594492 s) + 2 ≤ (q.1 : ℕ) := by
      have : s.J ≤ s.J ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
      exact_mod_cast hk.trans ((w392591.trans w764479).trans (this.trans q.2.1))
    have hc := v645675.w224038 (AlgebraicClosure (ZMod q.1)) q.1 hkp
    rw [w379801.w233226 _ hc]
    have h4 : ∑ v, dist (A.w420401 q.1 (z v)) ((𝒮 q).v133105 (v467792 v • U.x q v)) ≤
        2 * ((w124642 (v594492 s) : ℝ) + 2) + (2 + (w124642 (v594492 s) : ℝ) / 2) *
            (lo (v066965 s) s.lam * (ε₁ + ε₂) + 5) := by
      rw [← w849655]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [w379801.w460046]
      have d1 := dist_triangle (A.w420401 q.1 (z v)) (v467792 v • A.w420401 q.1 (y v))
          (v467792 v • (𝒮 q).v133105 (U.x q v))
      rw [w903466.v039638] at d1
      have d2 : dist (A.w420401 q.1 (z v)) (v467792 v • A.w420401 q.1 (y v)) ≤ 2 := by
        rw [← v746865.w817772]
        exact (w586893 q.1 _ _).trans (hzy v)
      have d3 := mul_le_mul_of_nonneg_left (h₁ v) (NNReal.coe_nonneg (v467792 v))
      linarith
    have h5 := (v645675.w289122 q.1 h₀ _).trans
        (add_le_add w371883 ((h₂ fun v => (𝒮 q).v133105 (v467792 v • U.x q v)).trans
      (add_le_add h4 le_rfl)))
    rw [w404670]
    have := w657519 w152520 (le_refl (lo (v066965 s) s.lam * (ε₁ + ε₂) + 5))
    linarith

end w439130.E.w969710

end

end

section

open scoped NNReal
noncomputable section
namespace w439130.E.w969710
open w357961 w357961.w080701 w903466
open w357961.w080701.v645675 (v272779 w501155)
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)

namespace w503505

theorem w011046 {t l : ℝ} (ht : 1 ≤ t) (hl : 0 ≤ l) : l / 2 ≤ lo (t⁻¹ ^ 2) l := by
  have h : t⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ht)
  rw [lo]
  nlinarith

theorem w228978 {t l : ℝ} (ht : 10 ^ 6 ≤ t) (hl : t ^ 20 ≤ l) :
    14 / lo (t⁻¹ ^ 2) l + 3 * t⁻¹ ^ 8 ≤ w349483 t / 2 := by
  have t0 : 0 < t := by linarith
  have t1 : 1 ≤ t := by linarith
  have hlo : t ^ 20 / 2 ≤ lo (t⁻¹ ^ 2) l := (div_le_div_of_nonneg_right hl (by norm_num)).trans
    (w011046 t1 ((pow_nonneg t0.le 20).trans hl))
  have x0 : 0 < t⁻¹ := inv_pos.2 t0
  have x1 : t⁻¹ ≤ 10⁻¹ ^ 6 := by rw [inv_pow]; exact inv_anti₀ (by positivity) ht
  have e1 : 14 / lo (t⁻¹ ^ 2) l ≤ 28 * t⁻¹ ^ 20 := by
    rw [div_le_iff₀ (by linarith [pow_pos t0 20]), inv_pow]
    calc (14 : ℝ) = 28 * (t ^ 20)⁻¹ * (t ^ 20 / 2) := by field_simp; norm_num
      _ ≤ _ := by gcongr
  have e2 : t⁻¹ ^ 6 ≤ w349483 t := by
    have hs : √t ≤ t := Real.sqrt_le_iff.2 ⟨t0.le, by nlinarith⟩
    rw [w349483, pow_succ, div_eq_mul_inv]
    gcongr
  have w694113 : t⁻¹ ^ 20 ≤ t⁻¹ ^ 8 := pow_le_pow_of_le_one x0.le (x1.trans (by norm_num)) (by norm_num)
  have w033666 : 62 * t⁻¹ ^ 2 ≤ 1 := by
    have : t⁻¹ ^ 2 ≤ (10⁻¹ ^ 6) ^ 2 := by gcongr
    linarith [show (62 : ℝ) * (10⁻¹ ^ 6) ^ 2 ≤ 1 by norm_num]
  have w574061 : 31 * t⁻¹ ^ 8 ≤ t⁻¹ ^ 6 / 2 := by
    have : t⁻¹ ^ 8 = t⁻¹ ^ 6 * t⁻¹ ^ 2 := by ring
    rw [this]
    nlinarith [pow_pos x0 6]
  linarith

end w503505

open w503505 in
theorem w919686 : w503505 := by
  intro w654594 w482450 w286316 K A d C n j Q s _ _ _ 𝒮 ε₁ ε₂ D₁ D₂ U hA hW w204204 hj hQ w463900 he₁ he₂ w731726 w027689
  obtain ⟨h, w775088, good⟩ := w482450 U hA hW hj hQ w463900 he₁ he₂ w731726 w027689
  obtain ⟨hT, w789970, -, -⟩ := hW.ok
  have ht : 10 ^ 6 ≤ v594492 s := (w439130.w181769.w056155 le_rfl).trans hT
  have hl : v594492 s ^ 20 ≤ s.lam := (pow_le_pow_right₀ (by linarith) hW.exponent).trans w789970
  have w239942 : 1 ≤ s.lam := (one_le_pow₀ (by linarith)).trans hl
  have hL : s.lam / 2 ≤ lo (v066965 s) s.lam := w011046 (by linarith) (by linarith)
  have w944431 : (2 : ℝ) ≤ v333875 (v594492 s) := by
    exact_mod_cast (le_self_add : (2 : ℝ≥0) ≤ 2 + w124642 (v594492 s) / 2)
  have w262360 : (0 : ℝ) < lo (v066965 s) s.lam := by linarith
  have w762939 : 1 ≤ (v333875 (v594492 s) : ℝ) * lo (v066965 s) s.lam := by nlinarith
  have coe : (((v333875 (v594492 s) * w170394 (v066965 s) s.lam)⁻¹ : ℝ≥0) : ℝ) =
      ((v333875 (v594492 s) : ℝ) * lo (v066965 s) s.lam)⁻¹ := by
    rw [NNReal.coe_inv, NNReal.coe_mul, w170394, Real.coe_toNNReal _ w262360.le]
  have w713276 : v333875 (v594492 s) * w170394 (v066965 s) s.lam ≠ 0 := by
    intro h0
    have := congrArg ((↑) : ℝ≥0 → ℝ) h0
    rw [NNReal.coe_mul, w170394, Real.coe_toNNReal _ w262360.le, NNReal.coe_zero] at this
    linarith
  refine ⟨(v333875 (v594492 s) * w170394 (v066965 s) s.lam)⁻¹ • h,
    (w775088.smul hA (v333875 (v594492 s) * w170394 (v066965 s) s.lam)⁻¹).mono ?_ ?_, good.mono le_rfl fun p hp => ?_⟩
  · rw [coe]
    exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ w762939)
  · rw [coe, ← mul_assoc, inv_mul_cancel₀ (by linarith), one_mul]
  · have tr := w286316 (𝒮 p) (Q : ℤ) (w654594 hW p) (w204204 p) hj (U.w405995 p)
    have w404670 : v333875 (v594492 s) ≠ 0 := by
      intro h0
      rw [h0, NNReal.coe_zero] at w944431
      linarith
    set Z := w512847 p.1 (v272779 (w124642 (v594492 s) + 2)) (fun v => v467792 v • U.x p v) Q
    set b := (𝒮 p).T.w950745 j 1 (v642264 (U.E₁ p) (U.E₂ p) Q) ⊞₂ (𝒮 p).T.G j (U.E₂ p)
    have e0 : v333875 (v594492 s) • v532100 (𝒮 p).T j (U.E₁ p) (U.E₂ p) Q =
        (v333875 (v594492 s) * w170394 (v066965 s) s.lam) • b := by
      rw [← smul_smul]
      rfl
    have e1 : (𝒮 p).v133105 b = (v333875 (v594492 s) * w170394 (v066965 s) s.lam)⁻¹ • (𝒮 p).v133105
        ((v333875 (v594492 s) * w170394 (v066965 s) s.lam) • b) := by
      rw [w379801.w460046, smul_smul, inv_mul_cancel₀ w713276, one_smul]
    have d2 : dist ((𝒮 p).v133105 Z) ((𝒮 p).v133105 ((v333875 (v594492 s) * w170394 (v066965 s) s.lam) • b)) ≤
        v333875 (v594492 s) * (3 * lo (v066965 s) s.lam * (w349483 (v594492 s) + (v594492 s)⁻¹ ^ 8)) := by
      rw [← e0, w379801.w739804]
      calc dist Z _ = dist (v333875 (v594492 s) • (v333875 (v594492 s))⁻¹ • Z)
            (v333875 (v594492 s) • v532100 (𝒮 p).T j (U.E₁ p) (U.E₂ p) Q) := by
            rw [smul_smul, mul_inv_cancel₀ w404670, one_smul]
        _ = v333875 (v594492 s) * dist ((v333875 (v594492 s))⁻¹ • Z) (v532100 (𝒮 p).T j (U.E₁ p) (U.E₂ p) Q) :=
            w903466.v039638 _ _ _
        _ ≤ _ := by gcongr; exact tr
    have key := w228978 ht hl
    have w985724 : v066965 s = (v594492 s)⁻¹ ^ 2 := rfl
    rw [← w985724] at key
    rw [v746865.w817772, e1, w903466.v039638, coe]
    have w881442 := dist_triangle (A.w420401 p.1 h) ((𝒮 p).v133105 Z)
        ((𝒮 p).v133105 ((v333875 (v594492 s) * w170394 (v066965 s) s.lam) • b))
    rw [inv_mul_le_iff₀ (by linarith)]
    have w428469 : 14 = lo (v066965 s) s.lam * (14 / lo (v066965 s) s.lam) := by field_simp
    have w735590 : (0 : ℝ) < v333875 (v594492 s) := by linarith
    have hsum : dist (A.w420401 p.1 h) ((𝒮 p).v133105 Z) + v333875 (v594492 s) *
        (3 * lo (v066965 s) s.lam * (w349483 (v594492 s) + (v594492 s)⁻¹ ^ 8)) ≤
        (v333875 (v594492 s) : ℝ) * lo (v066965 s) s.lam * (ε₁ + ε₂ + 7 / 2 * w349483 (v594492 s)) := by
      have hp' : dist (A.w420401 p.1 h) ((𝒮 p).v133105 Z) ≤
          v333875 (v594492 s) * (lo (v066965 s) s.lam * (ε₁ + ε₂) + 14) := hp
      rw [w428469] at hp'
      have : (v333875 (v594492 s) : ℝ) * lo (v066965 s) s.lam * (14 / lo (v066965 s) s.lam + 3 * (v594492 s)⁻¹ ^ 8) ≤
          (v333875 (v594492 s) : ℝ) * lo (v066965 s) s.lam * (w349483 (v594492 s) / 2) := by gcongr
      nlinarith
    linarith

end w439130.E.w969710

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w969710
open w357961 w357961.w080701 w357961.w080701.v645675 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)

private theorem w727832 {t : ℝ} (ht : 1 ≤ t) : t⁻¹ ^ 6 ≤ w349483 t := by
  have h₀ : 0 < t := by linarith
  have hs : √t ≤ t := Real.sqrt_le_iff.2 ⟨h₀.le, by nlinarith⟩
  have hs₀ : 0 < √t := Real.sqrt_pos.2 h₀
  rw [w349483, pow_succ, div_eq_mul_inv]
  gcongr

private theorem w750115 {t : ℝ} (ht : 1 ≤ t) : w349483 t ≤ t⁻¹ ^ 5 :=
  div_le_self (by positivity) (Real.one_le_sqrt.2 ht)

theorem w025518 : w246042 := by
  intro fibre K A d C n j s _ _ _ 𝒮 z ε₁ ε₂ D₁ D₂ hA wide w204204 hj hz hzJ hε₁ hε₂ w731726 w027689 h₁ h₂
  have ok := wide.ok
  have w789970 := wide.exponent
  have h₀ : (10 : ℕ) ≤ 10 := le_rfl
  obtain ⟨c₂, rfl, w035530⟩ := w439130.w181769.w949448 (n := n) hA h₀ 4
      (w439130.w181769.v836415 (by intro _ _; omega))
  have ev : ∀ {P : Sc → Prop}, (∀ᶠ s in w439130.w181769.v620471, P s) → P s :=
      fun h => w439130.w181769.w412563.1 h s ok
  have w035530 := ev w035530
  have w211270 := ev (w439130.w181769.w272938 n (C₀ := 10) (by omega))
  have hloc := ev (w439130.w181769.w426592 n h₀ 1 (w439130.w181769.v836415 (by intro _ _; omega)))
  have w104601 := ev (w439130.w181769.w904956 n (C₀ := 10) (by omega))
  obtain ⟨hΔ, -⟩ := ev (w439130.w181769.w537993 n (C₀ := 10) (by omega))
  obtain ⟨-, w784412⟩ := ev w439130.w181769.w607795
  have hti := ev (w439130.w181769.w639933 8 6 (w439130.w181769.w056155 (by norm_num)) (by omega))
  obtain ⟨-, -, pos, -⟩ := ev w439130.w181769.w705811
  have hκ := ev (w439130.w181769.w861565 2 7 (w439130.w181769.w056155 (by norm_num)) (by omega))
  have w055339 := ev (w439130.w181769.w687751 2 1 (w439130.w181769.w056155 (by norm_num))
      (w439130.w181769.v836415 (by intro _ _; omega)))
  obtain ⟨ht, w326185, w308795⟩ := ev w439130.w181769.w580555
  have w764235 := ev (w439130.w181769.w028810 16 (w439130.w181769.w056155 (by norm_num)))
  have h21 : s.lam ^ 21 ≤ s.J := ok.w008682 (w439130.w181769.v836415 (by intro _ _; omega))
  have w513829 : 16 ≤ s.J := w764235.trans (w326185.trans w308795)
  obtain ⟨hQ, -, w463900⟩ := w401774 (show 0 ≤ z by linarith)
  have m₁ : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have m₀ : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have one : (fun p => (𝒮 p).T.w950745 j 1) = fun p => (𝒮 p).T.G (j + 1) := funext fun p => w917709 _ j
  have zero : ∀ p, (𝒮 p).T.w950745 j 0 = (𝒮 p).T.G j := fun p => by funext E; simp [v298554.w950745, w213991]
  set k := w124642 (v594492 s) + 2 with hk
  have w686601 := w355114 (J := s.J) (z := z / 2 + s.w637976 n 10) (by linarith) (by linarith) 0
  have sY := w355114 (J := s.J) (z := z - Real.log (w288375 z)) (by linarith) (by linarith) 1
  obtain ⟨w041028, hg, w745764⟩ := w211270 z 0 1 hz fun h => zero_ne_one (congrArg Prod.snd h)
  have w794563 : (k : ℝ) ≤ s.lam := by
    have := Nat.ceil_lt_add_one (show 0 ≤ v594492 s ^ 7 by positivity)
    have h7 : (1 : ℝ) ≤ v594492 s ^ 7 := one_le_pow₀ (by linarith)
    simp only [hk, w124642, Nat.cast_add, Nat.cast_ofNat]
    linarith
  choose g hg using fun v : Fin k => hg (v272779 k v) (by
    simpa [v272779] using (Nat.cast_le.2 v.2.le).trans w794563)
  choose E' w745764 using w745764
  choose E₁ E₂ w405995 w305471 hu using fun p => hloc p (𝒮 p).W ((𝒮 p).T.w950745 j 1) ((𝒮 p).T.G j) _ _
    (w288375 z) (E' p) (w678998 _ hj m₁) (zero p ▸ w678998 _ hj m₀) (w294548 _ hj m₁)
        (zero p ▸ w294548 _ hj m₀) w686601.v807956 sY.v807956
    (w104601 z _ (by linarith) w041028) (w745764 p).1 (w745764 p).2.1 (w745764 p).2.2
  obtain ⟨y₁, r₁, l₁⟩ := h₁ _ w686601
  obtain ⟨y₂, r₂, l₂⟩ := h₂ _ sY
  let U : w439130.w181769.v232698 d 𝒮 j k 1 ε₁ ε₂ D₁ D₂ :=
      ⟨_, _, w686601.v807956, sY.v807956, y₁, y₂, r₁, r₂, one ▸ l₁, l₂, g, E₁, E₂,
    w405995, fun p v => w389734 (by linarith) (w405995 p) (w305471 p) (hg v)⟩
  obtain ⟨w, w775088, w418967⟩ := fibre (Q := w288375 z) U hA wide w204204 hj hQ (by linarith) hε₁ hε₂ w731726 w027689
  have t1 : 1 ≤ v594492 s := by linarith
  have w287050 := w727832 t1
  have w801816 := w750115 t1
  have w574061 : (v594492 s)⁻¹ ^ 5 ≤ 1 / 16 := by
    have : (v594492 s)⁻¹ ≤ 16⁻¹ := by gcongr
    calc (v594492 s)⁻¹ ^ 5 ≤ (v594492 s)⁻¹ := pow_le_of_le_one (by positivity) (by linarith) (by norm_num)
      _ ≤ 1 / 16 := by linarith
  have w829122 : 8 * s.w109547 1 ≤ w349483 (v594492 s) := hti.trans w287050
  have w721173 : v739766 s * Real.log (w288375 z) ≤ s.lam * s.J :=
    mul_le_mul w784412 (by linarith) (Real.log_natCast_nonneg _) (by linarith)
  have w634972 := pos 1
  have hfin := w035530 𝒮 j 1 z _ _ (ε₁ + ε₂ + 4 * w349483 (v594492 s)) _ _ w _ hj m₁
      (by linarith) w041028 w775088 ?_ w418967 hu
    (by linarith) (by linarith) ?_
  · rw [one] at hfin
    refine w439130.w181769.w603088 hfin le_rfl ?_
    have := v106699 (show 2 ≤ s.lam by linarith) 21 (30 * 4 + 77)
    norm_num at this ⊢
    linarith
  · have h₄ : 2 * s.lam ≤ s.J := by simpa using w055339
    have h₅ : s.lam * s.J ≤ s.J ^ 2 / 2 := by nlinarith
    have h₆ : s.J ≤ s.J ^ 2 / 2 := by nlinarith
    linarith
  · have : w485201 s 5 = (v594492 s)⁻¹ ^ 5 := rfl
    linarith

end w439130.E.w969710

end

end
