module
public import P.M28522
public import P.M48687

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

private theorem w900387 {b a : ℕ} {X k : ℝ} (hb : b ≤ a) (hX : 0 ≤ X)
    (hk : (a : ℝ) * X ≤ k) : (b : ℝ) * X ≤ k :=
  le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hb) hX) hk

theorem w019465 {A R : ℕ → ℕ → ℕ → ℕ} {w809109 : ℕ → ℕ} (hS : w634511 A)
    (hR : w955737 R) (hL : w059143 w809109) (hP : w678496) (hSub : w646801)
    (hH : w218162) (hC : w755536) : w283715 (w795934 A R w809109) := by
  intro n e d t hn K _ _ hd α P hnd w795580 k hk w i hi
  obtain ⟨w671926, hAD⟩ := w919407.1 K n α
  have hD0 : 0 ≤ Real.log |(discr K : ℝ)| := by simp only [w802410] at hAD; linarith
  have w057163 : 0 ≤ w561748 e α P := by
    simp only [w561748]; exact add_nonneg w671926 (Finset.sum_nonneg fun l _ => (w919407.1 K _ _).1)
  set X : ℝ := 1 + w561748 e α P + Real.log |(discr K : ℝ)| with hX
  have hX1 : 1 ≤ X := by linarith
  have w110546 : 1 ≤ d := by rw [← hd]; exact Module.finrank_pos
  have w937202 : ((w769352 R n e d : ℝ) + 1) * X ≤ k := by
    have h := w900387 (b := w769352 R n e d + 1) (by simp only [w795934]; omega) (by linarith) hk
    push_cast at h; exact h
  obtain ⟨m, ι, hinj, w994957, hsupp, hsum, hy0, hu0, w867565⟩ := hSub R hR K n e d hd α P hnd w795580 k w937202 ⟨i, hi⟩
  obtain ⟨w702372, rfl⟩ := hsupp i hi
  obtain ⟨w820797, hhy, w026327, ⟨T, hT, w690640⟩, w635146, -, w076856, w669738⟩ :=
    hH w809109 hL K n e d hd hn α P hnd w795580 k m ι hinj w994957
  set y := w807487 α P ι k with hy
  set E := w444006 e α P k with hE
  have hm1 : 1 ≤ m := w702372.pos
  have hmn : m ≤ n := by simpa using Fintype.card_le_of_injective ι hinj
  have ha0 : 0 ≤ v818239 α := by
    by_contra h; push_neg at h; nlinarith [show (0 : ℝ) ≤ w809109 d from Nat.cast_nonneg _]
  have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have w359813 : w357055 (w458515 A n d t) (w809109 d) n e d t ≤ w795934 A R w809109 n e d t := by
    simp only [w795934]; omega
  have w177687 : (d : ℝ) * E ≤ 1 / ((t : ℝ) + 1) * k * v818239 α := by
    have h := (hC _ _ (w809109 d) n e d t 1 k X E 0 (v818239 α) 0 0 w359813 hk w110546 le_rfl (by omega) hX1 w076856 le_rfl
      (by linarith) w820797 (by push_cast; nlinarith) (fun h => absurd h (by norm_num))
      (mul_nonneg (by positivity) (by linarith))).2
    simp only [mul_zero, zero_div, add_zero] at h; exact h
  rw [hsum]
  have hu : 0 < w (∑ l, y l) := InfinitePlace.pos_iff.mpr hu0
  have w352298 : 0 < w (y w702372) := InfinitePlace.pos_iff.mpr (hy0 w702372)
  have w238911 : w (y w702372) ≤ w467041 w y := le_ciSup (f := fun j => w (y j)) (Set.finite_range _).bddAbove w702372
  have w128625 : 0 < w467041 w y := lt_of_lt_of_le w352298 w238911
  set Λ := Real.log (w467041 w y / w (∑ l, y l)) with hΛ
  have hfin : (d : ℝ) * E + Λ ≤ 1 / ((t : ℝ) + 1) * k * v818239 α := by
    rcases le_or_gt Λ 0 with w437587 | w437587
    · linarith
    have w304552 : 2 ≤ m := by
      by_contra hm
      obtain rfl : m = 1 := by omega
      have h1 : w467041 w y = w (∑ l, y l) := by
        simp only [w467041, Fin.sum_univ_one]; exact ciSup_unique
      rw [hΛ, h1, div_self (ne_of_gt hu), Real.log_one] at w437587
      exact lt_irrefl _ w437587
    set x : Fin (m + 1) → K := Fin.cons (-(∑ l, y l)) y with hx
    have hxs : (fun j : Fin m => x j.succ) = y := funext fun j => by simp [hx]
    have hx0 : ∑ j, x j = 0 := by simp [hx, Fin.sum_cons]
    have w895817 := hC _ _ (w809109 d) n e d t m k X E 0 (v818239 α) (v818239 y) (Real.log (w285502 T)) w359813 hk w110546 hm1 hmn
      hX1 w076856 le_rfl (by linarith) w820797 hhy w026327 (by linarith)
    have hAs : (A m d (4 * d * (t + 1)) : ℝ) * w767044 (w865166 (K := K) m) <
        v818239 (fun j : Fin m => x j.succ) := by
      rw [hxs, w650896 K m]
      have hle : A m d (4 * d * (t + 1)) ≤ w458515 A n d t :=
        Finset.le_sup (f := fun m => A m d (4 * d * (t + 1))) (Finset.mem_range.mpr (by omega))
      have hle' : (A m d (4 * d * (t + 1)) : ℝ) ≤ w458515 A n d t := by exact_mod_cast hle
      calc (A m d (4 * d * (t + 1)) : ℝ) * (1 + Real.log |(discr K : ℝ)|)
          ≤ (w458515 A n d t : ℝ) * X := mul_le_mul hle' (by linarith) (by linarith) (Nat.cast_nonneg _)
        _ < v818239 y := w895817.1 w304552
    obtain ⟨w254510, w461042, w617340, w543004⟩ := hP K m w304552 y hy0 hu0 T hT w
    have hs1 := hS m d (4 * d * (t + 1)) w304552 K hd x hx0 w867565 hAs T w254510 w461042 w617340
    rw [hxs] at hs1
    have w041014 : (Module.finrank ℚ K : ℝ) = d := by rw [hd]
    rw [w041014] at w543004 hs1
    have w579870 : (0 : ℝ) < d := by exact_mod_cast w110546
    have w364810 : (d : ℝ) ≠ 0 := w579870.ne'
    set q : ℝ := ((4 * d * (t + 1) : ℕ) : ℝ) + 1 with hq
    have w190203 : q ≠ 0 := by rw [hq]; positivity
    have h1 : (w.mult : ℝ) / d * Λ ≤ v818239 y / q + (m.choose 2 : ℝ) * (Real.log (w285502 T) / d) := by
      have e1 : ((m : ℝ) + 1 / q) * v818239 y = m * v818239 y + v818239 y / q := by ring
      linarith
    have h2 : (w.mult : ℝ) * Λ ≤ d * v818239 y / q + (m.choose 2 : ℝ) * Real.log (w285502 T) := by
      have h3 := mul_le_mul_of_nonneg_left h1 w579870.le
      have e2 : (d : ℝ) * ((w.mult : ℝ) / d * Λ) = w.mult * Λ := by field_simp
      have w694113 : (d : ℝ) * (v818239 y / q + (m.choose 2 : ℝ) * (Real.log (w285502 T) / d)) =
          d * v818239 y / q + (m.choose 2 : ℝ) * Real.log (w285502 T) := by field_simp
      linarith
    have h4 : Λ ≤ (w.mult : ℝ) * Λ := le_mul_of_one_le_left w437587.le InfinitePlace.one_le_mult
    linarith [w895817.2]
  have key : w (α (ι w702372)) ^ k * Real.exp (-(d * E)) ≤ w467041 w y := by
    have h1 : w (y w702372) = w ((P (ι w702372)).eval (k : K)) * w (α (ι w702372)) ^ k := by
      simp only [hy, w807487, map_mul, map_pow]
    calc w (α (ι w702372)) ^ k * Real.exp (-(d * E)) ≤ w (α (ι w702372)) ^ k * w ((P (ι w702372)).eval (k : K)) :=
          mul_le_mul_of_nonneg_left (w635146 w w702372) (pow_nonneg (apply_nonneg _ _) _)
      _ = w (y w702372) := by rw [h1]; ring
      _ ≤ w467041 w y := w238911
  have hwu : w (∑ l, y l) = w467041 w y * Real.exp (-Λ) := by
    rw [Real.exp_neg, hΛ, Real.exp_log (div_pos w128625 hu)]; field_simp
  rw [hwu]
  calc w (α (ι w702372)) ^ k * Real.exp (-(1 / ((t : ℝ) + 1)) * k * v818239 α)
      ≤ w (α (ι w702372)) ^ k * Real.exp (-(d * E)) * Real.exp (-Λ) := by
        rw [mul_assoc (w (α (ι w702372)) ^ k), ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (pow_nonneg (apply_nonneg _ _) _)
    _ ≤ w467041 w y * Real.exp (-Λ) := mul_le_mul_of_nonneg_right key (Real.exp_pos _).le


open Classical in
theorem w306467 {A R : ℕ → ℕ → ℕ → ℕ} {w809109 : ℕ → ℕ} (hS : w634511 A)
    (hR : w955737 R) (hL : w059143 w809109) (hP : w855347) (hSub : w646801)
    (hH : w218162) (hC : w755536) : w146938 (w795934 A R w809109) := by
  intro n e d t hn K _ _ hd α P hnd w795580 v k hk i hi
  obtain ⟨w671926, hAD⟩ := w919407.1 K n α
  have hD0 : 0 ≤ Real.log |(discr K : ℝ)| := by simp only [w802410] at hAD; linarith
  have w057163 : 0 ≤ w561748 e α P := by
    simp only [w561748]; exact add_nonneg w671926 (Finset.sum_nonneg fun l _ => (w919407.1 K _ _).1)
  set Y : ℝ := Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) with w948063
  have w597482 : 0 ≤ Y := Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr fun h => v.maximalIdeal.ne_bot (Ideal.absNorm_eq_zero_iff.mp h))
  set X : ℝ := 1 + w561748 e α P + Real.log |(discr K : ℝ)| + Y with hX
  have hX1 : 1 ≤ X := by linarith
  have w110546 : 1 ≤ d := by rw [← hd]; exact Module.finrank_pos
  have w937202 : ((w769352 R n e d : ℝ) + 1) * (1 + w561748 e α P + Real.log |(discr K : ℝ)|) ≤ k := by
    have h := w900387 (b := w769352 R n e d + 1) (by simp only [w795934]; omega) (by linarith) hk
    push_cast at h
    have h' : ((w769352 R n e d : ℝ) + 1) * (1 + w561748 e α P + Real.log |(discr K : ℝ)|) ≤
        ((w769352 R n e d : ℝ) + 1) * X := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  obtain ⟨m, ι, hinj, w994957, hsupp, hsum, hy0, hu0, w867565⟩ := hSub R hR K n e d hd α P hnd w795580 k w937202 ⟨i, hi⟩
  obtain ⟨w702372, rfl⟩ := hsupp i hi
  obtain ⟨w820797, hhy, w026327, ⟨T, hT, w690640⟩, -, w980278, w076856, w669738⟩ :=
    hH w809109 hL K n e d hd hn α P hnd w795580 k m ι hinj w994957
  set y := w807487 α P ι k with hy
  set E := w444006 e α P k with hE
  have hm1 : 1 ≤ m := w702372.pos
  have hmn : m ≤ n := by simpa using Fintype.card_le_of_injective ι hinj
  have ha0 : 0 ≤ v818239 α := by
    by_contra h; push_neg at h; nlinarith [show (0 : ℝ) ≤ w809109 d from Nat.cast_nonneg _]
  have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have w746814 : E ≤ (1 + e) * X + e * Real.log ((k : ℝ) + 1) := by
    have : (1 + (e : ℝ)) * X = (1 + e) * (1 + w561748 e α P + Real.log |(discr K : ℝ)|) + (1 + e) * Y := by
      rw [hX]; ring
    nlinarith [mul_nonneg he0 w597482]
  have w676859 : E + Y ≤ (1 + e) * X + e * Real.log ((k : ℝ) + 1) := by
    have : (1 + (e : ℝ)) * X = (1 + e) * (1 + w561748 e α P + Real.log |(discr K : ℝ)|) + Y + e * Y := by
      rw [hX]; ring
    nlinarith [mul_nonneg he0 w597482]
  have w359813 : w357055 (w458515 A n d t) (w809109 d) n e d t ≤ w795934 A R w809109 n e d t := by
    simp only [w795934]; omega
  have w177687 : (d : ℝ) * E ≤ 1 / ((t : ℝ) + 1) * k * v818239 α := by
    have h := (hC _ _ (w809109 d) n e d t 1 k X E 0 (v818239 α) 0 0 w359813 hk w110546 le_rfl (by omega) hX1 w076856 le_rfl
      (by linarith) w820797 (by push_cast; nlinarith) (fun h => absurd h (by norm_num))
      (mul_nonneg (by positivity) (by linarith))).2
    simp only [mul_zero, zero_div, add_zero] at h; exact h
  rw [hsum]
  have hu : 0 < v (∑ l, y l) := FinitePlace.pos_iff.mpr hu0
  have w352298 : 0 < v (y w702372) := FinitePlace.pos_iff.mpr (hy0 w702372)
  have w238911 : v (y w702372) ≤ w369295 v y := le_ciSup (f := fun j => v (y j)) (Set.finite_range _).bddAbove w702372
  have w128625 : 0 < w369295 v y := lt_of_lt_of_le w352298 w238911
  set Λ := Real.log (w369295 v y / v (∑ l, y l)) with hΛ
  have hfin : (d : ℝ) * E + Λ ≤ 1 / ((t : ℝ) + 1) * k * v818239 α := by
    rcases le_or_gt Λ 0 with w437587 | w437587
    · linarith
    have w304552 : 2 ≤ m := by
      by_contra hm
      obtain rfl : m = 1 := by omega
      have h1 : w369295 v y = v (∑ l, y l) := by
        simp only [w369295, Fin.sum_univ_one]; exact ciSup_unique
      rw [hΛ, h1, div_self (ne_of_gt hu), Real.log_one] at w437587
      exact lt_irrefl _ w437587
    set x : Fin (m + 1) → K := Fin.cons (-(∑ l, y l)) y with hx
    have hxs : (fun j : Fin m => x j.succ) = y := funext fun j => by simp [hx]
    have hx0 : ∑ j, x j = 0 := by simp [hx, Fin.sum_cons]
    obtain ⟨w254510, w461042, w617340, w543004, hnorm⟩ := hP K m w304552 y hy0 hu0 T hT v
    have w579870 : (0 : ℝ) < d := by exact_mod_cast w110546
    have w364810 : (d : ℝ) ≠ 0 := w579870.ne'
    have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have w651264 : Y ≤ 4 * d * m * Y := by
      have w850461 : (1 : ℝ) ≤ d := by exact_mod_cast w110546
      have w405886 : (1 : ℝ) ≤ 4 * d * m := by
        calc (1 : ℝ) ≤ 4 * 1 * 1 := by norm_num
          _ ≤ 4 * d * m := by gcongr
      exact le_mul_of_one_le_left w597482 w405886
    have w895817 := hC _ _ (w809109 d) n e d t m k X E Y (v818239 α) (v818239 y) (Real.log (w285502 (insert v T))) w359813 hk
      w110546 hm1 hmn hX1 w076856 w597482 w676859 w820797 hhy w026327 (by linarith)
    have hAs : (A m d (4 * d * (t + 1)) : ℝ) * w767044 (w865166 (K := K) m) <
        v818239 (fun j : Fin m => x j.succ) := by
      rw [hxs, w650896 K m]
      have hle : A m d (4 * d * (t + 1)) ≤ w458515 A n d t :=
        Finset.le_sup (f := fun m => A m d (4 * d * (t + 1))) (Finset.mem_range.mpr (by omega))
      have hle' : (A m d (4 * d * (t + 1)) : ℝ) ≤ w458515 A n d t := by exact_mod_cast hle
      calc (A m d (4 * d * (t + 1)) : ℝ) * (1 + Real.log |(discr K : ℝ)|)
          ≤ (w458515 A n d t : ℝ) * X := mul_le_mul hle' (by linarith) (by linarith) (Nat.cast_nonneg _)
        _ < v818239 y := w895817.1 w304552
    have hs1 := hS m d (4 * d * (t + 1)) w304552 K hd x hx0 w867565 hAs _ w254510 w461042 w617340
    rw [hxs] at hs1
    have w041014 : (Module.finrank ℚ K : ℝ) = d := by rw [hd]
    rw [w041014] at w543004 hs1
    set q : ℝ := ((4 * d * (t + 1) : ℕ) : ℝ) + 1 with hq
    have w190203 : q ≠ 0 := by rw [hq]; positivity
    have h1 : Λ / d ≤ v818239 y / q + (m.choose 2 : ℝ) * (Real.log (w285502 (insert v T)) / d) := by
      have e1 : ((m : ℝ) + 1 / q) * v818239 y = m * v818239 y + v818239 y / q := by ring
      linarith
    have h2 : Λ ≤ d * v818239 y / q + (m.choose 2 : ℝ) * Real.log (w285502 (insert v T)) := by
      have h3 := mul_le_mul_of_nonneg_left h1 w579870.le
      have e2 : (d : ℝ) * (Λ / d) = Λ := by field_simp
      have w694113 : (d : ℝ) * (v818239 y / q + (m.choose 2 : ℝ) * (Real.log (w285502 (insert v T)) / d)) =
          d * v818239 y / q + (m.choose 2 : ℝ) * Real.log (w285502 (insert v T)) := by field_simp
      linarith
    linarith [w895817.2]
  have key : v (α (ι w702372)) ^ k * Real.exp (-(d * E)) ≤ w369295 v y := by
    have h1 : v (y w702372) = v ((P (ι w702372)).eval (k : K)) * v (α (ι w702372)) ^ k := by
      simp only [hy, w807487, map_mul, map_pow]
    calc v (α (ι w702372)) ^ k * Real.exp (-(d * E)) ≤ v (α (ι w702372)) ^ k * v ((P (ι w702372)).eval (k : K)) :=
          mul_le_mul_of_nonneg_left (w980278 v w702372) (pow_nonneg (apply_nonneg _ _) _)
      _ = v (y w702372) := by rw [h1]; ring
      _ ≤ w369295 v y := w238911
  have hvu : v (∑ l, y l) = w369295 v y * Real.exp (-Λ) := by
    rw [Real.exp_neg, hΛ, Real.exp_log (div_pos w128625 hu)]; field_simp
  rw [hvu]
  calc v (α (ι w702372)) ^ k * Real.exp (-(1 / ((t : ℝ) + 1)) * k * v818239 α)
      ≤ v (α (ι w702372)) ^ k * Real.exp (-(d * E)) * Real.exp (-Λ) := by
        rw [mul_assoc (v (α (ι w702372)) ^ k), ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (pow_nonneg (apply_nonneg _ _) _)
    _ ≤ w369295 v y * Real.exp (-Λ) := mul_le_mul_of_nonneg_right key (Real.exp_pos _).le


theorem w006323 {A : ℕ → ℕ → ℕ → ℕ} (hS : w634511 A) (hP : w678496)
    (hSub : w646801) (hH : w218162) (hC : w755536) : w033315 :=
  fun n e d t hn => ⟨_, w019465 hS (w952266 hS)
    w011300 hP hSub hH hC n e d t hn⟩

theorem w383057 {A : ℕ → ℕ → ℕ → ℕ} (hS : w634511 A) (hP : w855347)
    (hSub : w646801) (hH : w218162) (hC : w755536) : w970167 :=
  fun n e d t hn => ⟨_, w306467 hS (w952266 hS)
    w011300 hP hSub hH hC n e d t hn⟩

private theorem w291458 {σ : Type} [Primcodable σ] {F : σ × ℕ → ℕ} (hF : Computable F)
    {g : σ → ℕ} (hg : Computable g) :
    Computable fun a : σ => (Finset.range (g a + 1)).sup fun m => F (a, m) := by
  have w424931 : Computable fun x : σ × ℕ × ℕ => max (F (x.1, x.2.1)) x.2.2 :=
    Primrec.nat_max.to_comp.comp (hF.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))
      (Computable.snd.comp Computable.snd)
  exact (Computable.nat_rec (σ := ℕ) (Primrec.succ.to_comp.comp hg) (w004186 0) w424931.to₂).of_eq fun a =>
    (w908582 (fun m => F (a, m)) (g a + 1)).symm

theorem w075095 {A R : ℕ × ℕ × ℕ → ℕ} {w809109 : ℕ → ℕ} (hA : Computable A) (hR : Computable R)
    (hc : Computable w809109) : Computable fun p : ℕ × ℕ × ℕ × ℕ =>
      w795934 (fun n d t => A (n, d, t)) (fun n e d => R (n, e, d)) w809109 p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hn : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
  have he : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have hd : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have ht : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have w875129 : Computable fun x : (ℕ × ℕ × ℕ × ℕ) × ℕ =>
      A (x.2, x.1.2.2.1, 4 * x.1.2.2.1 * (x.1.2.2.2 + 1)) :=
    hA.comp (Computable.snd.pair ((hd.comp Computable.fst).pair
      (w040872 (w040872 (w004186 4) (hd.comp Computable.fst)) (w947723 (ht.comp Computable.fst) (w004186 1)))))
  have hS : Computable fun p : ℕ × ℕ × ℕ × ℕ => w458515 (fun n d t => A (n, d, t)) p.1 p.2.2.1 p.2.2.2 :=
    (w291458 w875129 hn).of_eq fun p => rfl
  have w736285 : Computable fun x : (ℕ × ℕ × ℕ × ℕ) × ℕ => R (x.2, x.1.2.1, x.1.2.2.1) :=
    hR.comp (Computable.snd.pair ((he.comp Computable.fst).pair (hd.comp Computable.fst)))
  have hM : Computable fun p : ℕ × ℕ × ℕ × ℕ => w769352 (fun n e d => R (n, e, d)) p.1 p.2.1 p.2.2.1 :=
    (w291458 w736285 hn).of_eq fun p => rfl
  have hc' : Computable fun p : ℕ × ℕ × ℕ × ℕ => w809109 p.2.2.1 := hc.comp hd
  have w911673 : Computable fun p : ℕ × ℕ × ℕ × ℕ => 6 * w809109 p.2.2.1 * (p.2.2.2 + 1) * p.2.2.1 * p.1 ^ 3 :=
    w040872 (w040872 (w040872 (w040872 (w004186 6) hc') (w947723 ht (w004186 1))) hd) (v100079 hn (w004186 3))
  have hB1 := w040872 w911673 (w947723 (w004186 1) he)
  have w347809 := w040872 w911673 he
  have hp1 := w947723 (w947723 (w040872 (w004186 2) hB1) (v100079 w347809 (w004186 2))) (w004186 1)
  have w820070 := w947723 (w040872 hc' hS) (w040872 (w040872 (w004186 2) hc') (w947723 (w004186 1) he))
  have w895873 := w040872 (w040872 (w004186 2) hc') he
  have hp2 := w947723 (w947723 (w040872 (w004186 2) w820070) (v100079 w895873 (w004186 2))) (w004186 1)
  exact (w947723 (w947723 (w947723 hp1 hp2) hM) (w004186 1)).of_eq fun p => rfl

theorem w774009 (hS : w153412) (hP : w678496) (hSub : w646801)
    (hH : w218162) (hC : w755536) : w797821 := by
  obtain ⟨A, hA, hW⟩ := hS
  have w797648 := w064232 _ w331184 (w552131 A hA) w409282
  exact ⟨_, w075095 hA w797648 w409282,
    w019465 hW (w952266 hW) w011300 hP hSub hH hC⟩

theorem w711895 (hS : w153412) (hP : w855347) (hSub : w646801)
    (hH : w218162) (hC : w755536) : w404594 := by
  obtain ⟨A, hA, hW⟩ := hS
  have w797648 := w064232 _ w331184 (w552131 A hA) w409282
  exact ⟨_, w075095 hA w797648 w409282,
    w306467 hW (w952266 hW) w011300 hP hSub
      hH hC⟩

end w439130.v447140.v804606
