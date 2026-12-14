module

public import P.M04396
public import P.M64267
public import P.M67785
public import P.M23301

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w648824.w979314

open w883580 w357961 w357961.w080701 w903466

variable {w : w883580.w178017}

section Box

theorem w805859 (c : ℝ≥0) (l : List w.A.M.F) :
    c • l.foldr (· ⊞₂ ·) 0 = (l.map (c • ·)).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.foldr_cons, List.map_cons, w658576, ih]

theorem w024786 {σ : Type} (s : Finset σ) (u : σ → w.A.M.F) (c : ℝ≥0) :
    c • w381257 s u = w381257 s fun α => c • u α := by
  unfold w381257
  rw [w805859, List.map_map]
  rfl

theorem w477839 {σ : Type} (l : List σ) (u v : σ → w.A.M.F) {d : ℝ}
    (hd : ∀ i, dist (u i) (v i) ≤ d) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤ l.length * d := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.foldr_cons, List.length_cons]
    push_cast
    linarith [w933315 (u x) ((l.map u).foldr (· ⊞₂ ·) 0) (v x) ((l.map v).foldr (· ⊞₂ ·) 0), hd x]

theorem w377017 {σ : Type} (s : Finset σ) (u v : σ → w.A.M.F) {d : ℝ}
    (hd : ∀ i, dist (u i) (v i) ≤ d) : dist (w381257 s u) (w381257 s v) ≤ s.card * d := by
  unfold w381257
  rw [← Finset.length_toList]
  exact w477839 _ u v hd

end Box

section w178761

theorem w202877 (n : ℕ) (c : ℝ≥0) (a b : ℕ → ℝ → ℝ≥0) :
    w081091 n (c • a) b = c * w081091 n a b := by
  unfold w081091
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem w446164 (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : w081091 n a b = w081091 n b a := by
  unfold w081091
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  funext μ
  ring

theorem w930995 (n : ℕ) (c : ℝ≥0) (a b : ℕ → ℝ → ℝ≥0) :
    w081091 n a (c • b) = c * w081091 n a b := by
  rw [w446164, w202877, w446164]

theorem w395155 {a b : ℕ → ℝ → ℝ≥0} {lo : ℝ} (ha : ∀ m, Measurable (a m))
    (hb : ∀ m, Measurable (b m)) (w350689 : ∀ m μ, a m μ ≤ 1) (hb1 : ∀ m μ, b m μ ≤ 1)
    (hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo) (m : ℕ) :
    IntegrableOn (fun μ => (a m μ : ℝ) * b m μ / μ) (Set.Ioi 0) := by
  have hf : Measurable fun μ : ℝ => (a m μ : ℝ) * b m μ / μ :=
    (((ha m).coe_nnreal_real).mul (hb m).coe_nnreal_real).div measurable_id
  have h1 : IntegrableOn (fun μ => (a m μ : ℝ) * b m μ / μ) (Set.Ioo 1 lo) := by
    refine Measure.integrableOn_of_bounded (M := 1) measure_Ioo_lt_top.ne hf.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
    have hμ1 : (1 : ℝ) < μ := hμ.1
    have h0 : 0 ≤ (a m μ : ℝ) * b m μ := mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg h0 (by linarith)), div_le_one (by linarith)]
    have h2 : (a m μ : ℝ) * b m μ ≤ 1 * 1 :=
      mul_le_mul (by exact_mod_cast w350689 m μ) (by exact_mod_cast hb1 m μ) (NNReal.coe_nonneg _) zero_le_one
    linarith
  refine h1.of_forall_sdiff_eq_zero measurableSet_Ioi fun μ hμ => ?_
  have h0 : a m μ = 0 := by
    by_contra h
    exact hμ.2 (hs m μ h)
  simp [h0]

theorem w785497 (n : ℕ) (a a' b : ℕ → ℝ → ℝ≥0)
    (ha : ∀ m, IntegrableOn (fun μ => (a m μ : ℝ) * b m μ / μ) (Set.Ioi 0))
    (ha' : ∀ m, IntegrableOn (fun μ => (a' m μ : ℝ) * b m μ / μ) (Set.Ioi 0)) :
    w081091 n (a + a') b = w081091 n a b + w081091 n a' b := by
  unfold w081091
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_add (ha m) (ha' m)]
  congr 1
  funext μ
  simp only [Pi.add_apply, NNReal.coe_add]
  ring

end w178761

section w090445

variable {sc : w816080}

theorem w431797 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (c : ℝ≥0) (J : w.w514595 sc q a)
    (J' : w.w514595 sc q (c • a)) {X : w131897 → ZMod q} (hX : w369767 X) :
    dist (c • J.Y X) (J'.Y X) ≤ (1 + c) * (10 * √(sc.e * sc.T)) := by
  have h1 := abs_le.1 (w178017.w514595.w099495 w J hX)
  have h2 := abs_le.1 (w178017.w514595.w099495 w J' hX)
  have h3 := abs_le.1 (w178017.w514595.w366186 w J J' hX)
  rw [w202877, w930995] at h2
  rw [w930995] at h3
  have he : 0 < sc.e := sc.w126749
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have hc : (0 : ℝ) ≤ c := c.2
  have hs : (√(sc.e * sc.T)) ^ 2 = sc.e * sc.T := Real.sq_sqrt (by positivity)
  have hR : 0 ≤ (1 + (c : ℝ)) * (10 * √(sc.e * sc.T)) := by positivity
  refine (pow_le_pow_iff_left₀ dist_nonneg hR two_ne_zero).1 ?_
  rw [v758105, w889675, w126598, mul_pow, mul_pow, mul_pow, hs]
  set G := w081091 sc.n a a
  set n1 := w225675 (J.Y X) ^ 2
  set w570428 := w225675 (J'.Y X) ^ 2
  set i := w530770 (J.Y X) (J'.Y X)
  have w456038 : (c : ℝ) ^ 2 * n1 ≤ (c : ℝ) ^ 2 * (G + 100 * sc.e * sc.T) :=
    mul_le_mul_of_nonneg_left (by linarith [h1.2]) (sq_nonneg _)
  have w303567 : (c : ℝ) * ((c : ℝ) * G - 100 * sc.e * sc.T) ≤ (c : ℝ) * i :=
    mul_le_mul_of_nonneg_left (by linarith [h3.1]) hc
  nlinarith [w456038, w303567, h2.2]

theorem w629337 (n : ℕ) (a b b' : ℕ → ℝ → ℝ≥0)
    (hb : ∀ m, IntegrableOn (fun μ => (b m μ : ℝ) * a m μ / μ) (Set.Ioi 0))
    (hb' : ∀ m, IntegrableOn (fun μ => (b' m μ : ℝ) * a m μ / μ) (Set.Ioi 0)) :
    w081091 n a (b + b') = w081091 n a b + w081091 n a b' := by
  rw [w446164, w785497 n b b' a hb hb', w446164 n b a, w446164 n b' a]

theorem w914176 {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0} (w173335 : w.w514595 sc q a) (w961230 : w.w514595 sc q b)
    (J : w.w514595 sc q (a + b)) {X : w131897 → ZMod q} (hX : w369767 X) :
    dist (w173335.Y X ⊞₂ w961230.Y X) (J.Y X) ≤ 30 * √(sc.e * sc.T) := by
  have ia := fun (c : ℕ → ℝ → ℝ≥0) (hc : ∀ m, Measurable (c m)) (hc1 : ∀ m μ, c m μ ≤ 1) =>
    w395155 (a := a) (b := c) w173335.w321324.1 hc w173335.le_one hc1 w173335.supp
  have ib := fun (c : ℕ → ℝ → ℝ≥0) (hc : ∀ m, Measurable (c m)) (hc1 : ∀ m μ, c m μ ≤ 1) =>
    w395155 (a := b) (b := c) w961230.w321324.1 hc w961230.le_one hc1 w961230.supp
  have w571549 : w081091 sc.n (a + b) (a + b) =
      w081091 sc.n a a + w081091 sc.n a b + (w081091 sc.n b a + w081091 sc.n b b) := by
    rw [w785497 _ _ _ _ (ia _ J.w321324.1 J.le_one) (ib _ J.w321324.1 J.le_one),
      w629337 _ _ _ _ (ia _ w173335.w321324.1 w173335.le_one) (ib _ w173335.w321324.1 w173335.le_one),
      w629337 _ _ _ _ (ia _ w961230.w321324.1 w961230.le_one) (ib _ w961230.w321324.1 w961230.le_one)]
  have w505122 : w081091 sc.n (a + b) a = w081091 sc.n a a + w081091 sc.n b a :=
    w785497 _ _ _ _ (ia _ w173335.w321324.1 w173335.le_one) (ib _ w173335.w321324.1 w173335.le_one)
  have w714258 : w081091 sc.n (a + b) b = w081091 sc.n a b + w081091 sc.n b b :=
    w785497 _ _ _ _ (ia _ w961230.w321324.1 w961230.le_one) (ib _ w961230.w321324.1 w961230.le_one)
  have w565120 := w446164 sc.n a b
  have n1 := abs_le.1 (w178017.w514595.w099495 w w173335 hX)
  have w570428 := abs_le.1 (w178017.w514595.w099495 w w961230 hX)
  have w074350 := abs_le.1 (w178017.w514595.w099495 w J hX)
  have w756327 := abs_le.1 (w178017.w514595.w366186 w w173335 w961230 hX)
  have w569442 := abs_le.1 (w178017.w514595.w366186 w J w173335 hX)
  have w897853 := abs_le.1 (w178017.w514595.w366186 w J w961230 hX)
  have w046396 := w828581 (J.Y X) (w173335.Y X) (w961230.Y X)
  have he : 0 < sc.e := sc.w126749
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have hs : (√(sc.e * sc.T)) ^ 2 = sc.e * sc.T := Real.sq_sqrt (by positivity)
  have hR : 0 ≤ 30 * √(sc.e * sc.T) := by positivity
  refine (pow_le_pow_iff_left₀ dist_nonneg hR two_ne_zero).1 ?_
  rw [v758105, w909958, w044525 (w173335.Y X ⊞₂ w961230.Y X), mul_pow, hs]
  linarith [n1.2, w570428.2, w074350.2, w756327.2, w569442.1, w897853.1]

theorem w173653 (hT : w841544 sc) {n : ℝ} (w143865 : 0 ≤ n) (hn : n ≤ sc.T ^ (1 / 1000 : ℝ)) :
    60 * n * √(sc.e * sc.T) ≤ v670591 sc 1 * √n := by
  have w857782 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w735590 : 0 < sc.T := by linarith
  have he : 0 < sc.e := sc.w126749
  have w517172 : n ≤ sc.T := by
    refine hn.trans ?_
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _
  have w904120 : sc.e * sc.T ^ 20 ≤ 1 := by
    have h := hT.2.2
    rw [Real.rpow_neg w735590.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    have hp : 0 < sc.T ^ 20 := by positivity
    calc sc.e * sc.T ^ 20 ≤ (sc.T ^ 20)⁻¹ * sc.T ^ 20 := mul_le_mul_of_nonneg_right h hp.le
      _ = 1 := inv_mul_cancel₀ hp.ne'
  have w798747 : sc.T ^ 5 ≤ sc.T ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have w337467 : sc.e * sc.T ^ 5 ≤ 1 := (mul_le_mul_of_nonneg_left w798747 he.le).trans w904120
  have w036682 : (60 * √n * √(sc.e * sc.T)) ^ 2 ≤ (32 / sc.T) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt w143865, Real.sq_sqrt (by positivity), div_pow]
    rw [le_div_iff₀ (by positivity)]
    have h1 : n * (sc.e * sc.T) * sc.T ^ 2 ≤ sc.e * sc.T ^ 4 := by
      have : n * (sc.e * sc.T) * sc.T ^ 2 = n * (sc.e * sc.T ^ 3) := by ring
      rw [this, show sc.e * sc.T ^ 4 = sc.T * (sc.e * sc.T ^ 3) by ring]
      exact mul_le_mul_of_nonneg_right w517172 (by positivity)
    have h2 : sc.e * sc.T ^ 4 * 100 ≤ 1 := by
      have : sc.e * sc.T ^ 4 * 100 ≤ sc.e * sc.T ^ 4 * sc.T := mul_le_mul_of_nonneg_left w857782 (by positivity)
      have e' : sc.e * sc.T ^ 4 * sc.T = sc.e * sc.T ^ 5 := by ring
      linarith
    nlinarith [h1, h2]
  have hle : 60 * √n * √(sc.e * sc.T) ≤ 32 / sc.T :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 w036682
  have w032394 := w423526.w650363 hT
  have hsn : 0 ≤ √n := Real.sqrt_nonneg n
  calc 60 * n * √(sc.e * sc.T) = √n * (60 * √n * √(sc.e * sc.T)) := by
        linear_combination (-60 * √(sc.e * sc.T)) * Real.mul_self_sqrt w143865
    _ ≤ √n * v670591 sc 1 := mul_le_mul_of_nonneg_left (hle.trans w032394) hsn
    _ = v670591 sc 1 * √n := mul_comm _ _

end w090445

end w920300.w648824.w979314
