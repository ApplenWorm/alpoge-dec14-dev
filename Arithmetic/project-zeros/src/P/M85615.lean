module

public import P.M09523
public import P.M02369
import P.M07535

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784
open Flat (w844658)
open w826420 hiding w107125
variable {V V' : Type} [Fintype V] [Fintype V']

theorem w661398 (y : V → v297605) : w844658 y = w772680 (Set.range y) := by
  simp only [Flat.w844658, w772680, w963258]

section sets
variable {K K' : Set v297605}

theorem w107125 (hK : Bornology.IsBounded K) : Continuous (v928440 K) :=
  w826420.w107125 hK

theorem w809100 (p : v297605) : w772680 {p} = 0 := by
  simp only [w772680, w830884, w853985, zero_div]

private theorem w641193 : w772680 ∅ = 0 := by simp [w772680, w545816]

private theorem w562105 (h : K ⊆ K') (w713276 : K.Nonempty)
    (hK' : Bornology.IsBounded K') : w772680 K ≤ w772680 K' := by
  simpa using w350755 (hK'.subset h) hK' 0 0 fun θ => by
    simpa [w525639] using w655406 h w713276 hK' θ

theorem w849396 (hK : Bornology.IsBounded K) : 0 ≤ w772680 K := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · exact w641193.ge
  · exact (w809100 p).ge.trans (w562105 (by simpa using hp) ⟨p, rfl⟩ hK)

theorem w217900 (h : K ⊆ K') (hK' : Bornology.IsBounded K') : w772680 K ≤ w772680 K' := by
  rcases K.eq_empty_or_nonempty with rfl | w713276
  · exact w641193.le.trans (w849396 hK')
  · exact w562105 h w713276 hK'

theorem w307519 (hK : Bornology.IsBounded K) : w772680 (convexHull ℝ K) = w772680 K := by
  rw [w772680, w772680, w014868 hK]

private theorem w598956 (p q : v297605) : w772680 (Set.range ![p, q]) = dist p q := by
  simp only [w772680, w592932, w636647]; ring

theorem w976448 (hK : Bornology.IsBounded K) {p q : v297605} (hp : p ∈ K) (hq : q ∈ K) :
    dist p q ≤ w772680 K := by
  rw [← w598956]
  exact w217900 (Set.range_subset_iff.2 fun i => by fin_cases i <;> simpa) hK

open Pointwise in
theorem w509988 (hK : Bornology.IsBounded K) (hK' : Bornology.IsBounded K') (h : K.Nonempty)
    (h' : K'.Nonempty) : w772680 (K + K') = w772680 K + w772680 K' := by
  simp only [w772680, w076490 hK hK' h h']
  rw [intervalIntegral.integral_add ((w107125 hK).intervalIntegrable _ _)
    ((w107125 hK').intervalIntegrable _ _), add_div]

open Pointwise in
theorem w651073 (hK : Bornology.IsBounded K) {t : ℝ} (ht : 0 ≤ t) : w772680 (t • K) = t * w772680 K := by
  simp only [w772680, w379297 K ht, intervalIntegral.integral_const_mul]; ring

theorem w268418 (hK' : Bornology.IsBounded K') {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ p ∈ K, ∃ q ∈ K', dist p q ≤ δ) : w772680 K ≤ w772680 K' + Real.pi * δ := by
  rcases K.eq_empty_or_nonempty with rfl | w713276
  · rw [w641193]; exact add_nonneg (w849396 hK') (mul_nonneg Real.pi_pos.le hδ)
  have hK : Bornology.IsBounded K := hK'.cthickening.subset fun p hp =>
    let ⟨q, hq, hd⟩ := h p hp; Metric.mem_cthickening_of_dist_le p q δ K' hq hd
  refine w350755 hK hK' 0 δ fun θ => w202537 w713276 fun p hp => ?_
  obtain ⟨q, hq, hd⟩ := h p hp
  linarith [w756400 θ p q, w004513 hK' hq θ, w525639 θ]

theorem w940279 (hK : Bornology.IsBounded K) (w713276 : K.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset v297605, S.Nonempty ∧ (S : Set v297605) ⊆ K ∧ w772680 K - ε ≤ w772680 S := by
  obtain ⟨t, w858620, htf, hcov⟩ := Metric.finite_approx_of_totallyBounded
    (hK.isCompact_closure.totallyBounded.subset subset_closure) (ε / Real.pi) (by positivity)
  have w305471 : ∀ p ∈ K, ∃ q ∈ (htf.toFinset : Set v297605), dist p q ≤ ε / Real.pi := fun p hp => by
    obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.1 (hcov hp)
    exact ⟨q, by simpa using hq, (Metric.mem_ball.1 hpq).le⟩
  obtain ⟨p, hp⟩ := w713276
  refine ⟨htf.toFinset, ?_, by simpa using w858620, ?_⟩
  · obtain ⟨q, hq, -⟩ := w305471 p hp
    exact ⟨q, by simpa using hq⟩
  · have := w268418 (Finset.finite_toSet _).isBounded (by positivity) w305471
    have e : Real.pi * (ε / Real.pi) = ε := by field_simp
    linarith

end sets

theorem w762423 (y : V → v297605) : w528716 y + w292643 y = w844658 y := by
  rw [w661398, w772680, w528716, w292643, ← add_div, intervalIntegral.integral_add_adjacent_intervals] <;>
    exact (w738403 y).intervalIntegrable _ _

theorem w680041 (y : V → v297605) : 0 ≤ w844658 y := by
  rw [w661398]; exact w849396 (v192681 y)

theorem w451163 (y : V → v297605) (y' : V' → v297605)
    (h : ∀ v, y v ∈ convexHull ℝ (Set.range y')) : w844658 y ≤ w844658 y' := by
  rw [w661398, w661398, ← w307519 (v192681 y')]
  exact w217900 (Set.range_subset_iff.2 h) (isBounded_convexHull.2 (v192681 y'))

theorem w119177 (y : V → v297605) (y' : V' → v297605) (h : Set.range y = Set.range y') :
    w844658 y = w844658 y' := by
  rw [w661398, w661398, h]

theorem w200280 (y : V → v297605) {t : ℝ} (ht : 0 ≤ t) : w844658 (fun v => t • y v) = t * w844658 y := by
  rw [w661398, w661398, ← w651073 (v192681 y) ht, Set.smul_set_range]

theorem w918952 (y : V → v297605) (c : v297605) : w844658 (fun v => y v + c) = w844658 y := by
  cases isEmpty_or_nonempty V
  · exact congrArg w844658 (funext fun v => isEmptyElim v)
  rw [w661398, w661398, w772680, w772680]
  simp only [w769349]
  rw [intervalIntegral.integral_add ((w738403 y).intervalIntegrable _ _)
    ((w214060 c).intervalIntegrable _ _), w853985, add_zero]

theorem w848425 (p : v297605) : w844658 (fun _ : V => p) = 0 := by
  cases isEmpty_or_nonempty V
  · rw [w661398, Set.range_eq_empty, w641193]
  · rw [w661398, Set.range_const, w809100]

theorem w013001 (y y' : V → v297605) {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ v, dist (y v) (y' v) ≤ δ) :
    w844658 y ≤ w844658 y' + Real.pi * δ := by
  rw [w661398, w661398]
  exact w268418 (v192681 y') hδ (by rintro _ ⟨v, rfl⟩; exact ⟨y' v, ⟨v, rfl⟩, h v⟩)

theorem w646768 (p q : v297605) : w844658 ![p, q] = dist p q := by rw [w661398, w598956]

theorem w078744 (p q r : v297605) : w844658 ![p, q, r] = (dist p q + dist q r + dist r p) / 2 := by
  have hc : ∀ d, Continuous fun θ => |w295566 θ d| := fun d => (w214060 d).abs
  have h2 := w767799 (v192681 ![p, q, r])
  simp only [w411134] at h2
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add, intervalIntegral.integral_add,
    w932294, w932294, w932294] at h2
  · rw [w661398, dist_eq_norm, dist_eq_norm, dist_eq_norm]; linarith
  all_goals first
    | exact ((hc _).add (hc _)).intervalIntegrable _ _
    | exact (hc _).intervalIntegrable _ _

private theorem v577448 (a b c d : ℝ) :
    dist (!₂[a, b] : v297605) !₂[c, d] = √((d - b) ^ 2 + (a - c) ^ 2) := by
  rw [dist_eq_norm, w845169]; congr 1; simp; ring

theorem w620537 {a a' c c' L : ℝ} (ha : a ≤ a') (hc : c ≤ c') (hL : 0 ≤ L) :
    w844658 ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] =
      ((a' - a) + (c' - c) + √(L ^ 2 + (a - c) ^ 2) + √(L ^ 2 + (a' - c') ^ 2)) / 2 := by
  have h2 := w795693 (v192681 ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]])
    (-(Real.pi / 2))
  rw [w367564 (b := -(Real.pi / 2) + Real.pi) (by linarith [Real.pi_pos])
      fun θ hθ => w988053 ha hc
        (Real.cos_nonneg_of_mem_Icc ⟨hθ.1, by linarith [hθ.2]⟩),
    w367564 (b := -(Real.pi / 2) + Real.pi + Real.pi) (by linarith [Real.pi_pos])
      fun θ hθ => w122476 ha hc
        (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hθ.1]) (by linarith [hθ.2])),
    w808915, w808915, v577448, v577448,
    show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring] at h2
  rw [w661398]; simp at h2 ⊢; linarith

theorem w172147 {L x : ℝ} (hL : 0 < L) :
    L + x ^ 2 / (2 * L) - x ^ 4 / (8 * L ^ 3) ≤ √(L ^ 2 + x ^ 2) ∧
      √(L ^ 2 + x ^ 2) ≤ L + x ^ 2 / (2 * L) := by
  set r := √(L ^ 2 + x ^ 2)
  have hsq : r ^ 2 = L ^ 2 + x ^ 2 := Real.sq_sqrt (by positivity)
  have hs : 0 ≤ r - L := by nlinarith [Real.sqrt_nonneg (L ^ 2 + x ^ 2), sq_nonneg x]
  have hx : x ^ 2 = 2 * L * (r - L) + (r - L) ^ 2 := by linear_combination -hsq
  constructor
  · have e : x ^ 2 / (2 * L) - x ^ 4 / (8 * L ^ 3) =
        (r - L) - (r - L) ^ 3 / (2 * L ^ 2) - (r - L) ^ 4 / (8 * L ^ 3) := by
      rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, hx]; field_simp; ring
    have : 0 ≤ (r - L) ^ 3 / (2 * L ^ 2) := by positivity
    have : 0 ≤ (r - L) ^ 4 / (8 * L ^ 3) := by positivity
    linarith
  · have : r - L ≤ x ^ 2 / (2 * L) := by
      rw [le_div_iff₀ (by positivity), hx]; nlinarith [sq_nonneg (r - L)]
    linarith

theorem w445381 (k : V → v297605) (i : V) : k i 1 ≤ w528716 k := by
  have := w816378 Real.pi_pos.le (w214060 (k i)) (w738403 k)
    fun θ _ => w859311 k i θ
  rw [w463726] at this
  rw [w528716]; linarith

theorem w951204 (k : V → v297605) (i : V) : -k i 1 ≤ w292643 k := by
  have := w816378 (a := Real.pi) (b := 2 * Real.pi) (by linarith [Real.pi_pos])
    (w214060 (k i))
    (w738403 k) fun θ _ => w859311 k i θ
  rw [w775317] at this
  rw [w292643]; linarith

theorem w787887 [Nonempty V] (k : V → v297605) (c : v297605) :
    w528716 (fun v => k v + c) = w528716 k + c 1 := by
  simp only [w528716, w769349]
  rw [intervalIntegral.integral_add ((w738403 k).intervalIntegrable _ _)
    ((w214060 c).intervalIntegrable _ _), w463726]; ring

theorem w602095 (k : V → v297605) {a a' d : ℝ} (h : ∀ i, a ≤ k i 0 ∧ k i 0 ≤ a' ∧ -d ≤ k i 1)
    (ha : ∃ i, k i 0 = a) (ha' : ∃ i, k i 0 = a') :
    w844658 (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = w528716 k + d + (a' - a) / 2 := by
  obtain ⟨i, hi⟩ := ha
  have w824370 : a ≤ a' := hi ▸ (h i).2.1
  have w974735 : w528716 (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = w528716 k := by
    rw [w528716, w528716, w367564 Real.pi_pos.le fun θ hθ => w910118 k
      (fun i => (h i).2.2) ⟨i, hi⟩ ha' (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)]
  have w800715 : w292643 (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = d + (a' - a) / 2 := by
    rw [w292643, w367564 (a := Real.pi) (b := 2 * Real.pi) (by linarith [Real.pi_pos])
      fun θ hθ => w142719 k h (by
        have := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 hθ.1) (by linarith [hθ.2])
        rw [Real.sin_sub_pi] at this; linarith),
      two_mul, w808915, v577448]
    simp [Real.sqrt_sq_eq_abs, abs_of_nonpos (sub_nonpos.2 w824370)]; ring
  rw [← w762423, w974735, w800715]; ring

theorem w150638 (base : V → v297605) (k : V' → v297605) {ϖ Y H δ : ℝ} (hH : 0 < H) (hϖ : 0 ≤ ϖ)
    (hY : 0 ≤ Y) (hb : ∀ v, base v 1 = 0 ∧ -ϖ ≤ base v 0 ∧ base v 0 ≤ Y) (h0 : ∃ i, k i = 0)
    (hk : ∀ i, k i 0 ≤ 0 ∧ ‖k i‖ ≤ δ) :
    w844658 (fun o : Option V => o.elim !₂[0, H] base) + w528716 k - δ * (Y / H) ^ 2 - δ * (ϖ / H) ≤
      w844658 (Sum.elim base fun i => !₂[0, H] + k i) := by
  obtain ⟨i0, w802658⟩ := h0
  have : Nonempty V' := ⟨i0⟩
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (w802658 ▸ (hk i0).2)
  set A := fun o : Option V => o.elim !₂[0, H] base
  set B := Sum.elim base fun i => !₂[0, H] + k i
  set φ := min (Y / H) (Real.pi / 2)
  set ψ := min (ϖ / H) (Real.pi / 2)
  have hφ : 0 ≤ φ := le_min (by positivity) (by positivity)
  have hψ : 0 ≤ ψ := le_min (by positivity) (by positivity)
  have hφψ : φ ≤ Real.pi - ψ := by
    linarith [min_le_right (Y / H) (Real.pi / 2), min_le_right (ϖ / H) (Real.pi / 2)]
  have mono := w707306 base k !₂[0, H] ⟨i0, w802658⟩
  let f θ := v928440 (Set.range B) θ - v928440 (Set.range A) θ - v928440 (Set.range k) θ
  have hf : Continuous f := ((w738403 B).sub (w738403 A)).sub
    (w738403 k)
  have w674330 := w476637 hφ hf fun θ hθ => show -(δ * (Y / H)) ≤ f θ by
    linarith [mono θ, w982925 hk hθ.1 (hθ.2.trans (min_le_left _ _))
      (hθ.2.trans (min_le_right _ _))]
  have w399631 := w476637 hφψ hf fun θ hθ => show 0 ≤ f θ by
    linarith [w869631 base k !₂[0, H] (θ := θ) fun v =>
      w797063 hH hϖ hY (hb v) hθ.1 hθ.2]
  have w514551 := w476637 (by linarith : Real.pi - ψ ≤ Real.pi) hf fun θ _ =>
    show -δ ≤ f θ by linarith [mono θ, w121629 (fun i => (hk i).2) θ]
  have hi : ∀ a b, IntervalIntegrable f MeasureTheory.volume a b := fun a b =>
    hf.intervalIntegrable a b
  have total : ∫ θ in (0)..Real.pi, f θ = 2 * (w528716 B - w528716 A - w528716 k) := by
    simp only [f, w528716]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_sub] <;> first
      | exact (w738403 _).intervalIntegrable _ _
      | exact ((w738403 _).sub (w738403 _)).intervalIntegrable _ _
      | ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 φ) (hi φ Real.pi),
    ← intervalIntegral.integral_add_adjacent_intervals (hi φ (Real.pi - ψ)) (hi _ Real.pi)] at total
  have low : w292643 A ≤ w292643 B := by
    rw [w292643, w292643]; gcongr
    exact w816378 (by linarith [Real.pi_pos]) (w738403 A)
      (w738403 B) fun θ _ => mono θ
  have e1 : φ * (δ * (Y / H)) ≤ δ * (Y / H) ^ 2 := by
    nlinarith [min_le_left (Y / H) (Real.pi / 2), mul_nonneg hδ (div_nonneg hY hH.le)]
  have e2 : ψ * δ ≤ δ * (ϖ / H) := by nlinarith [min_le_left (ϖ / H) (Real.pi / 2)]
  rw [← w762423 A, ← w762423 B]
  nlinarith

theorem w361229 (y : V → v297605) {u v : V} {H : ℝ} (hu : y u = 0) (w573381 : y v = !₂[0, H])
    (hy : ∀ w, 0 ≤ y w 0 ∧ 0 ≤ y w 1 ∧ y w 1 ≤ H) (b : v297605) (hb : b 0 ≤ 0 ∧ 0 ≤ b 1 ∧ b 1 ≤ H) :
    w844658 (fun o : Option V => o.elim b y) - w844658 y = w844658 ![0, !₂[0, H], b] - H := by
  have e := w316584 y hu w573381 hy b hb
  have key := le_antisymm
    (w078337 (v192681 _) (v192681 _) (v192681 _)
      (v192681 _) fun θ => (e θ).le)
    (w078337 (v192681 _) (v192681 _) (v192681 _)
      (v192681 _) fun θ => (e θ).ge)
  have hH : 0 ≤ H := by simpa [w573381] using (hy v).2.1
  have hE : w844658 ![(0 : v297605), !₂[0, H]] = H := by
    rw [w646768, dist_comm, dist_zero_right, w845169]; simp [Real.sqrt_sq hH]
  rw [w661398, w661398, w661398, key, ← w661398 ![(0 : v297605), !₂[0, H]], hE]

theorem w732022 (F : Flat) (h : F.w735106) : ∃ G : Flat, G.w735106 ∧
    ∀ x : w048932 v297605, G.val x = F.val { x with y := fun v => !₂[x.y v 0, -x.y v 1] } := by
  let r : v297605 → v297605 := fun p => !₂[p 0, -p 1]
  have hr : ∀ p q, dist (r p) (r q) = dist p q := fun p q => by
    rw [v577448, dist_eq_norm, w845169]; congr 1; simp; ring
  have hs : ∀ (t : ℝ) (p : v297605), r (t • p) = t • r p := fun t p => by
    ext i; fin_cases i <;> simp [r]
  refine ⟨⟨F.tov412880.v663963 r, fun p q => by rw [v412880.w153851, F.w749239, hr]⟩, fun x t ht => ?_,
    fun x => rfl⟩
  change F.val _ = t * F.val _
  simp only [Function.comp_def, hs]
  exact h { x with y := fun v => r (x.y v) } t ht

end w357961.v174784
