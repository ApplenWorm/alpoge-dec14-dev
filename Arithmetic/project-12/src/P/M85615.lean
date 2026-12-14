module

public import P.M09523
public import P.M02369
import P.M07535

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784
open Flat (w844658)
variable {V V' : Type} [Fintype V] [Fintype V']

theorem w661398 (y : V → v297605) : w844658 y = w772680 (Set.range y) := by
  simp only [w844658, w772680, w826420.w963258]

theorem w762423 (y : V → v297605) : w528716 y + w292643 y = w844658 y := by
  have hc := w826420.w738403 y
  rw [w661398, w528716, w292643, w772680, ← add_div,
    intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]

section sets
variable {K K' : Set v297605}

theorem w107125 (hK : Bornology.IsBounded K) : Continuous (v928440 K) := w826420.w107125 hK

theorem w809100 (p : v297605) : w772680 {p} = 0 := by
  simp only [w772680, w826420.w830884, w826420.w853985, zero_div]

private theorem w641193 : w772680 ∅ = 0 := by simp [w772680, w826420.w545816]

private theorem w562105 (h : K ⊆ K') (w713276 : K.Nonempty) (hK' : Bornology.IsBounded K') :
    w772680 K ≤ w772680 K' := by
  simpa using w826420.w350755 (hK'.subset h) hK' 0 0 fun θ => by
    simpa [w826420.w525639] using w826420.w655406 h w713276 hK' θ

theorem w849396 (hK : Bornology.IsBounded K) : 0 ≤ w772680 K := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · exact w641193.ge
  · exact w809100 p ▸ w562105 (Set.singleton_subset_iff.2 hp) (Set.singleton_nonempty p) hK

theorem w217900 (h : K ⊆ K') (hK' : Bornology.IsBounded K') : w772680 K ≤ w772680 K' := by
  rcases K.eq_empty_or_nonempty with rfl | w713276
  · exact w641193 ▸ w849396 hK'
  · exact w562105 h w713276 hK'

theorem w307519 (hK : Bornology.IsBounded K) : w772680 (convexHull ℝ K) = w772680 K := by
  rw [w772680, w772680, w826420.w014868 hK]

private theorem w598956 (p q : v297605) : w772680 (Set.range ![p, q]) = dist p q := by
  simp only [w772680, w826420.w592932, w826420.w636647]
  ring

theorem w976448 (hK : Bornology.IsBounded K) {p q : v297605} (hp : p ∈ K) (hq : q ∈ K) : dist p q ≤ w772680 K := by
  rw [← w598956]
  refine w217900 ?_ hK
  rintro _ ⟨i, rfl⟩
  fin_cases i
  exacts [hp, hq]

open Pointwise in
theorem w509988 (hK : Bornology.IsBounded K) (hK' : Bornology.IsBounded K') (h : K.Nonempty) (h' : K'.Nonempty) :
    w772680 (K + K') = w772680 K + w772680 K' := by
  simp only [w772680, w826420.w076490 hK hK' h h']
  rw [intervalIntegral.integral_add ((w107125 hK).intervalIntegrable _ _)
    ((w107125 hK').intervalIntegrable _ _), add_div]

open Pointwise in
theorem w651073 (hK : Bornology.IsBounded K) {t : ℝ} (ht : 0 ≤ t) : w772680 (t • K) = t * w772680 K := by
  have _ := hK
  simp only [w772680, w826420.w379297 K ht, intervalIntegral.integral_const_mul, mul_div_assoc]

theorem w268418 (hK' : Bornology.IsBounded K') {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ p ∈ K, ∃ q ∈ K', dist p q ≤ δ) :
    w772680 K ≤ w772680 K' + Real.pi * δ := by
  rcases K.eq_empty_or_nonempty with rfl | w713276
  · exact w641193 ▸ add_nonneg (w849396 hK') (mul_nonneg Real.pi_pos.le hδ)
  have hK : Bornology.IsBounded K := (hK'.cthickening (δ := δ)).subset fun p hp =>
    let ⟨q, hq, hpq⟩ := h p hp
    Metric.mem_cthickening_of_dist_le p q δ K' hq hpq
  refine w826420.w350755 hK hK' 0 δ fun θ => w826420.w202537 w713276 fun p hp => ?_
  obtain ⟨q, hq, hpq⟩ := h p hp
  rw [w826420.w525639]
  linarith [w826420.w756400 θ p q, w826420.w004513 hK' hq θ]

theorem w940279 (hK : Bornology.IsBounded K) (w713276 : K.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset v297605, S.Nonempty ∧ (S : Set v297605) ⊆ K ∧ w772680 K - ε ≤ w772680 S := by
  have w802162 : TotallyBounded K := hK.isCompact_closure.totallyBounded.subset subset_closure
  have hδ : 0 < ε / Real.pi := div_pos hε Real.pi_pos
  obtain ⟨S, hSK, hfin, hcover⟩ := Metric.finite_approx_of_totallyBounded w802162 _ hδ
  have w752278 : ∀ p ∈ K, ∃ q ∈ S, dist p q ≤ ε / Real.pi := fun p hp => by
    obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.1 (hcover hp)
    exact ⟨q, hq, (Metric.mem_ball.1 hpq).le⟩
  lift S to Finset v297605 using hfin
  obtain ⟨p, hp⟩ := w713276
  obtain ⟨q, hq, -⟩ := w752278 p hp
  refine ⟨S, ⟨q, hq⟩, hSK, ?_⟩
  have h := w268418 S.finite_toSet.isBounded hδ.le w752278
  rw [mul_div_cancel₀ _ Real.pi_ne_zero] at h
  linarith

end sets

theorem w680041 (y : V → v297605) : 0 ≤ w844658 y := w661398 y ▸ w849396 (w826420.v192681 y)

theorem w451163 (y : V → v297605) (y' : V' → v297605) (h : ∀ v, y v ∈ convexHull ℝ (Set.range y')) :
    w844658 y ≤ w844658 y' := by
  rw [w661398, w661398, ← w307519 (w826420.v192681 y')]
  exact w217900 (Set.range_subset_iff.2 h) (isBounded_convexHull.2 (w826420.v192681 y'))

theorem w119177 (y : V → v297605) (y' : V' → v297605) (h : Set.range y = Set.range y') : w844658 y = w844658 y' := by
  rw [w661398, w661398, h]

theorem w200280 (y : V → v297605) {t : ℝ} (ht : 0 ≤ t) : w844658 (fun v => t • y v) = t * w844658 y := by
  rw [w661398, w661398, ← w651073 (w826420.v192681 y) ht, Set.smul_set_range]

theorem w918952 (y : V → v297605) (c : v297605) : w844658 (fun v => y v + c) = w844658 y := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact w119177 _ _ (by rw [Set.range_eq_empty, Set.range_eq_empty])
  simp only [w661398, w772680, w826420.w769349]
  rw [intervalIntegral.integral_add ((w826420.w738403 y).intervalIntegrable _ _)
    ((w826420.w214060 c).intervalIntegrable _ _), w826420.w853985, add_zero]

theorem w848425 (p : v297605) : w844658 (fun _ : V => p) = 0 := by
  refine le_antisymm ?_ (w680041 _)
  rw [w661398, ← w809100 p]
  exact w217900 Set.range_const_subset Bornology.isBounded_singleton

theorem w013001 (y y' : V → v297605) {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ v, dist (y v) (y' v) ≤ δ) :
    w844658 y ≤ w844658 y' + Real.pi * δ := by
  rw [w661398, w661398]
  refine w268418 (w826420.v192681 y') hδ ?_
  rintro _ ⟨v, rfl⟩
  exact ⟨y' v, ⟨v, rfl⟩, h v⟩

theorem w646768 (p q : v297605) : w844658 ![p, q] = dist p q := by rw [w661398, w598956]

theorem w078744 (p q r : v297605) : w844658 ![p, q, r] = (dist p q + dist q r + dist r p) / 2 := by
  have hint : ∀ d : v297605, IntervalIntegrable (fun θ => |w295566 θ d|) MeasureTheory.volume 0 (0 + Real.pi) :=
    fun d => (w826420.w214060 d).abs.intervalIntegrable _ _
  have h := w826420.w767799 (w826420.v192681 ![p, q, r])
  simp only [w826420.w411134] at h
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add ((hint _).add (hint _)) (hint _),
    intervalIntegral.integral_add (hint _) (hint _), w826420.w932294, w826420.w932294,
    w826420.w932294] at h
  rw [w661398, dist_eq_norm, dist_eq_norm, dist_eq_norm]
  linarith

private theorem v577448 (a b c d : ℝ) : dist (!₂[a, b] : v297605) !₂[c, d] = √((d - b) ^ 2 + (a - c) ^ 2) := by
  rw [dist_eq_norm, w826420.w845169]
  congr 1
  simp; ring

theorem w620537 {a a' c c' L : ℝ} (ha : a ≤ a') (hc : c ≤ c') (hL : 0 ≤ L) :
    w844658 ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] =
      ((a' - a) + (c' - c) + √(L ^ 2 + (a - c) ^ 2) + √(L ^ 2 + (a' - c') ^ 2)) / 2 := by
  have _ := hL
  have hπ := Real.pi_pos
  have h := w826420.w795693 (w826420.v192681 ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]]) (-(Real.pi / 2))
  rw [w826420.w367564 (by linarith) fun θ hθ => w826420.w988053 (L := L) ha hc
      (Real.cos_nonneg_of_mem_Icc ⟨hθ.1, by linarith [hθ.2]⟩),
    w826420.w367564 (by linarith) fun θ hθ => w826420.w122476 (L := L) ha hc
      (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hθ.1]) (by linarith [hθ.2])),
    w826420.w808915, w826420.w808915, v577448, v577448, Real.sin_add_pi, Real.cos_add_pi] at h
  simp only [Real.sin_neg, Real.cos_neg, Real.sin_pi_div_two, Real.cos_pi_div_two, sub_zero,
    Matrix.cons_val_zero] at h
  rw [w661398]
  linarith

theorem w172147 {L x : ℝ} (hL : 0 < L) :
    L + x ^ 2 / (2 * L) - x ^ 4 / (8 * L ^ 3) ≤ √(L ^ 2 + x ^ 2) ∧ √(L ^ 2 + x ^ 2) ≤ L + x ^ 2 / (2 * L) := by
  obtain ⟨s, hs⟩ : ∃ s, √(L ^ 2 + x ^ 2) = L + s := ⟨√(L ^ 2 + x ^ 2) - L, by ring⟩
  have hs0 : 0 ≤ s := by
    have : L ≤ √(L ^ 2 + x ^ 2) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg x])
    linarith
  have hx : x ^ 2 = 2 * L * s + s ^ 2 := by
    have := Real.sq_sqrt (by positivity : 0 ≤ L ^ 2 + x ^ 2)
    rw [hs] at this
    linarith
  have w157548 : x ^ 2 / (2 * L) = s + s ^ 2 / (2 * L) := by rw [hx]; field_simp
  have w220781 : 0 ≤ s ^ 2 / (2 * L) := by positivity
  have w098009 : x ^ 4 / (8 * L ^ 3) = (x ^ 2 / (2 * L)) ^ 2 / (2 * L) := by field_simp; ring
  have hsq : s ^ 2 / (2 * L) ≤ (x ^ 2 / (2 * L)) ^ 2 / (2 * L) := by
    gcongr
    linarith
  rw [hs, w098009]
  constructor <;> linarith

theorem w445381 (k : V → v297605) (i : V) : k i 1 ≤ w528716 k := by
  have h := w826420.w816378 Real.pi_pos.le (w826420.w214060 (k i)) (w826420.w738403 k)
    fun θ _ => w826420.w859311 k i θ
  rw [w826420.w463726] at h
  unfold w528716
  linarith

theorem w951204 (k : V → v297605) (i : V) : -k i 1 ≤ w292643 k := by
  have h := w826420.w816378 (a := Real.pi) (b := 2 * Real.pi) (by linarith [Real.pi_pos])
    (w826420.w214060 (k i)) (w826420.w738403 k) fun θ _ => w826420.w859311 k i θ
  rw [w826420.w775317] at h
  unfold w292643
  linarith

theorem w787887 [Nonempty V] (k : V → v297605) (c : v297605) : w528716 (fun v => k v + c) = w528716 k + c 1 := by
  simp only [w528716, w826420.w769349]
  rw [intervalIntegral.integral_add ((w826420.w738403 k).intervalIntegrable _ _)
    ((w826420.w214060 c).intervalIntegrable _ _), w826420.w463726]
  ring

theorem w602095 (k : V → v297605) {a a' d : ℝ} (h : ∀ i, a ≤ k i 0 ∧ k i 0 ≤ a' ∧ -d ≤ k i 1) (ha : ∃ i, k i 0 = a)
    (ha' : ∃ i, k i 0 = a') :
    w844658 (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = w528716 k + d + (a' - a) / 2 := by
  have hπ := Real.pi_pos
  have w824370 : a ≤ a' := (h ha.choose).1.trans (h ha.choose).2.1
  have w974735 : w528716 (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = w528716 k := by
    rw [w528716, w528716, w826420.w367564 hπ.le fun θ hθ => w826420.w910118 k (fun i => (h i).2.2) ha ha'
      (Real.sin_nonneg_of_mem_Icc hθ)]
  have w800715 : w292643 (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = d + (a' - a) / 2 := by
    have w841675 : ∀ θ ∈ Set.Icc Real.pi (Real.pi + Real.pi), Real.sin θ ≤ 0 := fun θ hθ => by
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := θ - Real.pi) (by linarith [hθ.1]) (by linarith [hθ.2])
      rwa [Real.sin_sub_pi, neg_nonneg] at this
    rw [w292643, two_mul Real.pi, w826420.w367564 (by linarith) fun θ hθ => w826420.w142719 k h (w841675 θ hθ),
      w826420.w808915, v577448, sub_self, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs,
      abs_of_nonpos (sub_nonpos.2 w824370)]
    simp; ring
  rw [← w762423, w974735, w800715, add_assoc]

theorem w150638 (base : V → v297605) (k : V' → v297605) {ϖ Y H δ : ℝ} (hH : 0 < H) (hϖ : 0 ≤ ϖ) (hY : 0 ≤ Y)
    (hb : ∀ v, base v 1 = 0 ∧ -ϖ ≤ base v 0 ∧ base v 0 ≤ Y) (h0 : ∃ i, k i = 0)
    (hk : ∀ i, k i 0 ≤ 0 ∧ ‖k i‖ ≤ δ) :
    w844658 (fun o : Option V => o.elim !₂[0, H] base) + w528716 k - δ * (Y / H) ^ 2 - δ * (ϖ / H) ≤
      w844658 (Sum.elim base fun i => !₂[0, H] + k i) := by
  have w713276 : Nonempty V' := ⟨h0.choose⟩
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hk h0.choose).2
  have hπ := Real.pi_div_two_pos
  have hmono := w826420.w707306 base k !₂[0, H] h0
  set A : Option V → v297605 := fun o => o.elim !₂[0, H] base with hA
  set B : V ⊕ V' → v297605 := Sum.elim base fun i => !₂[0, H] + k i with hB
  set f : ℝ → ℝ := fun θ => v928440 (Set.range B) θ - v928440 (Set.range A) θ - v928440 (Set.range k) θ with hf
  have w970366 := w826420.w738403 A
  have w536415 := w826420.w738403 B
  have w960916 := w826420.w738403 k
  have hcf : Continuous f := (w536415.fun_sub w970366).fun_sub w960916
  set φ := min (Y / H) (Real.pi / 2) with hφ
  set ψ := min (ϖ / H) (Real.pi / 2) with hψ
  have w018247 : 0 ≤ φ := le_min (div_nonneg hY hH.le) hπ.le
  have w774950 : 0 ≤ ψ := le_min (div_nonneg hϖ hH.le) hπ.le
  have hφ1 : φ ≤ Y / H := min_le_left _ _
  have w368949 : ψ ≤ ϖ / H := min_le_left _ _
  have hφ2 : φ ≤ Real.pi / 2 := min_le_right _ _
  have w100110 : ψ ≤ Real.pi / 2 := min_le_right _ _
  have w540366 := w826420.w476637 (c := -(δ * (Y / H))) w018247 hcf fun θ hθ => by
    linarith [hmono θ, w826420.w982925 hk hθ.1 (hθ.2.trans hφ1) (hθ.2.trans hφ2)]
  have w673986 := w826420.w476637 (a := φ) (b := Real.pi - ψ) (c := 0) (by linarith) hcf fun θ hθ => by
    linarith [w826420.w869631 base k !₂[0, H] fun v => w826420.w797063 hH hϖ hY (hb v) hθ.1 hθ.2]
  have w836943 := w826420.w476637 (a := Real.pi - ψ) (b := Real.pi) (c := -δ) (by linarith) hcf fun θ _ => by
    linarith [hmono θ, w826420.w121629 (fun i => (hk i).2) θ]
  have hsum : ∫ θ in (0 : ℝ)..Real.pi, f θ = 2 * (w528716 B - w528716 A - w528716 k) := by
    rw [intervalIntegral.integral_sub ((w536415.fun_sub w970366).intervalIntegrable _ _) (w960916.intervalIntegrable _ _),
      intervalIntegral.integral_sub (w536415.intervalIntegrable _ _) (w970366.intervalIntegrable _ _), w528716, w528716, w528716]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcf.intervalIntegrable 0 φ) (hcf.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (hcf.intervalIntegrable φ (Real.pi - ψ))
      (hcf.intervalIntegrable _ _)] at hsum
  have w800715 : w292643 A ≤ w292643 B :=
    div_le_div_of_nonneg_right (w826420.w816378 (by linarith) w970366 w536415 fun θ _ => hmono θ) zero_le_two
  have e1 : φ * (δ * (Y / H)) ≤ Y / H * (δ * (Y / H)) :=
    mul_le_mul_of_nonneg_right hφ1 (mul_nonneg hδ (w018247.trans hφ1))
  have e2 : ψ * δ ≤ ϖ / H * δ := mul_le_mul_of_nonneg_right w368949 hδ
  have w694113 : 0 ≤ φ * (δ * (Y / H)) := mul_nonneg w018247 (mul_nonneg hδ (w018247.trans hφ1))
  have w033666 : 0 ≤ ψ * δ := mul_nonneg w774950 hδ
  rw [← w762423, ← w762423]
  linarith

theorem w361229 (y : V → v297605) {u v : V} {H : ℝ} (hu : y u = 0) (w573381 : y v = !₂[0, H])
    (hy : ∀ w, 0 ≤ y w 0 ∧ 0 ≤ y w 1 ∧ y w 1 ≤ H) (b : v297605) (hb : b 0 ≤ 0 ∧ 0 ≤ b 1 ∧ b 1 ≤ H) :
    w844658 (fun o : Option V => o.elim b y) - w844658 y = w844658 ![0, !₂[0, H], b] - H := by
  have w107963 : w844658 ![0, !₂[0, H]] = H := by
    rw [w646768, dist_zero_left, w826420.w845169]
    simpa using Real.sqrt_sq (hb.2.1.trans hb.2.2)
  have h := w826420.w316584 y hu w573381 hy b hb
  conv_rhs => enter [2]; rw [← w107963]
  simp only [w661398]
  exact le_antisymm
    (w826420.w078337 (w826420.v192681 _) (w826420.v192681 _) (w826420.v192681 _)
      (w826420.v192681 _) fun θ => (h θ).le)
    (w826420.w078337 (w826420.v192681 _) (w826420.v192681 _) (w826420.v192681 _)
      (w826420.v192681 _) fun θ => (h θ).ge)

theorem w732022 (F : Flat) (h : F.w735106) : ∃ G : Flat, G.w735106 ∧
    ∀ x : w048932 v297605, G.val x = F.val { x with y := fun v => !₂[x.y v 0, -x.y v 1] } := by
  let σ : v297605 → v297605 := fun p => !₂[p 0, -p 1]
  have hdist : ∀ p q, dist (σ p) (σ q) = dist p q := fun p q => by
    rw [v577448, dist_eq_norm, w826420.w845169, PiLp.sub_apply, PiLp.sub_apply]
    congr 1
    ring
  have w239453 : ∀ (t : ℝ) p, σ (t • p) = t • σ p := fun t p => by
    ext i
    fin_cases i <;> simp [σ]
  refine ⟨⟨F.tov412880.v663963 σ, fun p q => by rw [v412880.w153851, F.w749239, hdist]⟩, fun x t ht => ?_, fun _ => rfl⟩
  have hx := h { x with y := fun v => σ (x.y v) } t ht
  simp only [← w239453] at hx
  exact hx

end w357961.v174784
