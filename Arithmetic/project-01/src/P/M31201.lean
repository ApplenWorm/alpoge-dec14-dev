import P.M94968
import P.M03977

set_option autoImplicit false
noncomputable section
open Filter Topology Asymptotics Metric Finset
namespace w675311.w776185
namespace w771673

theorem w689472 {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ} {T U U' : A} (h : w409929 n T) (a : U * U' = 1) (b : U' * U = 1) :
    w409929 n (U * T * U') := by
  have c : SemiconjBy U T (U * T * U') := by rw [SemiconjBy, mul_assoc (U * T), b, mul_one]
  have d : ∀ q : Polynomial ℂ, Polynomial.aeval (U * T * U') q * U = U * Polynomial.aeval T q := fun q => by
    rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, sum_mul, mul_sum]
    exact sum_congr rfl fun i _ => by rw [smul_mul_assoc, mul_smul_comm, (c.pow_right i).eq]
  unfold w409929 at h ⊢
  rw [← mul_one (Polynomial.aeval _ _), ← a, ← mul_assoc, d, h, mul_zero, zero_mul]

theorem w541217 (L : w580170) {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ} {T X : A} (h : w409929 n T) (w : w654877 T X (-2)) (k : ℕ) :
    (1 - w392085 n (k + 1) T) * X * w392085 n (k + 1) T = X * v780494 n k T ∧ v780494 n k T * X * w392085 n k T = v780494 n k T * X := by
  obtain ⟨o, -, -, -, -, -, m, -⟩ := (L A n T).2.2.1 h
  obtain ⟨m0, m1, -⟩ := m X w
  have r : Or (v780494 n k T) (w392085 n k T) := w775305 o k
  have e : w392085 n (k + 1) T = w392085 n k T + v780494 n k T := sum_range_succ _ _
  have a : w392085 n (k + 1) T * X = X * w392085 n k T := by
    rw [w392085, w392085, sum_range_succ', add_mul, m0, add_zero, sum_mul, mul_sum]
    exact sum_congr rfl fun j _ => m1 j
  rw [e] at a ⊢
  constructor
  · linear_combination (norm := noncomm_ring) -a * (w392085 n k T + v780494 n k T) - X * r.w857780 - X * r.w539019
  · linear_combination (norm := noncomm_ring) -v780494 n k T * a + r.w567507 * X + r.pp * X

variable {B A : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [CStarAlgebra A] {n : ℕ} {O : Set B} {N U U' : B → A}
  {θ : B → B →ₗ[ℂ] A} {s : B}

theorem w568739 {T X : A} (h : star T = T) (w : w654877 T X (-2)) : w654877 T (star X) 2 := by
  have := congrArg star w
  rw [star_sub, star_mul, star_mul, h, star_smul, star_neg, star_ofNat, neg_smul] at this
  unfold w654877
  rw [← neg_inj, ← this, neg_sub]

theorem w898373 (L : w580170) {T : A} (h : star T = T) : (∀ k, star (v780494 n k T) = v780494 n k T) ∧ star (v458770 n T) = v458770 n T :=
  (L A n T).2.1 (fun x x' => star x = x') T (star_one _) h
    (fun x x' y y' a b => ⟨by rw [star_add, a, b], by rw [star_mul, a, b]⟩)
    fun c x x' a => by rw [star_smul, a, Complex.star_def, Complex.conj_ofReal]

theorem w340776 (h : w836993 w885145 n O N θ U U') (hs : s ∈ O) :
    w836993 w885145 n O N θ (fun t => U' s * U t) fun t => U' t * U s := by
  refine ⟨h.isOpen, h.w779923, h.wt, fun t ht => ⟨?_, ?_⟩, fun r hr t ht => ?_, fun r hr => ?_⟩
  · linear_combination (norm := noncomm_ring) U' s * (h.inv t ht).1 * U s + (h.inv s hs).2
  · linear_combination (norm := noncomm_ring) U' t * (h.inv s hs).1 * U t + (h.inv t ht).2
  · simp only [star_mul]
    linear_combination (norm := noncomm_ring) star (U s) * h.flat r hr t ht * U s
  · refine (((ContinuousLinearMap.mulLeftRight ℂ A (U' s) (U s)).isBigO_comp _ _).trans_isLittleO (h.deriv r hr)).congr_left
      fun t => ?_
    simp only [ContinuousLinearMap.mulLeftRight_apply, two_smul]
    noncomm_ring

theorem w727026 (h : w836993 w885145 n O N θ U U') : ∃ (θ₁ : B → B →ₗ[ℂ] A) (θ₂ : B → B →ₗ⋆[ℂ] A),
    (∀ t v, θ₁ t v = U t * θ t v * U' t) ∧ (∀ t v, θ₂ t v = -(U t * star (θ t v) * U' t)) ∧
      w492574 n O (fun t => U t * N t * U' t) θ₁ θ₂ := by
  have w391106 : ∀ t ∈ O, ∀ (X : A) (c : ℂ), w654877 (N t) X c → w654877 (U t * N t * U' t) (U t * X * U' t) c := fun t ht X c w => by
    unfold w654877 at w ⊢
    rw [← smul_mul_assoc, ← mul_smul_comm, ← w]
    linear_combination (norm := noncomm_ring) U t * N t * (h.inv t ht).2 * X * U' t - U t * X * (h.inv t ht).2 * N t * U' t
  refine ⟨fun t => (LinearMap.mulLeftRight ℂ (U t, U' t)).comp (θ t), fun t => ⟨⟨fun v => -(U t * star (θ t v) * U' t),
    fun v w => by rw [map_add, star_add]; noncomm_ring⟩, fun c v => by simp⟩, fun _ _ => rfl, fun _ _ => rfl, h.isOpen,
    fun t ht => w689472 (h.w779923 t ht).1 (h.inv t ht).1 (h.inv t ht).2, fun t ht v => ⟨w391106 t ht _ _ (h.wt t ht v), ?_⟩,
    fun r hr => (h.deriv r hr).congr_left fun t => ?_⟩
  · have := w391106 t ht _ _ (w568739 (h.w779923 t ht).2 (h.wt t ht v))
    change w654877 _ (-(U t * star (θ t v) * U' t)) 2
    unfold w654877 at this ⊢
    rw [smul_neg, ← this]
    noncomm_ring
  · change _ = _ - (2 : ℂ) • (U r * θ r (t - r) * U' r + -(U r * star (θ r (t - r)) * U' r))
    congr 2
    noncomm_ring

theorem v537254 [FiniteDimensional ℂ B] (w836701 : w237326) (L : w580170) (fd : w650347) (w552813 : w120820)
    (h : w836993 w885145 n O N θ U U') (hs : s ∈ O) (u1 : U s = 1) (w780697 : U' s = 1) : ∃ X Z : B → A, X s = 1 ∧ Z s = 1 ∧
    (∀ v, w608761 (fun t => Z t * θ t v * X t) s) ∧
    (∀ᶠ t in 𝓝 s, Z t * X t = 1 ∧ X t * Z t = 1 ∧ Z t * v780494 n 0 (N t) = v780494 n 0 (N s) * U t * v780494 n 0 (N t)) ∧
    w363707 s 3 fun t => star (X t) * X t - (1 + (θ s (t - s) * star (θ s (t - s)) - star (θ s (t - s)) * θ s (t - s))) := by
  obtain ⟨θ₁, θ₂, e1, e2, mv⟩ := w727026 h
  have w234606 := fun t ht => (L A n _).2.2.1 (mv.w779923 t ht)
  have w900349 := fun t ht => (L A n _).2.2.1 (h.w779923 t ht).1
  have w334231 := fun k => fd B A n O _ θ₁ θ₂ mv k
  choose G w400965 w979360 G2 using fun k => w552813 B A O (fun t => w392085 n k (U t * N t * U' t)) θ₁ θ₂ h.isOpen
    (fun t ht => (w775305 (w234606 t ht).1 k).w857780) (w334231 k) s hs
  have w728977 := w802749 (s := s) (θ s)
  have w289015 : ∀ k, w363707 s 1 fun t => w392085 n k (U t * N t * U' t) - w392085 n k (N s) := fun k => by
    have := w291038 (w334231 k s hs).isBigO
    simp only [e1, e2, u1, w780697, one_mul, mul_one] at this
    exact (this.add (((w728977.v510590 _).v054026 _).add ((w728977.star.v480196.v510590 _).v054026 _))).eq fun _ => (sub_add_cancel _ _).symm
  simp only [e1, u1, w780697, one_mul, mul_one] at w400965 w979360 G2
  have w327731 : ∀ k, ∀ᶠ t in 𝓝 s, DifferentiableAt ℂ (G k) t ∧ DifferentiableAt ℂ (fderiv ℂ (G k)) t := fun k => by
    obtain ⟨W, w247127, w187560, w850106⟩ := _root_.eventually_nhds_iff.1 (G2 k)
    have c := w836701 B A (G k) W w187560 fun t ht => (w247127 t ht).1.differentiableWithinAt
    exact mem_of_superset (w187560.mem_nhds w850106) fun t ht => ⟨(w247127 t ht).1,
      ((c.contDiffAt (w187560.mem_nhds ht)).fderiv_right (m := 1) (show ((1 + 1 : ℕ∞) : WithTop ℕ∞) ≤ _ from WithTop.coe_le_coe.2 le_top)).differentiableAt one_ne_zero⟩
  have w276529 : ∀ k, w363707 s 2 fun t => G k t - w392085 n k (N s) - (1 - w392085 n k (N s)) * θ s (t - s) * w392085 n k (N s) := fun k =>
    (w021158 ((w327731 k).mono fun _ a => a.1) (w327731 k).self_of_nhds.2).eq fun t => by rw [w400965, w979360]
  have sc : ∀ k (T : A), w392085 n (k + 1) T = w392085 n k T + v780494 n k T := fun k T => sum_range_succ _ _
  have w927073 : ∀ k, Or (v780494 n k (N s)) (w392085 n k (N s)) := w775305 (w900349 s hs).1
  have hat : ∀ t ∈ O, ∀ k, v780494 n k (U t * N t * U' t) = U t * v780494 n k (N t) * U' t := fun t ht k => by
    rw [← ((L A n (N t)).1 (U t * N t * U' t) (U t) (by rw [mul_assoc, (h.inv t ht).2, mul_one])).1 k,
      mul_assoc _ (U t) (U' t), (h.inv t ht).1, mul_one]
  have ev := h.isOpen.eventually_mem hs
  have w580566 : ∀ t ∈ O, ∀ k, Or (v780494 n k (U t * N t * U' t)) (w392085 n k (U t * N t * U' t)) := fun t ht => w775305 (w234606 t ht).1
  have gp : ∀ k, ∀ᶠ t in 𝓝 s, w997872 (G k t) (w392085 n k (U t * N t * U' t)) (w392085 n k (N s)) := fun k =>
    (G2 k).mono fun t a => ⟨a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1⟩
  have w283160 := fun k => ((gp k).and ((gp (k + 1)).and ev)).mono fun t c =>
    w683382 (G₁ := G (k + 1) t) (w927073 k) (w580566 t c.2.2 k) c.1 (by rw [← sc, ← sc]; exact c.2.1)
  have al := (eventually_all_finset (range (n + 1))).2 fun k _ => w283160 k
  obtain ⟨sp, sσ⟩ := w898373 (n := n) L (h.w779923 s hs).2
  have fl : ∀ t ∈ O, ∀ k, v458770 n (N s) * v780494 n k (U t * N t * U' t) = (-1 : ℂ) ^ k • (star (U' t) * v780494 n k (N t) * U' t) :=
    fun t ht k => by
      have := h.flat s hs t ht
      rw [w780697, star_one, one_mul, mul_one] at this
      rw [← this, hat t ht, ← smul_mul_assoc, ← mul_smul_comm, ← (w900349 t ht).2.2.2.2.2.1 k]
      linear_combination (norm := noncomm_ring) star (U' t) * v458770 n (N t) * (h.inv t ht).2 * v780494 n k (N t) * U' t
  have cm : ∀ X, N s * X = X * N s → _ := (L A n (N s)).1 (N s)
  have cp : ∀ k, v458770 n (N s) * v780494 n k (N s) = v780494 n k (N s) * v458770 n (N s) := fun k => (cm _ ((cm _ rfl).1 k).symm).2
  refine ⟨fun t => ∑ k ∈ range (n + 1), v780494 n k (N t) * (U' t * G (k + 1) t) * v780494 n k (N s),
    fun t => ∑ k ∈ range (n + 1), v780494 n k (N s) * ((1 - G k t) * U t) * v780494 n k (N t), ?_, ?_, fun v => ?_, ?_, ?_⟩
  · refine (sum_congr rfl fun k _ => ?_).trans (w900349 s hs).2.2.1
    rw [w780697, one_mul, w400965, sc, mul_add, (w927073 k).w567507, zero_add, (w927073 k).pp, (w927073 k).pp]
  · refine (sum_congr rfl fun k _ => ?_).trans (w900349 s hs).2.2.1
    rw [u1, mul_one, w400965, mul_sub, (w927073 k).w567507, sub_zero, mul_one, (w927073 k).pp]
  · have e : (fun t => (∑ k ∈ range (n + 1), v780494 n k (N s) * ((1 - G k t) * U t) * v780494 n k (N t)) * θ t v *
        ∑ k ∈ range (n + 1), v780494 n k (N t) * (U' t * G (k + 1) t) * v780494 n k (N s)) =ᶠ[𝓝 s] fun t => ∑ k ∈ range (n + 1),
          v780494 n (k + 1) (N s) * ((1 - G (k + 1) t) * fderiv ℂ (G (k + 1)) t v) * v780494 n k (N s) := by
      filter_upwards [(eventually_all_finset (range (n + 1))).2 fun k _ => G2 (k + 1), ev] with t a ht
      rw [mul_sum]
      refine sum_congr rfl fun k hk => ?_
      obtain ⟨-, a1, a2, -, -, w531508⟩ := a k hk
      have w := ((w900349 t ht).2.2.2.2.2.2.1 _ (h.wt t ht v)).2.1 k
      have z := w171328 (w900349 t ht).1 (w900349 t ht).2.1 (fun k => v780494 n k (N s) * ((1 - G k t) * U t)) (k + 1)
      have y := (w541217 L (mv.w779923 t ht) (mv.wt t ht v).1 k).1
      rw [e1, hat t ht] at y
      have x := w531508 v
      have i := (h.inv t ht).2
      generalize w392085 n (k + 1) (U t * N t * U' t) = P at *
      generalize (∑ k ∈ range (n + 1), v780494 n k (N s) * ((1 - G k t) * U t) * v780494 n k (N t)) = Z at *
      have x1 : U t * θ t v * v780494 n k (N t) * U' t * G (k + 1) t = (1 - P) * fderiv ℂ (G (k + 1)) t v := by
        linear_combination (norm := noncomm_ring) -x - y * G (k + 1) t + (1 - P) * (U t * θ t v * U' t) * a2
          - U t * θ t v * i * v780494 n k (N t) * U' t * G (k + 1) t
      have w838305 : Z * θ t v * v780494 n k (N t) = v780494 n (k + 1) (N s) * ((1 - G (k + 1) t) * U t) * θ t v * v780494 n k (N t) := by
        rw [mul_assoc, ← w, ← mul_assoc, z, mul_assoc, w, ← mul_assoc]
      linear_combination (norm := noncomm_ring) w838305 * (U' t * G (k + 1) t) * v780494 n k (N s) +
        v780494 n (k + 1) (N s) * (1 - G (k + 1) t) * x1 * v780494 n k (N s) +
        v780494 n (k + 1) (N s) * a1 * fderiv ℂ (G (k + 1)) t v * v780494 n k (N s)
    filter_upwards [e.eventuallyEq_nhds, (eventually_all_finset (range (n + 1))).2 fun k _ => w327731 (k + 1)] with t a b
    refine DifferentiableAt.congr_of_eventuallyEq (DifferentiableAt.fun_sum fun k hk => ?_) a
    exact ((((b k hk).1.const_sub 1).fun_mul ((b k hk).2.clm_apply (differentiableAt_const v))).const_mul _).mul_const _
  · filter_upwards [al, ev, gp 0] with t a ht b
    have i := (h.inv t ht).2
    refine ⟨?_, ?_, ?_⟩
    · refine (w470680 (w900349 t ht).1 (w900349 t ht).2.1 _ _ _).trans ((sum_congr rfl fun k hk => ?_).trans (w900349 s hs).2.2.1)
      have := (a k hk).2.2.2.1
      rw [hat t ht] at this
      linear_combination (norm := noncomm_ring) this
    · refine (w470680 (w900349 s hs).1 (w900349 s hs).2.1 _ _ _).trans ((sum_congr rfl fun k hk => ?_).trans (w900349 t ht).2.2.1)
      have := congrArg (fun x => U' t * x * U t) (a k hk).2.2.2.2
      simp only [hat t ht, ← mul_assoc, i, one_mul] at this
      simp only [mul_assoc, i, mul_one] at this ⊢
      exact this
    · have : G 0 t = 0 := by rw [← b.w259781, w392085, sum_range_zero, mul_zero]
      rw [w171328 (w900349 t ht).1 (w900349 t ht).2.1, this, sub_zero, one_mul]
  · have w := fun t => h.wt s hs (t - s)
    have w' := fun t => w568739 (h.w779923 s hs).2 (w t)
    have sF : ∀ k, star (w392085 n k (N s)) = w392085 n k (N s) := fun k => by simp only [w392085, star_sum, sp]
    have w420966 := fun k => term (s := s) (g := fun t => G (k + 1) t * v780494 n k (N s)) (τ := fun t => θ s (t - s)) (G := G k)
      (P := fun t => w392085 n k (U t * N t * U' t)) (w927073 k) (sp k) (sF k) (w900349 s hs).2.2.2.2.1 (cp k)
      (by simp only [w392085, mul_sum, sum_mul, cp])
      (fun t => ((w900349 s hs).2.2.2.2.2.2.1 _ (w t)).2.2) (fun t => ((w900349 s hs).2.2.2.2.2.2.2.1 _ (w' t)).2.2)
      (fun t => by simpa only [star_mul, sp, sF, mul_assoc] using congrArg star (w541217 L (h.w779923 s hs).1 (w t) k).2) (by
        filter_upwards [w283160 k, gp k, ev] with t a b ht
        refine ⟨by rw [← mul_assoc, a.1, (w927073 k).pp], by rw [← mul_assoc, a.2.1, (w927073 k).w539019], b.GP, b.w551701, (w580566 t ht k).w857780, ?_⟩
        have : star (v458770 n (N s) * w392085 n k (U t * N t * U' t)) = v458770 n (N s) * w392085 n k (U t * N t * U' t) := by
          rw [w392085, mul_sum, star_sum]
          refine sum_congr rfl fun j _ => ?_
          rw [fl t ht, star_smul, star_mul, star_mul, star_star, (w898373 (n := n) L (h.w779923 t ht).2).1, star_pow, star_neg,
            star_one, mul_assoc]
        rwa [star_mul, sσ] at this) w728977
      (((w276529 (k + 1)).v054026 (v780494 n k (N s))).eq fun t => by
        rw [(w541217 L (h.w779923 s hs).1 (w t) k).1, sc]
        linear_combination (norm := noncomm_ring) (w927073 k).w539019 + (w927073 k).pp + θ s (t - s) * (w927073 k).pp) (w276529 k) (w289015 k)
    refine (w363707.v078602 (S := range (n + 1)) fun k _ => w420966 k).ev ?_
    · filter_upwards [al, ev] with t a ht
      have c : ∀ k, v780494 n k (N s) * (θ s (t - s) * star (θ s (t - s)) - star (θ s (t - s)) * θ s (t - s)) = _ := (cm _ (by
        have a := w t
        have b := w' t
        unfold w654877 at a b
        rw [neg_smul, two_smul] at a
        rw [two_smul] at b
        linear_combination (norm := noncomm_ring) a * star (θ s (t - s)) + θ s (t - s) * b - b * θ s (t - s)
          - star (θ s (t - s)) * a)).1
      rw [sum_sub_distrib]
      congr 1
      · have : star (∑ k ∈ range (n + 1), v780494 n k (N t) * (U' t * G (k + 1) t) * v780494 n k (N s)) =
            ∑ k ∈ range (n + 1), v780494 n k (N s) * (star (G (k + 1) t) * star (U' t)) * v780494 n k (N t) := by
          simp only [star_sum, star_mul, sp, (w898373 (n := n) L (h.w779923 t ht).2).1, mul_assoc]
        rw [this, w470680 (w900349 t ht).1 (w900349 t ht).2.1]
        refine sum_congr rfl fun k hk => ?_
        have x : v458770 n (N s) * star (G (k + 1) t * v780494 n k (N s)) * v458770 n (N s) * (1 - w392085 n k (U t * N t * U' t)) *
            (G (k + 1) t * v780494 n k (N s)) = v458770 n (N s) * v780494 n k (N s) * star (G (k + 1) t) *
              (v458770 n (N s) * v780494 n k (U t * N t * U' t)) * G (k + 1) t * v780494 n k (N s) := by
          rw [star_mul, sp]
          linear_combination (norm := noncomm_ring)
            -(v458770 n (N s) * v780494 n k (N s) * star (G (k + 1) t) * v458770 n (N s)) * (a k hk).2.2.1 * v780494 n k (N s)
        rw [x, fl t ht, (w900349 s hs).2.2.2.2.2.1]
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_pow, neg_mul_neg, mul_one, one_pow, one_smul, mul_assoc]
      · have : ∀ Y : A, Y = ∑ k ∈ range (n + 1), Y * v780494 n k (N s) := fun Y => by
          rw [← mul_sum, show ∑ k ∈ range (n + 1), v780494 n k (N s) = 1 from (w900349 s hs).2.2.1, mul_one]
        refine (this _).trans (sum_congr rfl fun k _ => ?_)
        linear_combination (norm := noncomm_ring) -c k * v780494 n k (N s) -
          (θ s (t - s) * star (θ s (t - s)) - star (θ s (t - s)) * θ s (t - s)) * (w927073 k).pp

end w771673

theorem w802013 : w237326 → w580170 → w650347 → w120820 → w688390 := by
  intro w836701 L fd w552813 B _ _ _ A _ n O N θ U U' h s hs
  obtain ⟨X, Z, x1, w617143, w499379, e, o⟩ := w771673.v537254 w836701 L fd w552813 (w771673.w340776 h hs) hs (h.inv s hs).2 (h.inv s hs).2
  have w728977 := w771673.w802749 (s := s) (θ s)
  obtain ⟨c, c0, hc⟩ := o.bound
  obtain ⟨d, d0, hd⟩ := (w771673.v308409 (K := fun t => Z t * star (Z t)) ((w728977.mul w728977.star).v121055 (w728977.star.mul w728977)) o (e.mono fun t a => by
    rw [mul_assoc, ← mul_assoc (star (Z t)), ← star_mul, a.2.1, star_one, one_mul, a.1])).bound
  refine ⟨c + d, X, fun t => star (Z t), add_nonneg c0 d0, x1, (congrArg star w617143).trans (star_one _), by simpa only [star_star] using w499379, ?_⟩
  filter_upwards [e, hc, hd] with t a b b'
  have p : 0 ≤ ‖t - s‖ ^ 3 := by positivity
  simp only [star_star]
  rw [add_sub_assoc, sub_add, add_mul]
  exact ⟨a.1, by rw [a.2.2, mul_assoc (v780494 n 0 (N s)) (U' s)], b.trans (le_add_of_nonneg_right (mul_nonneg d0 p)),
    b'.trans (le_add_of_nonneg_left (mul_nonneg c0 p))⟩

end w675311.w776185
