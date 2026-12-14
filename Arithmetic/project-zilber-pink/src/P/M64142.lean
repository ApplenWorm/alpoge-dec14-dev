import P.M58449
import P.M26085
import P.M97647

set_option autoImplicit false
noncomputable section
namespace w581521.w964983.P
open Matrix Complex Filter Topology w174642.B w174642.w942788 v805736.w418758
open w581521.N (v298013 w165337 w722121 w781405)
open w581521.Lie (w725101)
open w581521.v783488 (w122178 w832119)
variable {D : w063846} {y y₁ : w295602 D.n ℝ} {M : ℕ}

theorem w443232 {ι α : Type} [AddCommMonoid α] [TopologicalSpace α] {f g : ι → α} {a : α} (h : HasSum f a)
    (e : ∀ i, g i = f i) : HasSum g a := (funext e : g = f) ▸ h
theorem w293054 {γ : w473129 D.n} (h : w323984 D.L D.y₀ γ) : v298013 D (w656176 ℝ γ) := ⟨isUnit_det_of_right_inverse (w619373 γ).1, w787498 h⟩
theorem w963821 (hc : w725101) : ∃ C, 0 ≤ C ∧ ∀ γ, w323984 D.L D.y₀ γ → ∀ y ∈ D.X, ∀ i j,
    |(γ.1 i j : ℝ)| ≤ C * ((1 + ‖y‖) * (1 + ‖v089970 γ y‖)) := by
  obtain ⟨C, h⟩ := v818318 (D := D)
  refine ⟨D.n * (C * C), mul_nonneg (Nat.cast_nonneg _) (mul_self_nonneg C), fun γ a y hy i j => ?_⟩
  obtain ⟨Y, -, b, rfl⟩ := (hc _ D.L _ D.mem).2.2.2.2.2.1 y hy
  generalize NormedSpace.exp (ad D.L ℝ Y) = e at b
  have u := (isUnit_iff_isUnit_det e).1 b.1
  have h1 := h (w656176 ℝ γ * e) ⟨by rw [det_mul]; exact (w293054 a).1.mul u, L.w954675.mul (w787498 a) b.2⟩ i
  rw [← mulVec_mulVec] at h1
  refine (congrArg (fun A : w427199 D.n ℝ => |A i j|) (mul_nonsing_inv_cancel_right e (w656176 ℝ γ) u).symm).trans_le ?_
  beta_reduce
  rw [mul_apply]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ => (abs_mul _ _).trans_le
      (mul_le_mul (h1 k).1 (h e ⟨u, b.2⟩ k j).2 (abs_nonneg _) ((abs_nonneg _).trans (h1 k).1))).trans_eq ?_))
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, v089970]
  ring

theorem v456095 (lv : F.w249175) (h3 : 3 ∣ M) (hy : y ∈ D.X) (γ : D.w499190 M) (e : v089970 γ.1 y = y) : γ = 1 := by
  have a := w713683 (w293054 (((lv D M).1 _).1 γ.2).1) y
  choose T hT using fun i j => (Int.natCast_dvd_natCast.2 h3).trans ((((lv D M).1 _).1 γ⁻¹.2).2 i j)
  have b : w656176 ℝ γ.1⁻¹ = 1 + (3 : ℝ) • (of T).map (Int.cast : ℤ → ℝ) := Matrix.ext fun i j => by
    have := congrArg (Int.cast : ℤ → ℝ) (eq_add_of_sub_eq' (hT i j))
    refine this.trans ?_
    simp [one_apply]
  rw [show w656176 ℝ γ.1 *ᵥ y = y from e, inv_eq_right_inv (w619373 γ.1).1, b] at a
  have z := w410811 (v749107 hy).2 (of T) a.symm
  exact inv_eq_one.1 (Subtype.ext (Units.ext (sub_eq_zero.1 (Matrix.ext fun i j =>
    (hT i j).trans (mul_eq_zero_of_right _ (congrFun (congrFun z i) j))))))

theorem w555520 (c : w122178 D) {ι : Type} {F : ι → w295602 D.n ℝ → ℂ} (h : ∀ i, D.w750543 (F i)) {u : ι → ℝ} (hu : Summable u) {q : ℕ}
    (b : ∀ i, 0 ≤ u i ∧ ∀ y ∈ D.X, ‖F i y‖ ≤ u i * (1 + ‖y‖) ^ q) :
    (fun y => ∑' i, F i y) ∈ D.w414667 ∧ ∀ y ∈ D.X, Summable fun i => F i y := by
  classical
  refine ⟨⟨w112587 c (l := atTop) (w854739 h) fun K w456038 w475049 => ?_, _, q, fun y hy =>
    tsum_of_norm_bounded (hu.hasSum.mul_right _) fun i => (b i).2 y hy⟩,
    fun y hy => .of_norm_bounded (hu.mul_right _) fun i => (b i).2 y hy⟩
  obtain ⟨R, hR⟩ := w475049.isBounded.exists_norm_le
  exact tendstoUniformlyOn_tsum (hu.mul_right ((1 + R) ^ q)) fun i y hy => ((b i).2 y (w456038 hy)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (hR y hy)) q) (b i).1)

theorem w310050 (ch : w722121) : ContinuousOn (v376252 D) D.X :=
  ((((w016528 _).comp ((w381088.comp w697890).matrix_mul w697890)).matrix_det.norm).comp_continuousOn ((ch D).1 _ w350410).1).congr
    fun y _ => w156719 y

variable (M y₁) in
def w403562 (γ : D.w499190 M) (y : w295602 D.n ℝ) : ℂ := D.w825404 (w595371 D y₁ * v930430 D γ.1) y / D.w825404 (w595371 D y₁) y
def v665522 (h : y₁ ∈ D.X) (y : w295602 D.n ℝ) : ℝ := √(v376252 (w744003 h) y)
theorem w345363 (h : y₁ ∈ D.X) (y : w295602 D.n ℝ) : 0 ≤ v665522 h y := Real.sqrt_nonneg _
theorem w236250 (H : D.w499190 M → ℂ) (k : ℕ) : (∑' γ, H γ / D.w825404 (w595371 D y₁ * v930430 D γ.1) y ^ k) * D.w825404 (w595371 D y₁) y ^ k =
    ∑' γ, H γ / w403562 y₁ M γ y ^ k := by
  simp only [← tsum_mul_right, w403562, div_pow, div_div_eq_mul_div, div_mul_eq_mul_div]

structure w947202 : Prop where
  cn : w731612
  ch : w722121
  w109143 : w781405
  hc : w725101
  w130284 : w832119
  lv : F.w249175
variable (H : w947202) (h₁ : y₁ ∈ D.X)
include H
theorem w947202.v905798 (γ : D.w499190 M) : w323984 D.L D.y₀ γ.1 := (((H.lv D M).1 _).1 γ.2).1
theorem w267635 (hy : y ∈ D.X) : (‖D.w825404 (w595371 D y₁) y‖ * v665522 h₁ y) ^ 2 = v376252 D y * v376252 D y₁ := by
  rw [mul_pow, v665522, Real.sq_sqrt (show 0 ≤ v376252 (w744003 h₁) y from norm_nonneg _), mul_comm, mul_comm (v376252 D y)]
  exact v569334 H.ch H.w109143 h₁ hy
include h₁
theorem w364998 (hy : y ∈ D.X) : D.w825404 (w595371 D y₁) y ≠ 0 := fun z =>
  (mul_pos (w668820 H.ch H.w109143 hy) (w668820 H.ch H.w109143 h₁)).ne' (by rw [← w267635 H h₁ hy, z]; simp)
theorem w785857 (hy : y ∈ D.X) (ne : y ≠ y₁) : v665522 h₁ y < 1 := by
  have := (H.cn D).2.2.2.1 y₁ h₁ y hy ne.symm
  rw [← v569334 H.ch H.w109143 h₁ hy, mul_lt_iff_lt_one_left (pow_pos (norm_pos_iff.2 (w364998 H h₁ hy)) 2)] at this
  exact (Real.sqrt_lt' one_pos).2 (this.trans_eq (one_pow 2).symm)
theorem w408754 : v665522 h₁ y₁ = 1 := Real.sqrt_eq_one.2 (mul_right_cancel₀ (pow_ne_zero 2 (w668820 H.ch H.w109143 h₁).ne')
  ((v569334 H.ch H.w109143 h₁ h₁).trans (by ring)))

theorem v952775 : v037641 D.X (fun γ : D.w499190 M => v089970 γ.1) (w403562 y₁ M) (v665522 h₁) fun y => 1 + ‖y‖ where
  mem γ y hy := w893910 (H.v905798 γ) hy
  one y _ := v834731 y
  mul γ δ y hy := ⟨w963817 _ _ y, by
    have := w364998 H h₁ (w893910 (H.v905798 δ) hy)
    rw [w403562, w403562, w403562, Subgroup.coe_mul, w099627, ← mul_assoc, (w733844 H.cn (H.v905798 δ) hy).2.1, (w733844 H.cn (H.v905798 δ) hy).2.1 (w595371 D y₁)]
    field_simp⟩
  w317477 γ y hy := by
    have a := norm_pos_iff.2 (w364998 H h₁ hy)
    rw [w403562, (w733844 H.cn (H.v905798 γ) hy).2.1, norm_div, norm_mul, div_mul_eq_mul_div, div_eq_iff a.ne', mul_right_comm]
    refine (sq_eq_sq₀ (mul_nonneg (mul_nonneg (norm_nonneg _) (w345363 h₁ _)) (norm_nonneg _))
      (mul_nonneg (w345363 h₁ _) (norm_nonneg _))).1 ?_
    rw [mul_pow, w267635 H h₁ (w893910 (H.v905798 γ) hy), mul_comm (v665522 h₁ y), w267635 H h₁ hy, ← (w733844 H.cn (H.v905798 γ) hy).2.2,
      mul_right_comm]
  pos y hy := ⟨Real.sqrt_pos.2 (w668820 (D := w744003 h₁) H.ch H.w109143 ((w088943 h₁).ge hy)), v207317 y⟩
  dec := by
    obtain ⟨C, c, h, -⟩ := (H.cn (w744003 h₁)).2.2.2.2
    refine ⟨1 + C, 2, two_pos, fun y hy => ?_⟩
    obtain ⟨a, b, d, -⟩ := h y ((w088943 h₁).ge hy)
    rw [v665522, Real.sq_sqrt a.le]
    linarith
  sum := by
    obtain ⟨C, C0, h⟩ := w963821 (D := D) H.hc
    have n := fun γ : D.w499190 M => Finset.sum_nonneg (s := Finset.univ)
      fun (p : Fin D.n × Fin D.n) _ => abs_nonneg (γ.1.1 p.1 p.2 : ℝ)
    obtain ⟨m, s⟩ := w766719 (fun (γ : D.w499190 M) (p : Fin D.n × Fin D.n) => γ.1.1 p.1 p.2)
      (fun γ δ e => Subtype.ext (Units.ext (Matrix.ext fun i j => congrFun e (i, j))))
      (fun γ => 1 + ∑ p : Fin D.n × Fin D.n, |(γ.1.1 p.1 p.2 : ℝ)|) 1 1 (fun γ => le_add_of_nonneg_right (n γ)) fun γ p => by
        rw [one_mul, pow_one]
        exact (Finset.single_le_sum (f := fun p : Fin D.n × Fin D.n => |(γ.1.1 p.1 p.2 : ℝ)|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ p)).trans (le_add_of_nonneg_left zero_le_one)
    refine ⟨m, _, s.mul_left ((1 + (Finset.univ : Finset (Fin D.n × Fin D.n)).card * C) ^ m), fun γ y hy => ?_⟩
    have a := Finset.sum_le_card_nsmul Finset.univ _ _ fun (p : Fin D.n × Fin D.n) _ => h _ (H.v905798 γ) y hy p.1 p.2
    have b := one_le_mul_of_one_le_of_one_le (v207317 y) (v207317 (v089970 γ.1 y))
    have := n γ
    rw [nsmul_eq_mul] at a
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ m
    rw [le_mul_inv_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
    linarith

theorem w488423 (h3 : 3 ∣ M) : ∃ O ∈ 𝓝[D.X] y₁, ∀ F : D.w499190 M → w295602 D.n ℝ → ℂ, (∀ γ, D.w750543 (F γ)) →
    (∃ (C : ℝ) (p : ℕ), ∀ γ, ∀ y ∈ D.X, ‖F γ y‖ ≤ C * ((1 + ‖y‖) * (1 + ‖v089970 γ.1 y‖)) ^ p) →
    (∀ᶠ k in atTop, (fun y => ∑' γ, F γ y / D.w825404 (w595371 D y₁ * v930430 D γ.1) y ^ k) ∈ D.w414667 ∧
      ∀ y ∈ D.X, Summable fun γ => F γ y / D.w825404 (w595371 D y₁ * v930430 D γ.1) y ^ k) ∧
    TendstoUniformlyOn (fun k y => (∑' γ, F γ y / D.w825404 (w595371 D y₁ * v930430 D γ.1) y ^ k) * D.w825404 (w595371 D y₁) y ^ k) (F 1) atTop O := by
  have K := v952775 (M := M) H h₁
  have cm : ContinuousOn (v665522 h₁) D.X := ((w310050 (D := w744003 h₁) H.ch).mono (w088943 h₁).ge).sqrt
  obtain ⟨r, w575353, r1, o⟩ := K.w305471 (l := 𝓝[D.X] y₁) (x := y₁) (eventually_mem_nhdsWithin.and
    ((continuous_const.add continuous_norm).continuousWithinAt.eventually_le_const (lt_add_one _)))
    (w408754 H h₁ ▸ cm y₁ h₁) (fun γ => (cm.comp (continuous_const.matrix_mulVec continuous_id).continuousOn (K.mem γ)) y₁ h₁)
    fun γ e => w785857 H h₁ (K.mem γ y₁ h₁) fun z => e (v456095 H.lv h3 h₁ γ z)
  refine ⟨_, o, fun F hF b => ⟨?_, by simp only [w236250]; exact K.w405995 b w575353 r1 fun _ h => h⟩⟩
  obtain ⟨c, -⟩ := H.w130284 D
  obtain ⟨C, n, h, -⟩ := (H.cn D).2.2.2.2
  have g1 := (h y₁ h₁).1
  filter_upwards [K.w548113 b] with k ⟨u, q, hu, e⟩
  refine w555520 c (fun γ => w065635 (hF γ) (w006277 H.cn _).1 (fun y hy => (div_ne_zero_iff.1 (K.w833129 γ hy)).1) k)
    (hu.mul_right ((|C| / v376252 D y₁) ^ k)) (q := q + n * k)
    fun γ => ⟨mul_nonneg (e γ).1 (by positivity), fun y hy => ?_⟩
  have a := (K.w225675 (F γ y) k γ hy).trans_le ((e γ).2 y hy)
  have s := w267635 H h₁ hy
  have p := mul_pos (norm_pos_iff.2 (w364998 H h₁ hy)) (K.pos y hy).1
  obtain ⟨g2, w731638, -, w969539, -⟩ := h y hy
  rw [w403562, div_pow, div_div_eq_mul_div, ← div_mul_eq_mul_div, norm_mul, norm_pow, mul_assoc, ← mul_pow] at a
  have w120277 := (h y₁ h₁).2.1
  generalize ‖D.w825404 (w595371 D y₁) y‖ * v665522 h₁ y = ν at a s p
  generalize v376252 D y = G at s g2 w731638 w969539
  generalize v376252 D y₁ = G₁ at s g1 w120277 ⊢
  have n1 : ν ^ 2 ≤ ν := pow_le_of_le_one p.le
    ((sq_le_one_iff₀ p.le).1 (s.trans_le (mul_le_one₀ w731638 g1.le w120277))) two_ne_zero
  have z : 0 ≤ |C| / G₁ * (1 + ‖y‖) ^ n := mul_nonneg (div_nonneg (abs_nonneg C) g1.le) (by positivity)
  have w570428 : 1 ≤ ν * (|C| / G₁ * (1 + ‖y‖) ^ n) := calc
    _ ≤ |C| * (1 + ‖y‖) ^ n * G := w969539.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) g2.le)
    _ = ν ^ 2 * (|C| / G₁ * (1 + ‖y‖) ^ n) := by rw [s]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right n1 z
  refine (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (n := k) w570428)).trans ?_
  rw [mul_pow, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right a (pow_nonneg z k)).trans_eq (by rw [mul_pow, pow_add, pow_mul]; ring)

theorem w436895 (h3 : 3 ∣ M) : ∃ O ∈ 𝓝[D.X] y₁, ∀ f ∈ D.w414667, ∃ E : ℕ → w295602 D.n ℝ → ℂ,
    (∀ᶠ k in atTop, D.w387038 M k (E k) ∧ w488775 D k (E k) ∧ ∀ y ∈ D.X,
      HasSum (fun γ : D.w499190 M => f (v089970 γ.1 y) / D.w825404 (w595371 D y₁ * v930430 D γ.1) y ^ k) (E k y)) ∧
    TendstoUniformlyOn (fun k y => E k y * D.w825404 (w595371 D y₁) y ^ k) f atTop O ∧ ∀ y ∈ D.X, (∀ γ ∈ D.w499190 M, v089970 γ y ≠ y₁) →
      Tendsto (fun k => ‖E k y‖ ^ 2 * (v376252 D y * v376252 D y₁) ^ k) atTop (𝓝 0) := by
  obtain ⟨O, o, s⟩ := w488423 H h₁ h3
  obtain ⟨c, -⟩ := H.w130284 D
  have K := v952775 (M := M) H h₁
  refine ⟨O, o, fun f hf => ?_⟩
  have b : ∃ (C : ℝ) (p : ℕ), ∀ γ : D.w499190 M, ∀ y ∈ D.X, ‖f (v089970 γ.1 y)‖ ≤ C * ((1 + ‖y‖) * (1 + ‖v089970 γ.1 y‖)) ^ p :=
    let ⟨C, p, e⟩ := hf.2
    ⟨|C|, p, fun γ y hy => (e _ (K.mem γ y hy)).trans (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity)
      (le_mul_of_one_le_left (by positivity) (v207317 y)) p) (by positivity) (abs_nonneg C))⟩
  obtain ⟨s1, s2⟩ := s (fun γ y => f (v089970 γ.1 y)) (fun γ => (w736802 c (H.v905798 γ) hf).1) b
  have sq : ∀ k, ∀ y ∈ D.X, (‖∑' γ, f (v089970 γ.1 y) / w403562 y₁ M γ y ^ k‖ * v665522 h₁ y ^ k) ^ 2 = ‖∑' γ : D.w499190 M, f (v089970 γ.1 y) /
      D.w825404 (w595371 D y₁ * v930430 D γ.1) y ^ k‖ ^ 2 * (v376252 D y * v376252 D y₁) ^ k := fun k y hy => by
    rw [← w236250, ← w267635 H h₁ hy, norm_mul, norm_pow]
    ring
  refine ⟨fun k y => ∑' γ : D.w499190 M, f (v089970 γ.1 y) / D.w825404 (w595371 D y₁ * v930430 D γ.1) y ^ k, ?_,
    s2.congr_right fun y _ => congrArg f (v834731 y), fun y hy ne => ?_⟩
  · filter_upwards [s1, K.v832321 hf.2] with k ⟨m, w942729⟩ ⟨B, e⟩
    refine ⟨⟨m, fun δ hδ y hy => ?_⟩, ⟨B ^ 2 / v376252 D y₁ ^ k, fun y hy => ?_⟩, fun y hy => (w942729 y hy).hasSum⟩
    · have l := K.v008408 (h := f) k ⟨δ, hδ⟩ hy
      simp only [w131407, w408590, ← w236250] at l
      rw [w403562, (w733844 H.cn (H.v905798 ⟨δ, hδ⟩) hy).2.1, mul_left_comm, ← mul_pow, div_mul_cancel₀ _ (w364998 H h₁ hy), mul_pow] at l
      exact mul_right_cancel₀ (pow_ne_zero k (w364998 H h₁ (K.mem ⟨δ, hδ⟩ y hy))) (l.trans (by unfold v930430; ring))
    · rw [le_div_iff₀ (pow_pos (w668820 H.ch H.w109143 h₁) k), mul_assoc, ← mul_pow]
      exact (sq k y hy).symm.trans_le (pow_le_pow_left₀ (by unfold v665522; positivity) (e y hy) 2)
  · simpa only [sq _ y hy, zero_pow two_ne_zero] using
      (K.v665726 b hy fun γ => w785857 H h₁ (K.mem γ y hy) (ne _ γ.2)).pow 2
omit h₁

theorem w681340 : w418758 := fun _ _ _ h3 _ h₁ => let ⟨O, o, h⟩ := w436895 H h₁ h3; ⟨_, O, o, fun _ => w364998 H h₁, h⟩
theorem w454102 : ∀ (D : w063846) (M : ℕ), 0 < M → 3 ∣ M → ∀ y₁ ∈ D.X, ∃ (g : w427199 D.n ℂ), ∃ O ∈ 𝓝[D.X] y₁,
    ‖D.w825404 g y₁‖ = v376252 D y₁ ∧ ∀ f ∈ D.w414667, ∃ E : ℕ → w295602 D.n ℝ → ℂ, (∀ᶠ k in atTop, D.w387038 M k (E k) ∧ w488775 D k (E k)) ∧
      TendstoUniformlyOn (fun k y => E k y * D.w825404 g y ^ k) f atTop O ∧ ∀ y ∈ D.X, (∀ γ ∈ D.w499190 M, v089970 γ y ≠ y₁) →
        Tendsto (fun k => ‖E k y‖ ^ 2 * (v376252 D y * v376252 D y₁) ^ k) atTop (𝓝 0) := fun _ _ _ h3 _ h₁ =>
  let ⟨O, o, h⟩ := w436895 H h₁ h3
  ⟨_, O, o, rfl, fun f hf => (h f hf).imp fun _ e => ⟨e.1.mono fun _ a => ⟨a.1, a.2.1⟩, e.2⟩⟩

theorem w726548 : w658972 := fun D M _ h3 y₁ h₁ => by
  obtain ⟨O, o, s⟩ := w488423 H h₁ h3
  obtain ⟨c, -⟩ := H.w130284 D
  obtain ⟨C, C0, h⟩ := w963821 (D := D) H.hc
  obtain ⟨C₁, n, h', -⟩ := (H.cn D).2.2.2.2
  obtain ⟨B, hB⟩ := w536605 ((w686899.v376669 fun y : D.X => (h' y y.2).2.2.2.2).map (w697890.matrix_map continuous_norm) fun _ => rfl)
  have s' := fun i j => s (fun γ y => (v930430 D γ.1⁻¹ * E D (v089970 γ.1 y)) i j)
    (fun γ => (w736802 c (H.v905798 γ) (((w936480.const (v930430 D γ.1⁻¹)).mul (w597002 H.cn)) i j)).1) ⟨D.n * (C * B), 1, fun γ y hy => by
      have m := w893910 (H.v905798 γ) hy
      have a := h _ (H.v905798 γ⁻¹) _ m i
      rw [← w963817, Subgroup.coe_inv, inv_mul_cancel, v834731] at a
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ => (norm_mul _ _).trans_le (mul_le_mul
        ((norm_intCast _).trans_le (a k)) (le_of_abs_le (hB ⟨_, m⟩ k j)) (norm_nonneg _) (by positivity))).trans_eq ?_)
      rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring⟩
  let G : ℕ → w295602 D.n ℝ → w427199 D.n ℂ := fun k y =>
    of fun i j => ∑' γ : D.w499190 M, (v930430 D γ.1⁻¹ * E D (v089970 γ.1 y)) i j / D.w825404 (w595371 D y₁ * v930430 D γ.1) y ^ k
  have l : Tendsto (fun k => D.w825404 (w595371 D y₁) y₁ ^ k • G k y₁) atTop (𝓝 (v930430 D 1⁻¹ * E D (v089970 1 y₁))) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
      ((s' i j).2.tendsto_at (mem_of_mem_nhdsWithin h₁ o)).congr fun k => mul_comm _ _
  rw [inv_one, v834731, show v930430 D 1 = 1 from w533388, one_mul] at l
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => (s' i j).1,
    ((continuous_id.matrix_det.tendsto _).comp l).eventually_ne (w171605 H.ch H.w109143 h₁).u.ne_zero] with k a d
  have hs : ∀ y ∈ D.X, HasSum (fun γ : D.w499190 M => (D.w825404 (w595371 D y₁ * v930430 D γ.1) y ^ k)⁻¹ • (v930430 D γ.1⁻¹ * E D (v089970 γ.1 y)))
      (G k y) := fun y hy => Pi.hasSum.2 fun i => Pi.hasSum.2 fun j =>
    w443232 ((a i j).2 y hy).hasSum fun γ => by simp only [div_eq_inv_mul]; rfl
  refine ⟨G k, fun i j => (a i j).1, fun z => d ((det_smul _ _).trans (mul_eq_zero_of_right _ z)), fun y hy =>
    ⟨(((hs y hy).mul_left _).mul_right _).unique (w443232 hasSum_zero fun γ => ?_), fun δ hδ =>
      (hs _ (w893910 (H.v905798 ⟨δ, hδ⟩) hy)).unique (w443232 ((((Equiv.mulRight (⟨δ, hδ⟩ : D.w499190 M)).hasSum_iff.2
        (hs y hy)).mul_left (v930430 D δ)).const_smul (D.w825404 (v930430 D δ) y ^ k)) fun γ => ?_)⟩⟩
  · have m := (v481252 hy (w611667 (H.v905798 γ)).1 ((w611667 (H.v905798 γ)).2.2 y hy)).b
    rw [show (v930430 D γ.1)⁻¹ = v930430 D γ.1⁻¹ from inv_eq_right_inv (w619373 γ.1).1] at m
    beta_reduce
    rw [Matrix.mul_smul, Matrix.smul_mul, mul_assoc, mul_assoc, ← (w171605 H.ch H.w109143 (w893910 (H.v905798 γ) hy)).a,
      ← mul_assoc (v930430 D _), sub_mul, one_mul, w433438 m, sub_self, smul_zero]
  · have z := w733844 (γ := δ) H.cn (H.v905798 ⟨δ, hδ⟩) hy
    simp only [Function.comp, Equiv.coe_mulRight, Subgroup.coe_mul, Matrix.mul_smul, smul_smul, w963817]
    rw [← mul_assoc (v930430 D δ), ← w099627, _root_.mul_inv_rev, mul_inv_cancel_left, w099627, ← mul_assoc (w595371 D y₁), z.2.1, mul_pow,
      mul_inv, mul_left_comm, mul_inv_cancel₀ (pow_ne_zero k z.1), mul_one]

end w581521.w964983.P
