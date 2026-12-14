import P.M77903
import P.M87541
import P.M27141
import P.M96109
import P.M80590
import P.M49080

set_option autoImplicit false
noncomputable section
namespace w399838.v999912.w839784
open w581521 Matrix Complex Metric Filter Topology Function.Periodic
open w581521.N (v298013 w165337)
open w581521.N.w019269 (w508730 w863079 v729306 w693447 w518331 w165959)
open w581521.w964983.P (w737117 v879687 E w350410 w529629 w433438)
open scoped Real
structure w947202 : Prop where
  (ch : N.w722121) (w109143 : N.w781405) (ev : N.w216394) (w130284 : v783488.w832119)
variable {D : w063846} {x y y' e : w295602 D.n ℝ} {A g : w427199 D.n ℂ}

def w467740 (A : w427199 D.n ℂ) (y : w295602 D.n ℝ) : Prop := y ∈ D.X ∧ D.v132842 y * A = A ∧ ∃ u, A * u = D.v132842 y
theorem w467740.v159054 (h : w467740 A x) (a : v298013 D g) (t : w165337 D g x y) : w467740 (g * A) y := by
  obtain ⟨hx, h, u, k⟩ := h
  have m := w964983.P.v481252 hx a t
  refine ⟨t.1, by rw [← h, ← mul_assoc g, w433438 m.a], u * (g⁻¹ * D.v132842 y), ?_⟩
  rw [mul_assoc, w433438 k, m.b, mul_nonsing_inv_cancel_left _ _ m.u]
theorem w467740.to (h : w467740 A x) (a : v298013 D g) (h' : w467740 (g * A) y) : w165337 D g x y := by
  obtain ⟨-, h, u, k⟩ := h
  obtain ⟨hy, h', u', k'⟩ := h'
  have s := (a.2 (v337716 x)).symm
  have q : v729306 (ad D.L ℂ (g *ᵥ v337716 x)) * g = g * D.v132842 x := by
    simp only [v729306, w063846.v132842, w063846.w046811, sq, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, mul_assoc, s, w433438 s]
  have t : ∀ {a b}, v729306 (ad D.L ℂ b) * v729306 (ad D.L ℂ a) = v729306 (ad D.L ℂ a) → w693447 (ad D.L ℂ a) * w693447 (ad D.L ℂ b) = w693447 (ad D.L ℂ a) :=
    fun h => transpose_injective (w165959 (L.w084195 D.mem) (by rw [transpose_mul, mul_assoc, w518331, ← mul_assoc, w518331, mul_assoc, h]))
  refine ⟨hy, N.w019269.w984045 (N.w019269.w392085 (N.w019269.w778835 hy) (t (w165959 a.1.ne_zero ?_)) (t ?_))⟩
  · rw [mul_assoc, q, ← k, ← mul_assoc g]; exact w433438 h' u
  · show _ * D.v132842 y = D.v132842 y
    rw [← k', mul_assoc g, w433438 q, mul_assoc, w433438 h]
theorem w467740.mul (h : w467740 A y) (d : g.det ≠ 0) : w467740 (A * g) y :=
  ⟨h.1, w433438 h.2.1 g, h.2.2.elim fun u k => ⟨g⁻¹ * u, by rw [mul_assoc, mul_nonsing_inv_cancel_left _ _ d.isUnit, k]⟩⟩
theorem w467740.smul (h : w467740 A y) {t : ℂ} (n : t ≠ 0) : w467740 (t • A) y :=
  ⟨h.1, by rw [mul_smul_comm, h.2.1], h.2.2.elim fun u k => ⟨t⁻¹ • u, by rw [smul_mul_smul_comm, mul_inv_cancel₀ n, one_smul, k]⟩⟩
theorem w486101 {l : Filter ℂ} [l.NeBot] {a b : ℂ → w295602 D.n ℝ} (ha : Tendsto a l (𝓝 x)) (hb : Tendsto b l (𝓝 y)) (m : y ∈ D.X)
    (h : ∀ᶠ s in l, w165337 D g (a s) (b s)) : w165337 D g x y := by
  have c : Continuous (v337716 : w295602 D.n ℝ → _) := continuous_pi fun i => continuous_ofReal.comp (continuous_apply i)
  have c2 : Continuous D.v132842 := by unfold w063846.v132842 w063846.w046811 ad v337716; fun_prop
  have w915672 : Continuous fun p : w295602 D.n ℝ × w295602 D.n ℝ => v337716 p.2 - g *ᵥ v337716 p.1 :=
    (c.comp continuous_snd).sub ((continuous_const (y := g)).matrix_mulVec (c.comp continuous_fst))
  have w905775 : Continuous fun p : w295602 D.n ℝ × w295602 D.n ℝ => D.v132842 p.2 := c2.comp continuous_snd
  have := (isClosed_eq (w905775.matrix_mulVec w915672) w915672).mem_of_tendsto (ha.prodMk_nhds hb) (h.mono fun _ u => u.2)
  exact ⟨m, this⟩

def w857780 (A : w427199 D.n ℂ) (o : Option (Fin D.n × Fin D.n)) : ℂ :=
  o.elim (v879687 (D.v132842 D.y₀) A).det fun q => (A * (v879687 (D.v132842 D.y₀) A).adjugate) q.1 q.2
theorem w985581 {X : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {A : X → w427199 D.n ℂ} (h : w508730 𝓡 A) (o) : (fun s => w857780 (A s) o) ∈ 𝓡 := by
  have k : w508730 𝓡 fun s => v879687 (D.v132842 D.y₀) (A s) := (((w508730.const _).mul h).mul (w508730.const _)).add (w508730.const _)
  let B : w427199 D.n 𝓡 := of fun i j => ⟨_, k i j⟩
  let φ := fun s => (Pi.evalRingHom (fun _ => ℂ) s).comp 𝓡.val.toRingHom
  rcases o with _ | q
  exacts [(congrArg (· ∈ 𝓡) (funext fun s => (φ s).map_det B)).mp B.det.2, h.mul (fun i j => (congrArg (· ∈ 𝓡)
    (funext fun s => congrFun (congrFun ((φ s).map_adjugate B) i) j)).mp (B.adjugate i j).2) q.1 q.2]
theorem w134017 {Z Z' : w295602 D.n ℂ} (c : ad D.L ℂ Z * ad D.L ℂ Z' = ad D.L ℂ Z' * ad D.L ℂ Z) (t : ad D.L ℂ Z * ad D.L ℂ Z' * ad D.L ℂ Z' = 0)
    (t' : ad D.L ℂ Z * ad D.L ℂ Z * ad D.L ℂ Z' = 0) : D.e2 (Z + Z') = D.e2 Z * D.e2 Z' :=
  (congrArg L.w651116 (L.w512220 _ _)).trans (L.w451417 c t t')
theorem w638318 : D.e2 0 = 1 := by rw [w063846.e2, L.w611040]; simp
theorem w915672 (h : ad D.L ℝ e ^ 3 = 0) : ad D.L ℂ (v337716 e) * ad D.L ℂ (v337716 e) * ad D.L ℂ (v337716 e) = 0 := by
  have := congrArg ofRealHom.mapMatrix h
  rwa [map_pow, map_zero, pow_three', show ofRealHom.mapMatrix _ = _ from (L.w108612 e).symm] at this
theorem w614805 (h : ad D.L ℝ e ^ 3 = 0) (w z : ℂ) : D.e2 ((w + z) • v337716 e) = D.e2 (w • v337716 e) * D.e2 (z • v337716 e) := by
  rw [add_smul, w134017] <;> simp only [L.w758509, smul_mul_smul_comm, w915672 h, smul_zero, mul_comm w z]

variable (H : w947202)
include H
theorem w467740.eq (h : w467740 A y) (h' : w467740 A y') : y' = y := (((H.w109143 D).2.2 y h.1).2.2.2 1 y N.w019269.w069774 (N.w019269.w005828 h.1)).1 _
  (h.to N.w019269.w069774 ((one_mul A).symm ▸ h'))
theorem w238209 (h : y ∈ D.X) : w467740 (E D y * D.v132842 D.y₀) y :=
  w467740.v159054 ⟨w350410, w529629 w350410, 1, mul_one _⟩ (w964983.P.w667821 H.ch H.w109143 h).1 (w964983.P.w667821 H.ch H.w109143 h).2.1
theorem v029958 (h : ad D.L ℝ e ^ 3 = 0) (m : x ∈ D.X) : w165337 D (D.e2 (v337716 e)) x (NormedSpace.exp (ad D.L ℝ e) *ᵥ x) :=
  (H.ev.2 D).2 e h ▸ w240050.w298079.w047997 ((L.w445618 D e).2 x m)
theorem w720809 (h : ad D.L ℝ e ^ 3 = 0) (w : ℂ) : v298013 D (D.e2 (w • v337716 e)) :=
  (H.w109143 D).1 _ (by rw [L.w758509, smul_pow, pow_three' (ad _ _ _), w915672 h, smul_zero])
theorem v163401 (h : ad D.L ℝ e ^ 3 = 0) {w : ℂ} (i : w.im = 0) (m : x ∈ D.X) : ∃ y, w165337 D (D.e2 (w • v337716 e)) x y :=
  ⟨_, (show v337716 (w.re • e) = w • v337716 e from funext fun k => (ofReal_mul _ _).trans (congrArg (· * _) (Complex.ext rfl i.symm))) ▸
    v029958 H (by rw [L.w758509, smul_pow, h, smul_zero]) m⟩
theorem v202846 (D : w063846) : ∃ (n : ℕ) (K : w806956 n (Fin D.n × Fin D.n)) (pt : _ → w295602 D.n ℝ) (B : _ →L[ℂ] w295602 D.n ℂ),
    (∀ v ∈ K.Ω, pt v ∈ D.X ∧ D.co D.y₀ (pt v) = B v ∧ ContinuousAt pt v) ∧ (∀ y ∈ D.X, ∃ v ∈ K.Ω, pt v = y) ∧
    ∀ A, (w161820 K (w857780 A) → w467740 A (pt (K.Λ (v558972 (w857780 A))))) ∧ ∀ y, A * D.v132842 D.y₀ = A → w467740 A y → w161820 K (w857780 A) := by
  obtain ⟨c, -⟩ := H.w130284 D
  have pm : ∀ v, D.pm D.y₀ *ᵥ c.B *ᵥ v = c.B *ᵥ v := fun v => by rw [mulVec_mulVec, c.op.2.2.2.2]
  have co : ∀ v ∈ c.Ω, D.co D.y₀ (c.pt v) = c.B *ᵥ v := fun v u => by rw [← (c.bij.2 _ (c.bij.1 v u).1).2.2, (c.bij.1 v u).2]
  obtain ⟨S, hS⟩ := (LinearMap.mulRight ℂ (D.v132842 D.y₀) ∘ₗ L.w447472 D.L ℂ ∘ₗ c.B.mulVecLin).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun v z => c.op.2.2.2.1 ((w035694.inj w350410 (pm v) fun u w => by
      rw [← w035694.w617225 w, mulVec_mulVec, show ad D.L ℂ (c.B *ᵥ v) * D.v132842 D.y₀ = 0 from z, zero_mulVec]).trans (mulVec_zero _).symm))
  let K : w806956 c.N (Fin D.n × Fin D.n) := ⟨c.Ω, fun v q => (D.e2 (c.B *ᵥ v) * D.v132842 D.y₀) q.1 q.2, LinearMap.toContinuousLinearMap
    (S ∘ₗ LinearMap.mulLeft ℂ (1 - D.v132842 D.y₀ - D.pm D.y₀) ∘ₗ IsLinearMap.mk' (fun φ => of fun i j => φ (i, j)) ⟨fun _ _ => rfl, fun _ _ => rfl⟩),
    ⟨c.op.1, c.op.2.1, c.op.2.2.1⟩, differentiable_pi.2 fun q v => AnalyticAt.differentiableAt ((N.w019269.w402188.2
      ((LinearMap.toContinuousLinearMap c.B.mulVecLin).analyticAt v)).e2.mul (w508730.const _) q.1 q.2), fun v =>
    (congrArg S (show _ * (_ * _) = ad D.L ℂ (c.B *ᵥ v) * _ from ext_iff_mulVec.2 fun u => by
      simp only [← mulVec_mulVec]; exact (w035694.w762417 (w035694.w115063 w350410 (pm v)) (w747705.w624273 w350410 u)).2)).trans (LinearMap.congr_fun hS v)⟩
  refine ⟨_, K, c.pt, LinearMap.toContinuousLinearMap c.B.mulVecLin, fun v u => ⟨(c.bij.1 v u).1, co v u, (c.w464246.1 v u).continuousAt⟩,
    fun y u => ⟨_, (c.bij.2 y u).1, (c.bij.2 y u).2.1⟩, fun A => ⟨fun ⟨n, v, u, k⟩ => ?_, fun y a ⟨m, b, u, k⟩ => ?_⟩⟩
  · replace n : (v879687 (D.v132842 D.y₀) A).det ≠ 0 := n
    have := (w238209 H (c.bij.1 v u).1).mul n
    rwa [E, co v u, show D.e2 _ * _ = (v879687 (D.v132842 D.y₀) A).det⁻¹ • (A * adjugate (v879687 _ A)) from Matrix.ext fun i j => congrFun k (i, j),
      smul_mul_assoc, mul_assoc, adjugate_mul, mul_smul_comm, mul_one, inv_smul_smul₀ n, ← K.w464246.2 v, k] at this
  have p := w529629 (D := D) w350410
  have d : (v879687 (D.v132842 D.y₀) A).det ≠ 0 := (isUnit_det_of_right_inverse ((w964983.P.w942315 p A (u * E D y)).symm.trans (w964983.P.w961827 (by
    rw [a, w433438 k, mul_assoc, mul_assoc, (w964983.P.w171605 H.ch H.w109143 m).a, w433438 (w964983.P.w667821 H.ch H.w109143 m).2.2, p])))).ne_zero
  have e1 : E D y * D.v132842 D.y₀ * v879687 (D.v132842 D.y₀) A = A := by
    rw [v879687, mul_assoc, mul_add, mul_sub, mul_one, p, sub_self, add_zero, mul_assoc, a, w433438 p, show D.v132842 D.y₀ * A = (E D y)⁻¹ * A by
      rw [← b, w433438 (w964983.P.w837989 H.ch H.w109143 m), mul_assoc], mul_nonsing_inv_cancel_left _ _ (w964983.P.w667821 H.ch H.w109143 m).1.1]
  refine ⟨d, _, (c.bij.2 y m).1, funext fun q => congrFun (congrFun (show D.e2 (c.B *ᵥ c.cd y) * D.v132842 D.y₀ =
    (v879687 (D.v132842 D.y₀) A).det⁻¹ • (A * adjugate (v879687 (D.v132842 D.y₀) A)) from ?_) q.1) q.2⟩
  rw [(c.bij.2 y m).2.2, eq_inv_smul_iff₀ d, ← mul_one (D.e2 _ * _), ← mul_smul_comm, ← mul_adjugate, ← mul_assoc, e1]

theorem v585129 : w184742 := fun D e h x hx b w i x' hx' => by
  rcases i.eq_or_lt with i | i
  · exact v163401 H h i.symm hx'
  obtain ⟨n, K, pt, B, d1, d2, d3⟩ := v202846 H D
  obtain ⟨v₀, m₀, rfl⟩ := d2 x hx
  obtain ⟨v, m, rfl⟩ := d2 x' hx'
  have k : ∀ v ∈ K.Ω, ∀ w : ℂ, w161820 K (w857780 (D.e2 (w • v337716 e) * (D.e2 (B v) * D.v132842 D.y₀))) ↔ ∃ y, w165337 D (D.e2 (w • v337716 e)) (pt v) y := fun v u w =>
    have s : w467740 (D.e2 (B v) * D.v132842 D.y₀) (pt v) := (d1 v u).2.1 ▸ w238209 H (d1 v u).1
    ⟨fun a => ⟨_, s.to (w720809 H h w) ((d3 _).1 a)⟩, fun ⟨y, t⟩ => (d3 _).2 y (by rw [mul_assoc, mul_assoc, w529629 w350410]) (s.v159054 (w720809 H h w) t)⟩
  have := w371773 (f := fun q => w857780 (D.e2 ((q.2 - I) • v337716 e) * (D.e2 (B q.1) * D.v132842 D.y₀))) (w985581 ((w863079.e2 fun i => mul_mem
    (sub_mem w740666 ((w238084 _).algebraMap_mem I)) ((w238084 _).algebraMap_mem _)).mul ((w863079.e2 fun i => w814007 fun v _ =>
      analyticAt_pi_iff.1 (B.analyticAt v) i).mul (w508730.const _)))) (fun v u τ t => (k v u _).2 (v163401 H h (sub_eq_zero.2 t) (d1 v u).1)) m₀
    (fun τ t => (k _ m₀ _).2 (b _ (sub_nonneg.2 t))) v m (w + I) (lt_add_of_pos_left _ i)
  exact (k v m w).1 (by simpa only [add_sub_cancel_right] using this)

theorem w207069 (h : ad D.L ℝ e ^ 3 = 0) {m : ℂ → w427199 D.n ℂ} {C : ℝ} {k : ℕ} (a : ∀ z ∈ w391041, (∀ i j, DifferentiableAt ℂ (m · i j) z) ∧
      m (z + 1) = m z ∧ m z * D.v132842 D.y₀ = m z ∧ ∃ y, w467740 (D.e2 (z • v337716 e) * m z) y)
    (w779923 : ∀ z : ℂ, 0 < z.im → ∀ i j, ‖m z i j‖ ≤ C * Real.exp (k * z.im)) : v010796 e ∧ ∃ β : ℂ → w295602 D.n ℝ, Set.MapsTo β w808137 D.X ∧
      AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) w808137 ∧ ∀ z ∈ w391041, w467740 (m z) (β (qParam 1 z)) := by
  obtain ⟨n, K, pt, B, d1, -, d3⟩ := v202846 H D
  choose M w243174 w717726 using fun i j => w013419 (f := fun z => qParam 1 z ^ k * m z i j) (C := C)
    (fun z u => ((differentiable_qParam z).pow k).mul ((a z u).1 i j)) (fun z u => by
      rw [(a z u).2.1, qParam, qParam, mul_add, add_div, exp_add, ofReal_one, mul_one, div_one (2 * π * I), exp_two_pi_mul_I, mul_one])
    fun z u => by
      rw [norm_mul, norm_pow, norm_qParam, ← Real.exp_nat_mul]
      refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (show _ ≤ -(k * z.im) from ?_)) (norm_nonneg _)).trans ?_
      · rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (by nlinarith [Real.two_le_pi]) k.cast_nonneg
      · rw [Real.exp_neg, inv_mul_le_iff₀' (Real.exp_pos _)]; exact w779923 z u i j
  have q0 : ∀ z, qParam 1 z ^ k ≠ 0 := fun z => pow_ne_zero k (exp_ne_zero _)
  obtain ⟨f, f1, f2⟩ : ∃ f : ℂ × ℂ → _ → ℂ, (∀ o, (f · o) ∈ w238084 w808137) ∧ ∀ z ∈ w391041, ∀ w, f (qParam 1 z, w) = w857780 (qParam 1 z ^ k • (D.e2 (w • v337716 e) * m z)) :=
    ⟨fun q => w857780 (D.e2 (q.2 • v337716 e) * of fun i j => M i j q.1), w985581 ((w863079.e2 fun i => mul_mem w740666 ((w238084 _).algebraMap_mem _)).mul
      fun i j => w814007 (w243174 i j)), fun z u w => congrArg w857780 ((congrArg (D.e2 (w • v337716 e) * ·) (show _ = qParam 1 z ^ k • m z from
        Matrix.ext fun i j => w717726 i j z u)).trans (mul_smul_comm _ _ (m z)))⟩
  have g1 : ∀ z ∈ w391041, ∀ w, (∀ x ∈ D.X, ∃ y, w165337 D (D.e2 ((w - z) • v337716 e)) x y) → w161820 K (f (qParam 1 z, w)) := fun z u w t => by
    obtain ⟨y, s⟩ := (a z u).2.2.2
    obtain ⟨y', t⟩ := t y s.1
    have := (s.v159054 (w720809 H h _) t).smul (q0 z)
    rw [← mul_assoc, ← w614805 h, sub_add_cancel] at this
    rw [f2 z u w]
    exact (d3 _).2 y' (by rw [smul_mul_assoc, mul_assoc, (a z u).2.2.1]) this
  obtain ⟨F, w459039, w367924⟩ := w941717 f1 fun z u w i => g1 z u w fun x => v163401 H h (sub_eq_zero.2 i)
  have g2 : ∀ z ∈ w391041, ∀ w, w161820 K (F (qParam 1 z, w)) → w467740 (D.e2 (w • v337716 e) * m z) (pt (K.Λ (v558972 (F (qParam 1 z, w))))) := fun z u w s => by
    obtain ⟨t, t0, w368920⟩ := (w459039 _ (w451526.2 u) w).2 (exp_ne_zero _)
    rw [w368920, f2 z u] at s ⊢
    have := ((d3 _).1 ((w036724 t0).1 s)).smul (inv_ne_zero (q0 z))
    rwa [inv_smul_smul₀ (q0 z), ← w583950 t0] at this
  have w731638 : ∀ w, ∀ x ∈ w808137, w161820 K (F (x, w)) → K.Λ (v558972 (F (x, w))) ∈ K.Ω ∧ AnalyticAt ℂ (fun x => K.Λ (v558972 (F (x, w)))) x := fun w x u s =>
    ⟨s.2.elim fun v t => by rw [← t.2, K.w464246.2]; exact t.1, (K.Λ.analyticAt _).comp (f := fun x => v558972 (F (x, w)))
      (w717964 (f := fun x => F (x, w)) ((w459039 x u w).1.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl) s.1)⟩
  have h0 : ∀ w : ℂ, 0 ≤ w.im → w ∈ w391041 := fun w u => lt_of_lt_of_le (by norm_num) u
  have m0 : (0 : ℂ) ∈ w808137 := mem_ball_self (Real.exp_pos _)
  have w969539 : ∀ w ∈ w391041, ∀ᶠ x in 𝓝 0, w161820 K (F (x, w)) := fun w u => mem_of_superset (ball_mem_nhds 0 (norm_pos_iff.2 (exp_ne_zero _)))
    fun x v => w367924 w u x (mem_ball_zero_iff.1 v)
  have w120277 := fun w u => w731638 w 0 m0 (w969539 w u).self_of_nhds
  have w393090 : ∀ w ∈ w391041, Tendsto (fun x => pt (K.Λ (v558972 (F (x, w))))) (𝓝[≠] 0) (𝓝 (pt (K.Λ (v558972 (F (0, w)))))) := fun w u =>
    ((d1 _ (w120277 w u).1).2.2.tendsto.comp (w120277 w u).2.continuousAt).mono_left nhdsWithin_le_nhds
  have w002667 : ∀ z ∈ w391041, w161820 K (F (qParam 1 z, 0)) → w467740 (m z) (pt (K.Λ (v558972 (F (qParam 1 z, 0))))) := fun z u s => by
    simpa only [zero_smul, w638318, one_mul] using g2 z u 0 s
  have w603763 : v010796 e := v585129 H D e h _ (d1 _ (w120277 0 (h0 0 le_rfl)).1).1 fun w i => ⟨_, w486101 (w393090 0 (h0 0 le_rfl)) (w393090 w (h0 w i))
    (d1 _ (w120277 w (h0 w i)).1).1 (eventually_nhdsWithin_iff.2 (((w969539 0 (h0 0 le_rfl)).and ((w969539 w (h0 w i)).and
      (isOpen_ball.mem_nhds m0))).mono fun x u v => by
        obtain ⟨z, hz, rfl⟩ := w069986 u.2.2 v
        exact (w002667 z hz u.1).to (w720809 H h w) (g2 z hz w u.2.1)))⟩
  have w817409 : ∀ x ∈ w808137, w161820 K (F (x, 0)) := fun x u => (lt_or_ge ‖x‖ ‖qParam 1 0‖).elim (w367924 0 (h0 0 le_rfl) x) fun v => by
    obtain ⟨z, hz, rfl⟩ := w069986 u (norm_pos_iff.1 ((norm_pos_iff.2 (exp_ne_zero _)).trans_le v))
    obtain ⟨t, t0, w368920⟩ := (w459039 _ u 0).2 (exp_ne_zero _)
    rw [w368920]
    exact (w036724 t0).2 (g1 z hz 0 (w603763 _ (sub_nonneg.2 (w213170.1 v))))
  exact ⟨w603763, fun x => pt (K.Λ (v558972 (F (x, 0)))), fun x u => (d1 _ (w731638 0 x u (w817409 x u)).1).1, fun x u =>
    ((B.analyticAt _).comp (w731638 0 x u (w817409 x u)).2).congr (mem_of_superset (isOpen_ball.mem_nhds u) fun x u =>
      (d1 _ (w731638 0 x u (w817409 x u)).1).2.1.symm), fun z u => w002667 z u (w817409 _ (w451526.2 u))⟩
end w399838.v999912.w839784
