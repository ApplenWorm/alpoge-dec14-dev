import P.M46853
import P.M77903
import P.M02019
import P.M29272
import P.M67993
import P.M58449
import P.M33054

set_option autoImplicit false
noncomputable section
namespace w399838.v999912.w345090
open w581521 w581521.w063846 w581521.L Matrix Complex Filter Topology
open w581521.N.A (w111766 w553413)
open w581521.N (v298013 w165337)
open w581521.N.w931005 (w374330 v401834 w094945 w128473)
open w581521.N.w019269 (w508730 w863079 w356276 w402188 w496204)
open w581521.w964983.Y (w007744 v554185 w754151 w911380 w354353 w043041 w341187 grw w686330 w598952)
open scoped w581521.N.w931005
variable {D : w063846} {x y e h f a b a' b' : w295602 D.n ℝ} {t : ℝ}

abbrev Q (y : w295602 D.n ℝ) := w553413 (w374330 D) (v401834 D y)
theorem w915672 {A : w427199 D.n ℝ} (m : ad D.L ℝ y ^ 3 = A) (u : w295602 D.n ℝ) : ⁅y, ⁅y, ⁅y, u⁆⁆⁆ = A *ᵥ u := by
  rw [← m, pow_three, ← mulVec_mulVec, ← mulVec_mulVec]; rfl
theorem v749107 (m : y ∈ w715738 D.L) : w300491 (w374330 D) (v401834 D y) y := { w094945 m with
  w456816 := fun u => by
    show (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) *ᵥ u = u + (2 : ℝ) • ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ u
    rw [add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_mulVec]
  w246440 := fun u => (w915672 m.1 u).trans (neg_mulVec _ _) }
theorem w823203 (T : w279396 e h f) : w561525 e h f := ⟨fun u => (w915672 T.1 u).trans (zero_mulVec u), T.2.1, T.2.2.1, T.2.2.2.trans (neg_smul _ _).symm⟩
theorem w087246 (m : y ∈ w715738 D.L) (u : w295602 D.n ℝ) : Q y ⁅y, u⁆ ⁅y, u⁆ ≤ Q y u u := by
  have P := v749107 m
  have := P.w374192 (u + ⁅y, ⁅y, u⁆⁆)
  simp only [map_add, LinearMap.add_apply, P.w105579, P.w705123 ⁅y, ⁅y, u⁆⁆ u] at this
  linarith [P.v729306 u ⁅y, u⁆, P.v729306 ⁅y, u⁆ u, P.v308409 y u ⁅y, u⁆]
theorem v680860 (m : y ∈ w715738 D.L) (u v : w295602 D.n ℝ) : Q y (u - v) (u - v) ≤ 2 * (Q y u u + Q y v v) ∧ 2 * Q y u v ≤ Q y u u + Q y v v := by
  have a := (v749107 m).w374192 (u + v)
  have b := (v749107 m).w374192 (u - v)
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, (v749107 m).w705123 v u] at a b ⊢
  constructor <;> linarith

def w040329 (a b : w295602 D.n ℝ) : w295602 D.n ℂ := v337716 a + I • v337716 b
theorem w588369 (v : w295602 D.n ℂ) : ∃ a b, v = w040329 a b := ⟨fun i => (v i).re, fun i => (v i).im, funext fun i => by simp [w040329, v337716, mul_comm I]⟩
theorem w969952 : v337716 a = w040329 a 0 := funext fun i => by simp [w040329, v337716]
theorem w784795 (k : w040329 a b = w040329 a' b') : a = a' ∧ b = b' :=
  ⟨funext fun i => by simpa [w040329, v337716] using congrArg re (congrFun k i), funext fun i => by simpa [w040329, v337716] using congrArg im (congrFun k i)⟩
theorem w919603 : I • w040329 a b = w040329 (-b) a := funext fun i => by apply Complex.ext <;> simp [w040329, v337716]
theorem w466115 (M : w427199 D.n ℝ) : M.map ofReal *ᵥ w040329 a b = w040329 (M *ᵥ a) (M *ᵥ b) := by rw [w040329, mulVec_add, mulVec_smul, w686330, w686330, w040329]
theorem w604895 : ad D.L ℂ (v337716 y) *ᵥ w040329 a b = w040329 ⁅y, a⁆ ⁅y, b⁆ := by rw [w108612, w466115]; rfl
theorem w508478 : (star (w040329 a b) ⬝ᵥ (D.w569409 y).map ofReal *ᵥ w040329 a' b').re = Q y a a' + Q y b b' := by
  rw [w466115, w128473, w128473]
  generalize D.w569409 y *ᵥ a' = c, D.w569409 y *ᵥ b' = d
  simp [dotProduct, w040329, v337716, Finset.sum_add_distrib]
theorem w099824 : v565840 D y (v337716 a) = Q y a a := by rw [w969952, v565840, w508478]; simp
theorem w655693 (m : y ∈ w715738 D.L) : D.pm y *ᵥ w040329 a b = w040329 ((-2⁻¹ : ℝ) • ⁅y, ⁅y, a - ⁅y, b⁆⁆⁆) ((2⁻¹ : ℝ) • ⁅y, a - ⁅y, b⁆⁆) := by
  rw [w063846.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, w063846.w046811, w604895, w604895, lie_sub, lie_sub, (v749107 m).w246440]
  generalize ⁅y, ⁅y, a⁆⁆ = p, ⁅y, ⁅y, b⁆⁆ = q
  generalize ⁅y, a⁆ = r, ⁅y, b⁆ = s
  funext i
  apply Complex.ext <;> simp [w040329, v337716] <;> ring
theorem w510263 (m : y ∈ w715738 D.L) : v565840 D y (D.pm y *ᵥ w040329 a b) = Q y ⁅y, a - ⁅y, b⁆⁆ ⁅y, a - ⁅y, b⁆⁆ / 2 := by
  rw [w655693 m, v565840, w508478]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, (v749107 m).w105579]
  ring
theorem w961681 : D.e2 ((I * t) • v337716 e) *ᵥ w040329 a b =
    w040329 (a - (t ^ 2 / 2) • ⁅e, ⁅e, a⁆⁆ - t • ⁅e, b⁆) (b + t • ⁅e, a⁆ - (t ^ 2 / 2) • ⁅e, ⁅e, b⁆⁆) := by
  simp only [w063846.e2, w758509, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, mulVec_smul, w604895]
  generalize ⁅e, ⁅e, a⁆⁆ = p, ⁅e, ⁅e, b⁆⁆ = q
  generalize ⁅e, a⁆ = r, ⁅e, b⁆ = s
  funext i
  apply Complex.ext <;> simp [w040329, v337716] <;> ring
theorem v104270 (m : y ∈ w715738 D.L) (r w : w295602 D.n ℂ) : ‖star r ⬝ᵥ (D.w569409 y).map ofReal *ᵥ w‖ ≤ (v565840 D y r + v565840 D y w) / 2 := by
  obtain ⟨c, c1, k⟩ := exists_norm_eq_mul_self (star r ⬝ᵥ (D.w569409 y).map ofReal *ᵥ w)
  have g : v565840 D y (c • w) = v565840 D y w := by
    rw [v565840, v565840, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, star_def, conj_mul', c1]; simp
  rw [← smul_eq_mul, ← dotProduct_smul, ← mulVec_smul] at k
  obtain ⟨a, b, rfl⟩ := w588369 r
  obtain ⟨a', b', s⟩ := w588369 (c • w)
  rw [← g, ← ofReal_re ‖_‖, k, s, v565840, v565840, w508478, w508478, w508478]
  linarith [(v680860 m a a').2, (v680860 m b b').2]

theorem v905798 (c : ad D.L ℝ e ^ 3 = 0) (z : ℂ) : v298013 D (D.e2 (z • v337716 e)) ∧ ∀ z', D.e2 ((z + z') • v337716 e) = D.e2 (z • v337716 e) * D.e2 (z' • v337716 e) := by
  have k : ad D.L ℂ (v337716 e) ^ 3 = 0 := by
    rw [w108612]; exact (map_pow ofRealHom.mapMatrix _ 3).symm.trans (by rw [c, map_zero])
  refine ⟨(w337615 D).1 _ (by rw [w758509, smul_pow, k, smul_zero]), fun z' => ?_⟩
  rw [add_smul, w063846.e2, w512220]
  rw [pow_three'] at k
  exact w451417 (by simp [w758509, smul_comm z]) (by simp [w758509, k]) (by simp [w758509, k])
def w648733 (e : w295602 D.n ℝ) (s : ℝ) : w427199 D.n ℝ := 1 + s • ad D.L ℝ e + (s ^ 2 / 2) • (ad D.L ℝ e * ad D.L ℝ e)
theorem w655896 (s : ℝ) : D.e2 ((s : ℂ) • v337716 e) = (w648733 e s).map ofReal := by
  rw [w063846.e2, w758509, w108612, smul_pow, pow_two (Matrix.map _ _)]
  ext i j
  simp [w648733, mul_apply, one_apply, apply_ite]
  ring
theorem w004915 {g : w427199 D.n ℝ} (k : v298013 D (g.map ofReal)) : (∀ u v : w295602 D.n ℝ, ⁅g *ᵥ u, g *ᵥ v⁆ = g *ᵥ ⁅u, v⁆) ∧
    ∀ y u v, Q (g *ᵥ y) (g *ᵥ u) (g *ᵥ v) = Q y u v := by
  have j : v298013 D g := ⟨isUnit_iff_ne_zero.2 fun z => k.1.ne_zero ((ofRealHom.map_det g).symm.trans (by rw [z, map_zero])), fun u =>
    Matrix.map_injective ofReal_injective ((Matrix.map_mul (f := ofRealHom)).trans (Eq.trans
      (by have := k.2 (v337716 u); simp only [w686330, w108612] at this; exact this) (Matrix.map_mul (f := ofRealHom)).symm))⟩
  refine ⟨fun u v => (w954675.w059037 j.2 u v).symm, fun y u v => ?_⟩
  rw [w128473, w128473, w964983.P.w713683 j, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, mulVec_mulVec v,
    nonsing_inv_mul _ j.1, one_mulVec, one_mulVec]
theorem v159054 {g : w427199 D.n ℂ} (hx : x ∈ D.X) (k : v298013 D g) (T : w165337 D g x y) (v : w295602 D.n ℂ) : (D.pm x *ᵥ v = 0 → D.pm y *ᵥ g *ᵥ v = 0) ∧
    (D.w046811 x *ᵥ v = I • v → D.w046811 y *ᵥ g *ᵥ v = I • g *ᵥ v) := by
  have i := mul_nonsing_inv g k.1
  have u : w938593 D.L (v337716 y) (v337716 y - g *ᵥ v337716 x) := by have := T.2; rwa [w957593] at this
  have w093081 := w906345 (w915505 T.1)
  refine ⟨fun z => ?_, fun z => (w298448 (w915505 T.1)).1 ?_⟩
  · rw [w992889, ← (w392085 w093081 (u.rel w093081)).1, w954675.v926915 k.2 i, w593613 (mul_eq_one_comm.1 i), ← w992889 D x, ← mulVec_mulVec, ← mulVec_mulVec,
      mulVec_mulVec v, mul_eq_one_comm.1 i, one_mulVec, ← mulVec_mulVec, z, mulVec_zero, mulVec_zero]
  · rw [← w298448 (w915505 hx)] at z
    rw [w957593] at z ⊢
    exact (u.w118672 w093081 (w954675.w246440 k.2 i (w906345 (w915505 hx))) _).2 (w954675.up k.2 i z)

theorem w432297 {F : ℂ → ℂ} {A M : ℝ} {e : ℕ} (d : ∀ ζ : ℂ, 0 ≤ ζ.im → DifferentiableAt ℂ F ζ)
    (g : ∀ ζ : ℂ, 0 ≤ ζ.im → ‖F ζ‖ ≤ A * (1 + ‖ζ‖) ^ e) (b : ∀ s : ℝ, ‖F s‖ ≤ M) : ‖F I‖ ≤ M := by
  have q : ∀ w : ℂ, 0 ≤ w.re → 0 ≤ w.im → 0 ≤ ((2⁻¹ : ℝ) * (w * w)).im := fun w a b => by
    rw [im_ofReal_mul, mul_im]; nlinarith [mul_nonneg a b]
  have := PhragmenLindelof.quadrant_I (f := fun w => F ((2⁻¹ : ℝ) * (w * w))) (C := M) (z := 1 + I)
    (DifferentiableOn.diffContOnCl fun w m => by
      rw [closure_reProdIm, closure_Ioi] at m
      exact ((d _ (q w m.1 m.2)).comp w (f := fun w : ℂ => (2⁻¹ : ℝ) * (w * w)) (by fun_prop)).differentiableWithinAt)
    ⟨1, one_lt_two, e, Asymptotics.IsBigO.of_bound |A| (eventually_inf_principal.2 (.of_forall fun w m => by
      rw [Real.rpow_one, Real.exp_nat_mul, Real.norm_of_nonneg (by positivity)]
      refine (g _ (q w (le_of_lt m.1) (le_of_lt m.2))).trans (mul_le_mul (le_abs_self A) (pow_le_pow_left₀ (by positivity) ?_ e)
        (by positivity) (abs_nonneg A))
      rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (by norm_num)]
      linarith [Real.quadratic_le_exp_of_nonneg (norm_nonneg w), norm_nonneg w]))⟩
    (fun s _ => by simpa only [ofReal_mul] using b (2⁻¹ * (s * s)))
    (fun s _ => by
      rw [show ((2⁻¹ : ℝ) : ℂ) * (s * I * (s * I)) = (-(2⁻¹ * (s * s)) : ℝ) by push_cast; linear_combination 2⁻¹ * s * s * I_mul_I]
      exact b _) (by simp) (by simp)
  rwa [show ((2⁻¹ : ℝ) : ℂ) * ((1 + I) * (1 + I)) = I by push_cast; linear_combination 2⁻¹ * I_mul_I] at this

theorem w286481 (w557745 : N.w943397) (ch : v568754.w832119) {R : ℝ} (w669257 : 0 ≤ R) (c : ad D.L ℝ e ^ 3 = 0) (p : v010796 e) (t0 : 0 ≤ t) (hx : x ∈ D.X)
    (k : ∀ y ∈ D.X, ∀ v, v565840 D D.y₀ (D.pm D.y₀ *ᵥ D.e2 (-D.co D.y₀ y) *ᵥ v) ≤ R * v565840 D y (D.pm y *ᵥ v))
    (T : D.w062698 ((I * t) • v337716 e) x D.y₀) (v : w295602 D.n ℂ) : v565840 D D.y₀ (D.pm D.y₀ *ᵥ D.e2 ((I * t) • v337716 e) *ᵥ v) ≤ R * v565840 D x v := by
  generalize hr : D.pm D.y₀ *ᵥ D.e2 ((I * t) • v337716 e) *ᵥ v = r
  have m0 : ∀ {X : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {z : X → ℂ}, z ∈ 𝓡 → w508730 𝓡 fun q => D.e2 ((z q * t) • v337716 e) := fun {_ 𝓡 _} z =>
    w863079.e2 fun i => mul_mem (mul_mem z (𝓡.algebraMap_mem t)) (𝓡.algebraMap_mem (e i))
  have m1 : ∀ {X : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {z : X → ℂ} {ξ : X → w295602 D.n ℂ}, z ∈ 𝓡 → w863079 𝓡 ξ → (fun q => star r ⬝ᵥ
      (D.w569409 D.y₀).map ofReal *ᵥ D.pm D.y₀ *ᵥ D.e2 (-ξ q) *ᵥ D.e2 ((z q * t) • v337716 e) *ᵥ v) ∈ 𝓡 := fun z ξ =>
    w496204 (w863079.const _) ((w508730.const _).v481252 ((w508730.const _).v481252 (ξ.v480196.e2.v481252 ((m0 z).v481252 (w863079.const v)))))
  have o : ∀ z : ℂ, 0 ≤ z.im → w165337 D _ x (w007744 x (D.e2 ((z * t) • v337716 e))) := fun z i => v554185 (p _ (by simpa using mul_nonneg i t0) x hx)
  obtain ⟨B, hB⟩ := (ch D).2.1.exists_norm_le
  obtain ⟨C, j, -, g⟩ := m1 (𝓡 := grw (fun q : {z : ℂ // 0 ≤ z.im} => 1 + ‖q.1‖) fun q => le_add_of_nonneg_right (norm_nonneg _))
    (z := (·.1)) (ξ := fun q => D.co D.y₀ (w007744 x (D.e2 ((q.1 * t) • v337716 e)))) ⟨1, 1, one_pos.le, fun q => by simp⟩ fun i =>
      ⟨|B|, 0, abs_nonneg B, fun q => (norm_le_pi_norm _ i).trans ((hB _ ⟨_, (o _ q.2).1, rfl⟩).trans (by simp [le_abs_self]))⟩
  have := w432297 (M := (v565840 D D.y₀ r + R * v565840 D x v) / 2) (fun z i => AnalyticAt.differentiableAt (m1 (𝓡 := w356276 z) analyticAt_id
    (w402188.2 (w754151 w337615 w557745 hx (m0 analyticAt_id) (fun q => (v905798 c _).1) (o z i)).2.2))) (fun z i => g ⟨z, i⟩) fun s =>
      (v104270 D.mem _ _).trans (by
        have u := o s (ofReal_im s).ge
        refine div_le_div_of_nonneg_right (add_le_add_right ((k _ u.1 _).trans (mul_le_mul_of_nonneg_left ?_ w669257)) _) two_pos.le
        have w := (v905798 c (s * t)).1
        obtain ⟨a, b, rfl⟩ := w588369 v
        rw [id, ← ofReal_mul, w655896] at *
        rw [w466115, w510263 (w915505 u.1), w341187 u, (w004915 w).1, ← mulVec_sub, (w004915 w).1, (w004915 w).2, v565840, w508478, lie_sub]
        linarith [(v680860 (w915505 hx) ⁅x, a⁆ ⁅x, ⁅x, b⁆⁆).1, w087246 (w915505 hx) a, w087246 (w915505 hx) b, (v749107 (w915505 hx)).w105579 b])
  rw [id, w911380 w337615 hx (v905798 c _).1 T, w598952, neg_zero, w043041, one_mulVec, hr] at this
  have z : v565840 D D.y₀ r ≤ _ := (re_le_norm _).trans this
  linarith

theorem w456038 (w557745 : N.w943397) (ch : v568754.w832119) : v575289 := fun D R e G c p t t0 x hx y T => by
  have X := w770728 T.1
  refine ⟨w286481 (D := ⟨D.n, D.L, y, w915505 T.1⟩) w557745 ch R.cast_nonneg c (fun w i z m => (p w i z (X.le m)).imp fun _ k => ⟨X.ge k.1, k.2⟩) t0
    (X.ge hx) (fun z m => G.w902978 z (X.le m) y T.1) ⟨X.ge T.1, T.2⟩, ?_⟩
  rcases t0.eq_or_lt with rfl | t1
  · simp
  have o : ∀ z ∈ Metric.ball (0 : ℂ) t, w165337 D _ y (w007744 y (D.e2 (z • v337716 e))) := fun z i => v554185 ((p (z + I * t) (by
    have := (abs_le.1 (abs_im_le_norm z)).1
    rw [mem_ball_zero_iff] at i
    simp; linarith) x hx).imp fun _ k => (w354353 w337615 hx (v905798 c _).1 T (v905798 c _).1).2 (by rwa [← (v905798 c _).2]))
  have s := G.w480093 _ 0 t (fun z i => (o z i).1) fun z i => (w754151 w337615 w557745 T.1
    (w863079.e2 fun j => mul_mem (S := Subalgebra ℂ (ℂ → ℂ)) analyticAt_id ((w356276 z).algebraMap_mem (e j))) (fun q => (v905798 c _).1) (o z i)).2.2
  have k : ∀ s : ℝ, |s| = t / 2 → ∀ v, Q y (w648733 e s *ᵥ v) (w648733 e s *ᵥ v) ≤ 2 ^ R * Q y v v := fun r i v => by
    have m : (r : ℂ) ∈ Metric.ball (0 : ℂ) t := by simp [i, t1]
    have u := o r m
    have w := (v905798 c r).1
    have := (s r m (w648733 e r *ᵥ v)).2
    rw [w655896] at u w this
    rwa [w341187 u, zero_smul, w043041, w911380 w337615 T.1 N.w019269.w069774 (N.w019269.w005828 T.1), ← w128473, ← w128473, (w004915 w).2, sub_zero,
      norm_real, Real.norm_eq_abs, i, sub_half, div_div_cancel₀ t1.ne'] at this
  have := w718680 (w094945 (w915505 T.1)) (u := t • e) (B := 4 * 2 ^ R) fun v => by
    rw [show ⁅t • e, v⁆ = w648733 e (t / 2) *ᵥ v - w648733 e (-(t / 2)) *ᵥ v by
      rw [← sub_mulVec]; exact congrArg (· *ᵥ v) (by rw [w758509, w648733, w648733]; module)]
    linarith [(v680860 (w915505 T.1) (w648733 e (t / 2) *ᵥ v) (w648733 e (-(t / 2)) *ᵥ v)).1, k _ (abs_of_pos (half_pos t1)) v,
      k _ ((abs_neg _).trans (abs_of_pos (half_pos t1))) v]
  have n : D.n * (4 * 2 ^ R) ≤ A 1 R := by
    have b : 65536 ≤ R := G.w942729.1
    refine le_trans ?_ ((Nat.pow_le_pow_left (show 2 * (4 * 2) ≤ R by omega) R).trans (w693945.v512875 R))
    rw [mul_pow, mul_pow]
    exact Nat.mul_le_mul (G.w942729.2.1.trans Nat.lt_two_pow_self.le) (Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) 4))
  rw [Module.finrank_fin_fun, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← pow_two, ← w099824] at this
  exact this.trans (by exact_mod_cast n)

theorem v812981 {n : ℕ} {φ : Fin n → ℝ} {B R : ℝ} (l : n ≤ R) (w858269 : 0 ≤ B) (k : ∀ i, |φ i| ≤ B) : |∑ i, φ i| ≤ R * B :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ B fun i _ => k i).trans (by simp; gcongr))
theorem w942729 {R : ℕ} (s : v721114 D.L R) (a : w295602 D.n ℝ) : (∀ b : w295602 D.n ℝ, ‖ad D.L ℝ a *ᵥ b‖ ≤ R ^ 3 * (‖a‖ * ‖b‖)) ∧
    ∀ b, |a ⬝ᵥ w825663 D.L ℝ *ᵥ b| ≤ R ^ 6 * (‖a‖ * ‖b‖) := by
  have l : (D.n : ℝ) ≤ R := by exact_mod_cast s.1
  have k : ∀ (a : w295602 D.n ℝ) i j, |ad D.L ℝ a i j| ≤ R * (‖a‖ * R) := fun a i j => by
    rw [ad, Matrix.sum_apply]
    exact v812981 l (by positivity) fun m => (abs_mul _ _).trans_le
      (mul_le_mul (norm_le_pi_norm a m) (by rw [map_apply]; exact_mod_cast s.2 m i j) (abs_nonneg _) (norm_nonneg _))
  refine ⟨fun b => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (v812981 l (by positivity) fun j => (abs_mul _ _).trans_le
    (mul_le_mul (k a i j) (norm_le_pi_norm b j) (abs_nonneg _) (by positivity))).trans_eq (by ring), fun b => ?_⟩
  rw [w891079]
  exact (v812981 l (by positivity) fun i => v812981 l (by positivity) fun j => (abs_mul _ _).trans_le
    (mul_le_mul (k a i j) (k b j i) (abs_nonneg _) (by positivity))).trans_eq (by ring)

theorem v873229 : v532899 := fun D R e h f y t B s m T ne _ w086941 t0 k l w a => by
  have b : 65536 ≤ R := B
  have r : (2 : ℝ) ≤ R := by exact_mod_cast le_trans (by norm_num) b
  have w097175 : ∀ {i j : ℕ}, i ≤ j → (R : ℝ) ^ i ≤ R ^ j := pow_le_pow_right₀ (by linarith)
  have n : 200 * (R ^ 4) ^ 10 ≤ w731930 4 R := by
    have i : ∀ z : ℕ, z ≤ 2 ^ z := fun _ => Nat.lt_two_pow_self.le
    calc _ ≤ R ^ 41 := by rw [← pow_mul, pow_succ' R 40]; exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ (2 ^ R) ^ R := (Nat.pow_le_pow_right (by omega) (by omega)).trans (Nat.pow_le_pow_left (i R) R)
      _ ≤ 2 ^ (2 ^ R * 2 ^ R) := by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul (i R) (i R))
      _ ≤ 2 ^ 2 ^ 2 ^ 2 ^ R := by
        rw [← pow_add, ← two_mul]
        exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos ((Nat.mul_le_pow (by norm_num) R).trans (i _)))
  have o : ∀ {e : w295602 D.n ℝ}, ‖e‖ ≤ R → ∀ u : w295602 D.n ℝ, ‖ad D.L ℝ e *ᵥ u‖ ≤ R ^ 4 * ‖u‖ := fun ne u =>
    ((w942729 s _).1 u).trans (by rw [pow_succ _ 3, mul_assoc]; gcongr)
  rw [w099824]
  refine (w993629 (v749107 m) (w823203 T) (normSeminorm ℝ _) (c := R ^ 4) (one_le_pow₀ (by linarith)) t0
    (fun a b => ((w942729 s a).1 b).trans (mul_le_mul_of_nonneg_right (w097175 (by norm_num)) (by positivity))) (fun a => ?_) ?_ (o ne) (o w086941)
    (fun u z i => ?_) l a).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast n) (sq_nonneg _))
  · refine ((neg_le_abs _).trans ((w942729 s a).2 a)).trans ?_
    rw [mul_pow, ← pow_mul, ← pow_two]
    exact mul_le_mul_of_nonneg_right (w097175 (by norm_num)) (sq_nonneg _)
  · refine (w718680 (w094945 m) (B := 1) fun v => (w087246 m v).trans_eq (one_mul _).symm).trans ?_
    rw [Module.finrank_fin_fun, mul_one, ← pow_mul]
    exact le_trans (by exact_mod_cast s.1) (le_self_pow₀ (by linarith) (by norm_num))
  · have := k (v337716 u)
    rw [show ‖v337716 u‖ = ‖u‖ by simp [v337716, Pi.norm_def], w969952 (a := u), w961681, w510263 m] at this
    simp only [lie_zero, smul_zero, sub_zero, zero_add, ← i] at this
    rw [mul_pow, ← pow_mul]
    exact (show _ ≤ (2 * R : ℝ) * ‖u‖ ^ 2 by linarith).trans
      (mul_le_mul_of_nonneg_right (le_trans (by nlinarith) (w097175 (i := 2) (by norm_num))) (sq_nonneg _))

theorem w059429 (w456038 : v575289) (g : w889083) (T : w279396 e h f) (p : v010796 e) (hx : x ∈ D.X) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ∀ y,
    D.w062698 ((I * t) • v337716 e) x y → ∀ l w, w514300 h l w → Q y w w * (1 + t) ^ l ≤ C * ‖w‖ ^ 2 := by
  obtain ⟨_, g⟩ := g D
  obtain ⟨R₀, G₀, -⟩ := g.exists
  have u := fun z : ℝ => tendsto_natCast_atTop_atTop.eventually_ge_atTop z
  obtain ⟨R, ⟨G, -⟩, i, j, k, l⟩ := (g.and ((u ‖e‖).and ((u ‖h‖).and ((u ‖f‖).and (u (R₀ * ∑ i, ∑ j, |D.w569409 x i j|)))))).exists
  refine ⟨_, Nat.cast_nonneg _, fun t t0 y z m w a => w099824 (y := y) ▸ v873229 D R e h f y t G.w942729.1 G.w942729.2 (w915505 z.1) T i j k t0 (fun v =>
    ((w456038 D R₀ e G₀ T.1 p t t0 x hx y z).1 v).trans (le_trans ?_ (mul_le_mul_of_nonneg_right l (sq_nonneg _)))) m w a⟩
  rw [mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left ((re_le_norm _).trans (norm_sum_le_of_le _ fun i _ => ?_)) R₀.cast_nonneg
  rw [norm_mul, pow_two, mul_left_comm, Finset.sum_mul]
  exact mul_le_mul (by simpa using norm_le_pi_norm v i) ((norm_sum_le Finset.univ fun j => (D.w569409 x i j : ℂ) * v j).trans (Finset.sum_le_sum fun j _ => by
    simpa using mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (abs_nonneg _))) (norm_nonneg _) (norm_nonneg _)

theorem v362421 (w456038 : v575289) (g : w889083) : w399875 := fun D e h f T p x hx => by
  obtain ⟨C, C0, o⟩ := w059429 w456038 g T p hx
  have w247127 : ∀ {u}, w514300 h 1 u ↔ ⁅h, u⁆ = (1 : ℝ) • u := by simp only [w514300, Int.cast_one]; rfl
  have w187560 : ∀ {u}, w514300 h 2 u ↔ ⁅h, u⁆ = (2 : ℝ) • u := by simp only [w514300, Int.cast_ofNat]; rfl
  have T' := w823203 T
  obtain ⟨u, v, c, u1, v1, c1, k⟩ := (v749107 (w915505 hx)).star T' fun a m w i j n ε ε0 => by
    have t0 : 0 ≤ C * ‖w‖ ^ 2 / ε := by positivity
    obtain ⟨y, z⟩ := p (I * (C * ‖w‖ ^ 2 / ε : ℝ)) (by rwa [I_mul_im, ofReal_re]) x hx
    have b := o _ t0 y z 1 w (w247127.2 n)
    have d := (v159054 hx (v905798 T.1 _).1 z (w040329 a m)).2 (by rw [w063846.w046811, w604895, w919603, i, j])
    rw [w961681, w063846.w046811, w604895, w919603] at d
    refine ⟨C * ‖w‖ ^ 2 / ε, _, w094945 (w915505 z.1), le_of_mul_le_mul_right (a := 1 + C * ‖w‖ ^ 2 / ε) ?_ (by linarith), ?_⟩
    · rw [zpow_one] at b
      rw [mul_add ε, mul_div_cancel₀ _ ε0.ne']
      linarith
    · rw [(v749107 (w915505 z.1)).w456816, (w784795 d).2, (w784795 d).1]; module
  refine ⟨u, v, w247127.2 u1, w187560.2 v1, fun z y w617143 r => ?_⟩
  rw [w187560] at w617143
  have w209388 : ad D.L ℝ z ^ 3 = 0 := w307637 fun _ q => congrArg _ (by
    obtain ⟨a, b, c, d, g, rfl, a1, w747348, c1, d1, g1⟩ := T'.v989340 q
    have := fun {l q} (m : ⁅h, q⁆ = (l : ℝ) • q) => T'.w641148 w617143 (N.A.w225065 w617143 (N.A.w225065 w617143 m))
    simp [← w915672 rfl, this a1 (by norm_num), this w747348 (by norm_num), this c1 (by norm_num), this d1 (by norm_num), this g1 (by norm_num)])
  have d := (v159054 hx (v905798 w209388 I).1 r (w040329 (h + u + v) c)).1 (by rw [w655693 (w915505 hx), k]; funext i; simp [w040329, v337716])
  have w210557 : ⁅z, h + u + v⁆ = (-2 : ℝ) • z := by
    rw [lie_add, lie_add, T'.w641148 w617143 u1 (by norm_num), T'.w641148 w617143 v1 (by norm_num), ← lie_skew, w617143]; module
  rw [← mul_one I, ← ofReal_one, w961681, w655693 (w915505 r.1), show (0 : w295602 D.n ℂ) = w040329 0 0 from funext fun i => by simp [w040329, v337716]] at d
  refine (v749107 (w915505 r.1)).v480196 T' u1 v1 (c := c + (-2 : ℝ) • z) (by rw [lie_add, lie_smul, c1, w617143]; module) ?_
  simpa only [w210557, T'.w641148 w617143 c1 (by norm_num), lie_smul, lie_self, lie_zero, smul_zero, sub_zero, one_smul, smul_eq_zero, inv_eq_zero,
    two_ne_zero, false_or] using (w784795 d).2

end w399838.v999912.w345090
