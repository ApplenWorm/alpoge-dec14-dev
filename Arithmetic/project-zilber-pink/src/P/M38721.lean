import P.M51751
import P.M20937
import P.M98241

set_option autoImplicit false
noncomputable section
namespace w581521.N.w082629
open Matrix Complex Filter Topology w581521.w063846 w174642.B w581521.N.w019269 w581521.N.w939031 Metric MvPolynomial
open w810138.v028199 (w745872 v667774 w273579 v957874 Germ)
open w581521.N.w593959 (v674267 v579514)

section
variable {A W : Type} (ε : ℝ) (H : ℝ → A → W → Prop) (Res : A → W → Prop)
def w830823 (𝔊 : Set A) : Prop := ∃ C : ℝ, ∀ (T : ℝ) (S : Finset A) (v : A → W), 1 ≤ T → (∀ p ∈ S, p ∈ 𝔊 ∧ H T p (v p)) →
  C * T ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, Res p (v p')
variable {ε H Res} {s t u : Set A}
theorem w830823.v665726 (h : ∀ p, p ∉ s) : w830823 ε H Res s := ⟨0, fun T S v _ hS c => by
  obtain ⟨p, hp⟩ := Finset.card_pos.1 (Nat.cast_pos.1 ((zero_mul _).symm.trans_lt c))
  exact (h p (hS p hp).1).elim⟩
theorem w830823.v005054 (h : w830823 ε H Res s) (k : w830823 ε H Res t) (c : u ⊆ s ∪ t) : w830823 ε H Res u := by
  classical
  obtain ⟨C, h⟩ := h
  obtain ⟨C', k⟩ := k
  refine ⟨C + C', fun T S v hT hS hc => ?_⟩
  rw [← Finset.card_filter_add_card_filter_not (· ∈ s), Nat.cast_add, add_mul] at hc
  rcases lt_or_lt_of_add_lt_add hc with e | e
  · obtain ⟨p, hp, p', hp', r⟩ := h T _ v hT (fun p m => ⟨(Finset.mem_filter.1 m).2, (hS p (Finset.mem_filter.1 m).1).2⟩) e
    exact ⟨p, (Finset.mem_filter.1 hp).1, p', (Finset.mem_filter.1 hp').1, r⟩
  · obtain ⟨p, hp, p', hp', r⟩ := k T _ v hT (fun p m => ⟨(c (hS p (Finset.mem_filter.1 m).1).1).resolve_left
      (Finset.mem_filter.1 m).2, (hS p (Finset.mem_filter.1 m).1).2⟩) e
    exact ⟨p, (Finset.mem_filter.1 hp).1, p', (Finset.mem_filter.1 hp').1, r⟩
end

theorem w808087 {Q : ℂ → Prop} (h : ∀ᶠ s in 𝓝 0, Q s) : ∃ r : ℂ, (∀ t ∈ ball (0 : ℂ) 1, Q (r * t)) ∧
    ∀ R : ℂ → Prop, (∀ t ∈ ball (0 : ℂ) 1, R (r * t)) → ∀ᶠ s in 𝓝 0, R s := by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 h
  refine ⟨r, fun t ht => hb _ ?_, fun R e => ?_⟩
  · rw [mem_ball_zero_iff] at ht ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_lt_of_lt_one_right hr ht
  · filter_upwards [ball_mem_nhds (0 : ℂ) hr] with s hs
    rw [← mul_div_cancel₀ s (ofReal_ne_zero.2 hr.ne')]
    refine e _ ?_
    rw [mem_ball_zero_iff] at hs ⊢
    rwa [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, div_lt_one hr]
theorem w499379 {κ : Type} [Fintype κ] {f : ℂ → κ → ℂ} {r : ℂ} (h : ∀ t ∈ ball (0 : ℂ) 1, AnalyticAt ℂ f (r * t)) :
    w810138.w750543 fun t => f (r * t) := fun i t ht =>
  (DifferentiableAt.comp t (g := fun s => f s i) (f := fun t => r * t) (w402188.2 (h t ht) i).differentiableAt
    (by fun_prop)).differentiableWithinAt

theorem hom {κ : Type} {Q : MvPolynomial κ ℂ} {k : ℕ} (hQ : Q.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) :
    eval (s • x) Q = s ^ k * eval x Q := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have : ∑ i ∈ d.support, d i = k := by simpa [Finsupp.weight_apply, Finsupp.sum] using hQ (mem_support_iff.mp hd)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring
theorem w228561 {A κ : Type} [Fintype κ] {X V : Set A} {θ : A → κ → ℂ} (h : w810138.F.v556251 X (w810138.F.w357546 θ) V) :
    ∃ (n : ℕ) (Q : Fin n → MvPolynomial κ ℂ), ∀ y ∈ X, ∀ x, w810138.w478944 x (θ y) → (y ∈ V ↔ ∀ i, eval x (Q i) = 0) := by
  obtain ⟨T, hT, rfl⟩ := h
  obtain ⟨n, Q, hQ⟩ := w810138.v028199.w553333 {Q : MvPolynomial κ ℂ | (∃ k, Q.IsHomogeneous k) ∧ (fun y => eval (θ y) Q) ∈ T}
  refine ⟨n, Q, fun y hy x ⟨s, s0, e⟩ => ?_⟩
  rw [hQ]
  refine ⟨fun m Q ⟨⟨k, hk⟩, q⟩ => ?_, fun m => ⟨hy, fun f hf => ?_⟩⟩
  · have : eval (θ y) Q = 0 := m.2 _ q
    rw [e, hom hk] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ s0)
  · obtain ⟨k, Q, hk, -, rfl⟩ := hT hf
    change eval (θ y) Q = 0
    rw [e, hom hk, m Q ⟨⟨k, hk⟩, hf⟩, mul_zero]

def w553964 (q : ℂ) : ℂ := log q / (2 * Real.pi * I) - I
theorem w895328 {u : ℂ} (h : ‖u‖ ≤ 1 / 4) :
    w553964 (exp (2 * Real.pi * I * (u + I))) = u ∧ AnalyticAt ℂ w553964 (exp (2 * Real.pi * I * (u + I))) := by
  have i : (2 * Real.pi * I * (u + I)).im = 2 * Real.pi * u.re := by simp
  have b := abs_le.1 ((abs_re_le_norm u).trans h)
  have p := Real.pi_pos
  have c : (2 * Real.pi * I * (u + I)).im < Real.pi := by rw [i]; nlinarith
  have l := log_exp (x := 2 * Real.pi * I * (u + I)) (by rw [i]; nlinarith) c.le
  refine ⟨by rw [w553964, l, mul_div_cancel_left₀ _ two_pi_I_ne_zero, add_sub_cancel_right], ((analyticAt_clog
    (mem_slitPlane_iff_arg.2 ⟨?_, exp_ne_zero _⟩)).div analyticAt_const two_pi_I_ne_zero).sub analyticAt_const⟩
  rw [← log_im, l]
  exact c.ne

section
variable {m k : ℕ} (M : ℕ) (r : ℝ)
def P (ζ : Fin (m + k) → ℂ) : (Fin m → ℂ) × (Fin k → ℂ) :=
  (fun j => 2 * M * ζ (Fin.castAdd k j) - I * r, fun i => ζ (Fin.natAdd m i) - I)
theorem w976658 {X : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {ζ : X → Fin (m + k) → ℂ} (h : w863079 𝓡 ζ) :
    (w863079 𝓡 fun x => (P M r (ζ x)).1) ∧ w863079 𝓡 fun x => (P M r (ζ x)).2 :=
  ⟨fun _ => sub_mem (mul_mem (𝓡.algebraMap_mem (2 * M)) (h _)) (𝓡.algebraMap_mem (I * r)),
    fun _ => sub_mem (h _) (𝓡.algebraMap_mem I)⟩
theorem w331979 : Continuous (P (m := m) (k := k) M r) := by unfold P; fun_prop
theorem w890105 (ζ : Fin (m + k) → ℂ) {s : Fin (m + k) → ℂ} (h : ∀ i, s (Fin.natAdd m i) = 0) :
    P M r (ζ + s) = ((2 * M : ℂ) • fun j => s (Fin.castAdd k j), 0) + P M r ζ :=
  Prod.ext (funext fun j => by simp [P]; ring) (funext fun i => by simp [P, h])
variable {M} (h : 0 < M)
include h
theorem v132643 : (2 * M : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 h.ne')
theorem w962326 : Function.Injective (P (m := m) (k := k) M r) := fun ζ ζ' e => funext (Fin.addCases
  (fun j => mul_left_cancel₀ (v132643 h) (sub_left_injective (congrFun (congrArg Prod.fst e) j)))
  fun i => sub_left_injective (congrFun (congrArg Prod.snd e) i))
theorem w441428 : Function.Surjective (P (m := m) (k := k) M r) := fun p =>
  ⟨Fin.addCases (fun j => (p.1 j + I * r) / (2 * M)) fun i => p.2 i + I,
    Prod.ext (funext fun j => by simp [P, mul_div_cancel₀ _ (v132643 h)]) (funext fun i => by simp [P])⟩
variable {r} {ζ : Fin (m + k) → ℂ} {t : Fin m → ℝ} (e : ‖(-fun j => I * (t j : ℂ), 0) + P M r ζ‖ < r)
include e
theorem w305471 : (∀ j, ‖ζ (Fin.castAdd k j) - I * (t j / (2 * M) : ℝ) - I * (r / (2 * M) : ℝ)‖ ≤ r / (2 * M)) ∧
    ‖(P M r ζ).2‖ < r := by
  refine ⟨fun j => ?_, by simpa using (norm_snd_le _).trans_lt e⟩
  have := ((norm_le_pi_norm _ j).trans (norm_fst_le _)).trans_lt e
  have c : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  rw [le_div_iff₀' (by positivity), show (2 * M : ℝ) = ‖(2 * M : ℂ)‖ by simp, ← norm_mul]
  refine le_of_eq_of_le (congrArg _ ?_) this.le
  simp [P]
  field_simp
  ring
theorem box (w575353 : 0 < r) (r1 : r ≤ 1 / 4) (ht : ∀ j, 0 ≤ t j) : (∀ j, 0 ≤ (ζ j).im ∧ |(ζ j).re| ≤ 1) ∧
    (∀ j, ‖ζ (Fin.castAdd k j) - I * (t j / (2 * M) : ℝ)‖ ≤ 2) ∧ (∀ i, ‖ζ (Fin.natAdd m i)‖ ≤ 2) ∧
      ∀ j, -r < ((P M r ζ).1 j).im := by
  obtain ⟨a, b⟩ := w305471 h e
  have b' : ∀ i, ‖ζ (Fin.natAdd m i) - I‖ < r := fun i => (norm_le_pi_norm (P M r ζ).2 i).trans_lt b
  have w064955 : (1 : ℝ) ≤ M := by exact_mod_cast h
  have s : r / (2 * M) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have s0 : 0 ≤ r / (2 * M) := by positivity
  have c1 : ∀ j, 0 ≤ (ζ (Fin.castAdd k j)).im ∧ |(ζ (Fin.castAdd k j)).re| ≤ 1 := fun j => by
    have t0 : 0 ≤ t j / (2 * M) := div_nonneg (ht j) (by positivity)
    have u := (abs_le.1 ((abs_im_le_norm _).trans (a j))).1
    have v := (abs_re_le_norm _).trans (a j)
    simp only [sub_im, sub_re, mul_im, mul_re, I_re, I_im, ofReal_re, ofReal_im, zero_mul, one_mul, mul_zero, sub_zero,
      zero_add] at u v
    exact ⟨by linarith, v.trans s⟩
  have c2 : ∀ i, 0 ≤ (ζ (Fin.natAdd m i)).im ∧ |(ζ (Fin.natAdd m i)).re| ≤ 1 := fun i => by
    have u := (abs_lt.1 ((abs_im_le_norm _).trans_lt (b' i))).1
    have v := (abs_re_le_norm _).trans_lt (b' i)
    simp only [sub_im, sub_re, I_re, I_im, sub_zero] at u v
    exact ⟨by linarith, by linarith⟩
  refine ⟨Fin.addCases c1 c2, fun j => (norm_le_norm_sub_add _ _).trans (add_le_add (a j) le_rfl |>.trans ?_),
    fun i => (norm_le_norm_sub_add _ I).trans (by rw [norm_I]; linarith [b' i]), fun j => ?_⟩
  · rw [norm_mul, norm_I, one_mul, Complex.norm_of_nonneg s0]
    linarith
  · have u := (abs_lt.1 ((abs_im_le_norm _).trans_lt (((norm_le_pi_norm _ j).trans (norm_fst_le _)).trans_lt e))).1
    simp only [Prod.fst_add, Pi.add_apply, Pi.neg_apply, add_im, neg_im, mul_im, I_re, I_im, ofReal_re, zero_mul, one_mul,
      zero_add] at u
    linarith [ht j]
end

def w657071 (σ : Type) : Subalgebra ℂ ((σ → ℂ) → ℂ) where
  carrier := {f | ∃ Q : MvPolynomial σ ℂ, ∀ x, eval x Q = f x}
  mul_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a * b, fun x => by rw [map_mul, ha, hb]; rfl⟩
  add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, fun x => by rw [map_add, ha, hb]; rfl⟩
  algebraMap_mem' c := ⟨C c, fun _ => eval_C c⟩
def v152324 {n : ℕ} (d : Fin n × Fin n → ℂ) : w427199 n ℂ := of fun i j => d (i, j)

variable {D : w063846} (a : D.w498032) {k : ℕ} (ξ : Fin k → w295602 D.n ℂ) (M : ℕ) (r : ℝ) (x₀ : w295602 D.n ℝ)
theorem rel : ∃ R : (Fin D.n × Fin D.n) ⊕ (Fin D.n × Fin D.n) → MvPolynomial ((Fin D.n × Fin D.n) ⊕ Fin (a.m + k)) ℂ,
    ∀ d ζ, v667774 R d ζ ↔ D.w746031 (v674267 (G a ξ (P M r ζ)) * v152324 d * G a ξ (P M r ζ)) x₀ := by
  obtain ⟨p1, p2⟩ := w976658 M r (𝓡 := w657071 ((Fin D.n × Fin D.n) ⊕ Fin (a.m + k))) (ζ := fun x j => x (.inr j))
    fun j => ⟨X _, fun _ => eval_X _⟩
  have g := w991520 a ξ p1 p2
  have v := ((((w508730.const (w825663 D.L ℂ)⁻¹).mul g.v159054).mul (w508730.const (w825663 D.L ℂ))).mul (B := fun x => v152324 fun e => x (.inl e))
    fun i j => ⟨X (.inl (i, j)), fun _ => eval_X _⟩).mul g
  choose w413276 h1 using ((w508730.const (D.pm x₀)).mul v).mul (w508730.const (1 - D.pm x₀))
  choose w565278 h2 using ((w508730.const (1 - D.v132842 x₀)).mul v).mul (w508730.const (D.v132842 x₀))
  refine ⟨Sum.elim (fun e => w413276 e.1 e.2) fun e => w565278 e.1 e.2, fun d ζ => ?_⟩
  simp only [w810138.v028199.v667774, Sum.forall, Prod.forall, Sum.elim_inl, Sum.elim_inr, h1, h2]
  exact and_congr Matrix.ext_iff Matrix.ext_iff

theorem w726535 (w109143 : w781405) (z : Fin a.m → ℂ) (p : (Fin a.m → ℂ) × (Fin k → ℂ)) :
    G a ξ ((z, 0) + p) = D.e2 (a.w366591 z) * G a ξ p := by
  rw [G, G, Prod.fst_add, Prod.snd_add, zero_add, (w109143 D).2.1, mul_assoc]

theorem w246440 : ∃ c : ℝ, 0 ≤ c ∧ ∀ (w : w295602 D.n ℂ) (v : w523590 D.n) i j,
    ‖(ad D.L ℂ w * of v - of v * ad D.L ℂ w) i j‖ ≤ c * ‖w‖ * ‖v‖ := by
  let β : w295602 D.n ℂ →ₗ[ℂ] w523590 D.n →ₗ[ℂ] w523590 D.n := (((LinearMap.mul ℂ (w427199 D.n ℂ) - (LinearMap.mul ℂ (w427199 D.n ℂ)).flip) ∘ₗ
    w447472 D.L ℂ).compl₂ (ofLinearEquiv ℂ).toLinearMap).compr₂ (ofLinearEquiv ℂ).symm.toLinearMap
  let β' : w295602 D.n ℂ →L[ℂ] w523590 D.n →L[ℂ] w523590 D.n :=
    LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ β)
  exact ⟨_, norm_nonneg β', fun w v i j =>
    ((norm_le_pi_norm (β' w v i) j).trans (norm_le_pi_norm (β' w v) i)).trans (β'.le_opNorm₂ w v)⟩

def w617383 (v : w427199 D.n ℤ) : (Fin D.n × Fin D.n) ⊕ Fin k → Fin (a.m + k) → ℤ :=
  Sum.elim (fun e => Fin.addCases (fun j => (ad D.L ℤ (a.N j) * v - v * ad D.L ℤ (a.N j)) e.1 e.2) fun _ => 0)
    fun i => Pi.single (Fin.natAdd a.m i) 1
theorem w552753 (v : w427199 D.n ℤ) (s : Fin (a.m + k) → ℂ) (i : Fin k) : v957874 (w617383 a v) s (.inr i) = s (Fin.natAdd a.m i) := by
  simp only [v957874, w617383, Sum.elim_inr, Pi.single_apply, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
theorem w862470 (v : w427199 D.n ℤ) (s : Fin (a.m + k) → ℂ) (i j : Fin D.n) : v957874 (w617383 a v) s (.inl (i, j)) =
    (ad D.L ℂ (w041377 a ℂ fun j => s (Fin.castAdd k j)) * v.map (Int.cast : ℤ → ℂ) -
      v.map (Int.cast : ℤ → ℂ) * ad D.L ℂ (w041377 a ℂ fun j => s (Fin.castAdd k j))) i j := by
  rw [show v.map (Int.cast : ℤ → ℂ) = (Int.castRingHom ℂ).mapMatrix v from rfl, w341266]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← Finset.sum_sub_distrib, ← smul_sub, ← map_mul,
    ← map_sub]
  simp only [v957874, w617383, Sum.elim_inl, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, Int.cast_zero, zero_mul,
    Finset.sum_const_zero, add_zero, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem w985359 (hM : 0 < M) (B : ℝ) : ∃ c : ℝ, 1 ≤ c ∧ ∀ (v : w427199 D.n ℤ) (T : ℝ), 1 ≤ T → (∀ i j, |(v i j : ℝ)| ≤ T) →
    ∀ (ζ : Fin (a.m + k) → ℂ) (t : Fin a.m → ℝ) y, (∀ j, ‖ζ (Fin.castAdd k j) - I * (t j / (2 * M) : ℝ)‖ ≤ 2) →
      (∀ i, ‖ζ (Fin.natAdd a.m i)‖ ≤ 2) → ‖y + ∑ j, (t j / 2) • fun i => (a.N j i : ℝ)‖ ≤ |B| →
      v.map (Int.cast : ℤ → ℂ) * D.w046811 y = D.w046811 y * v.map (Int.cast : ℤ → ℂ) → ‖v957874 (w617383 a v) ζ‖ ≤ c * T := by
  obtain ⟨c, c0, hc⟩ := w246440 (D := D)
  obtain ⟨c', hc'⟩ := ((isCompact_closedBall (0 : Fin a.m → ℂ) 2).prod
    (isCompact_closedBall (0 : w295602 D.n ℝ) |B|)).exists_bound_of_continuousOn (f := fun p => w041377 a ℂ p.1 + (I / M) • v337716 p.2)
      ((((w041377 a ℂ).continuous_of_finiteDimensional.comp continuous_fst).add (by unfold v337716; fun_prop)).continuousOn)
  have c1 : 0 ≤ c * |c'| := by positivity
  refine ⟨2 + c * |c'|, by linarith, fun v T hT w573381 ζ t y h1 h2 h3 h4 => (pi_norm_le_iff_of_nonneg (by positivity)).2 ?_⟩
  rintro (⟨i, j⟩ | i)
  · have w := (hc' (_, _) ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_two).2 h1),
      mem_closedBall_zero_iff.2 h3⟩).trans (le_abs_self _)
    have e : (w041377 a ℂ fun j => ζ (Fin.castAdd k j) - I * (t j / (2 * M) : ℝ)) +
        (I / M) • v337716 (y + ∑ j, (t j / 2) • fun i => (a.N j i : ℝ)) = (w041377 a ℂ fun j => ζ (Fin.castAdd k j)) + (I / M) • v337716 y := by
      funext i
      simp only [w911169, v337716, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ofReal_add, ofReal_sum, mul_add,
        Finset.mul_sum]
      rw [add_left_comm, add_comm, ← Finset.sum_add_distrib]
      refine congrArg (· + _) (Finset.sum_congr rfl fun j _ => ?_)
      push_cast
      ring
    have n : ‖(fun i j => (v i j : ℂ) : w523590 D.n)‖ ≤ T := (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i =>
      (pi_norm_le_iff_of_nonneg (by linarith)).2 fun j => (Complex.norm_intCast _).trans_le (w573381 i j)
    rw [e] at w
    have b := (hc _ _ i j).trans (mul_le_mul (mul_le_mul_of_nonneg_left w c0) n (norm_nonneg _) c1)
    rw [show of (fun i j => (v i j : ℂ)) = v.map (Int.cast : ℤ → ℂ) from rfl, w945512, map_add, map_smul, ← w945512, ← w945512,
      add_mul, mul_add, smul_mul_assoc, mul_smul_comm, ← w046811, h4, add_sub_add_right_eq_sub, ← w862470] at b
    nlinarith
  · rw [w552753]
    nlinarith [h2 i]

end w581521.N.w082629
