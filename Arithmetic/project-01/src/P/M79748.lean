import Mathlib

set_option autoImplicit false

open Filter Topology Metric
open scoped Nat

namespace w341306.w179001

theorem v665726 {U : Set ℂ} (o : IsOpen U) (c : IsPreconnected U) {s : ℂ} (m : s ∈ U) {S : Set (ℂ → ℂ)}
    (h : ∀ f ∈ S, f s = 0 ∧ ∃ g ∈ S, ∀ t ∈ U, HasDerivAt f (g t) t) : ∀ f ∈ S, ∀ t ∈ U, f t = 0 := by
  have a : ∀ n, ∀ f ∈ S, iteratedDeriv n f s = 0 := fun n => by
    induction n with
    | zero => exact fun f p => (congrFun iteratedDeriv_zero s).trans (h f p).1
    | succ n ih =>
      intro f p
      obtain ⟨g, q, d⟩ := (h f p).2
      rw [iteratedDeriv_succ', EventuallyEq.iteratedDeriv_eq n (eventuallyEq_of_mem (o.mem_nhds m) fun t u => (d t u).deriv)]
      exact ih g q
  intro f p
  obtain ⟨g, -, d⟩ := (h f p).2
  have w309973 : DifferentiableOn ℂ f U := fun t u => (d t u).differentiableAt.differentiableWithinAt
  obtain ⟨r, w575353, hr⟩ := Metric.isOpen_iff.1 o s m
  refine (w309973.analyticOnNhd o).eqOn_zero_of_preconnected_of_eventuallyEq_zero c m (eventuallyEq_of_mem (ball_mem_nhds s w575353) fun t u => ?_)
  rw [← Complex.taylorSeries_eq_on_ball' u (w309973.mono hr)]
  simp [a _ f p]

variable (k : Type) {A ι : Type} [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] (y : ι → A)

inductive w117227 : ℕ → ℝ → A → Prop
  | w220534 (c : k) : w117227 0 ‖algebraMap k ℂ c‖ (algebraMap k A c)
  | var (i : ι) {e b a} : w117227 e b a → w117227 (e + 1) b (y i * a)
  | add {e b b' a a'} : w117227 e b a → w117227 e b' a' → w117227 e (b + b') (a + a')
  | mono {e e' b b' a} : w117227 e b a → e ≤ e' → b ≤ b' → w117227 e' b' a

variable {k y} {e e' : ℕ} {b b' : ℝ} {a a' : A}

theorem w117227.o153732 (h : w117227 k y e b a) : 0 ≤ b := by
  induction h with
  | w220534 c => exact norm_nonneg _
  | var _ _ p => exact p
  | add _ _ p q => exact add_nonneg p q
  | mono _ _ l p => exact p.trans l

theorem w117227.mul (h : w117227 k y e b a) (h' : w117227 k y e' b' a') : w117227 k y (e + e') (b * b') (a * a') := by
  induction h with
  | w220534 c =>
    rw [zero_add]
    induction h' with
    | w220534 c' => rw [← norm_mul, ← map_mul, ← map_mul]; exact .w220534 _
    | var i _ p => rw [mul_left_comm]; exact .var i p
    | add _ _ p q => rw [mul_add, mul_add]; exact p.add q
    | mono _ l m p => exact p.mono l (mul_le_mul_of_nonneg_left m (norm_nonneg _))
  | var i _ p => rw [mul_assoc, add_right_comm]; exact .var i p
  | add _ _ p q => rw [add_mul, add_mul]; exact p.add q
  | mono _ l m p => exact p.mono (Nat.add_le_add_right l _) (mul_le_mul_of_nonneg_right m h'.o153732)

theorem ex (t : Algebra.adjoin k (Set.range y) = ⊤) (a : A) : ∃ e b, w117227 k y e b a := by
  induction (t.ge Algebra.mem_top : a ∈ Algebra.adjoin k (Set.range y)) using Algebra.adjoin_induction with
  | mem x h =>
    obtain ⟨i, rfl⟩ := h
    have := w117227.var (y := y) i (.w220534 (1 : k))
    rw [map_one (algebraMap k A), mul_one] at this
    exact ⟨_, _, this⟩
  | algebraMap c => exact ⟨_, _, .w220534 c⟩
  | add _ _ _ _ p q =>
    obtain ⟨e, b, p⟩ := p
    obtain ⟨e', b', q⟩ := q
    exact ⟨e + e', _, (p.mono le_self_add le_rfl).add (q.mono le_add_self le_rfl)⟩
  | mul _ _ _ _ p q =>
    obtain ⟨e, b, p⟩ := p
    obtain ⟨e', b', q⟩ := q
    exact ⟨_, _, p.mul q⟩

theorem w117227.val (h : w117227 k y e b a) (ψ : A →ₐ[k] ℂ) {R : ℝ} (r : 1 ≤ R) (l : ∀ i, ‖ψ (y i)‖ ≤ R) : ‖ψ a‖ ≤ b * R ^ e := by
  induction h with
  | w220534 c => rw [ψ.commutes, pow_zero, mul_one]
  | var i _ p => rw [map_mul, norm_mul, pow_succ', mul_left_comm]; exact mul_le_mul (l i) p (norm_nonneg _) (zero_le_one.trans r)
  | add _ _ p q => rw [map_add, add_mul]; exact (norm_add_le _ _).trans (add_le_add p q)
  | mono h u m p => exact p.trans (mul_le_mul m (pow_le_pow_right₀ r u) (pow_nonneg (zero_le_one.trans r) _) (h.o153732.trans m))

variable {D : Derivation k A A} {c : ℕ} {B : ℝ}

theorem w117227.w107538 (w858269 : 0 ≤ B) (d : ∀ i, w117227 k y c B (D (y i))) (h : w117227 k y e b a) : w117227 k y (e + c) (b * (B * e)) (D a) := by
  induction h with
  | w220534 c =>
    rw [D.map_algebraMap, ← map_zero (algebraMap k A)]
    exact (w117227.w220534 0).mono (Nat.zero_le _) (by simp)
  | var i h p =>
    rw [D.leibniz, smul_eq_mul, smul_eq_mul, add_right_comm, Nat.cast_succ, mul_add_one, mul_add]
    exact (p.var i).add ((h.mul (d i)).mono (Nat.le_succ _) le_rfl)
  | add _ _ p q => rw [map_add, add_mul]; exact p.add q
  | mono h l m p => exact p.mono (Nat.add_le_add_right l _) (mul_le_mul m (mul_le_mul_of_nonneg_left (Nat.cast_le.2 l) w858269) (by positivity) (h.o153732.trans m))

theorem w117227.v078602 (w858269 : 0 < B) (d : ∀ i, w117227 k y c B (D (y i))) (h : w117227 k y e b a) (ψ : A →ₐ[k] ℂ) {R : ℝ} (r : 1 ≤ R) (l : ∀ i, ‖ψ (y i)‖ ≤ R) :
    Summable fun n => (2 * B * (c + 1) * R ^ c)⁻¹ ^ n / n ! * ‖ψ ((D.toLinearMap ^ n) a)‖ := by
  have it : ∀ n, w117227 k y (e + n * c) (b * ∏ j ∈ Finset.range n, B * (e + j * c : ℕ)) ((D.toLinearMap ^ n) a) := fun n => by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      rw [pow_succ', Finset.prod_range_succ, ← mul_assoc, Nat.succ_mul, ← add_assoc]
      exact ih.w107538 w858269.le d
  have w669257 := one_pos.trans_le r
  refine .of_nonneg_of_le (fun n => by positivity) (fun n => mul_le_mul_of_nonneg_left ((it n).val ψ r l) (by positivity))
    (summable_of_ratio_norm_eventually_le one_half_lt_one ((eventually_ge_atTop e).mono fun n hn => ?_))
  have p := (it n).o153732
  have q : ((e + n * c : ℕ) : ℝ) / ((c + 1) * (n + 1)) ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast (by nlinarith : e + n * c ≤ (c + 1) * (n + 1)))
  rw [Finset.prod_range_succ, ← mul_assoc b]
  generalize b * ∏ j ∈ Finset.range n, B * (e + j * c : ℕ) = P at p ⊢
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  refine le_of_eq_of_le ?_ (mul_le_of_le_one_right (by positivity) q)
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ, Nat.succ_mul, ← add_assoc, pow_add R _ c]
  field_simp

theorem v239065 {ρ : ℝ} (w873201 : 0 < ρ) (ψ : A →ₐ[k] ℂ) (h : ∀ a, Summable fun n => ρ ^ n / n ! * ‖ψ ((D.toLinearMap ^ n) a)‖) : ∃ Φ : ℂ → A →ₐ[k] ℂ, Φ 0 = ψ ∧
    ∀ s ∈ ball (0 : ℂ) ρ, (∀ a, HasDerivAt (fun t => Φ t a) (Φ s (D a)) s) ∧ ∀ e u, D e = e * u → ψ e ≠ 0 → Φ s e ≠ 0 := by
  have pc := (convex_ball (0 : ℂ) ρ).isPreconnected
  have m0 : (0 : ℂ) ∈ ball 0 ρ := mem_ball_self w873201
  have w236842 : ∀ a n, ∀ s ∈ ball (0 : ℂ) ρ, ‖s ^ n / n ! * ψ ((D.toLinearMap ^ n) a)‖ ≤ ρ ^ n / n ! * ‖ψ ((D.toLinearMap ^ n) a)‖ := fun a n s m => by
    rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
    gcongr
    exact (mem_ball_zero_iff.1 m).le
  have w942729 := fun a s m => Summable.of_norm_bounded (h a) fun n => w236842 a n s m
  obtain ⟨F, hF⟩ : ∃ F : ℂ → A → ℂ, ∀ s a, F s a = ∑' n, s ^ n / n ! * ψ ((D.toLinearMap ^ n) a) := ⟨_, fun _ _ => rfl⟩
  have sh : ∀ a, ∀ s ∈ ball (0 : ℂ) ρ, F s a = ψ a + ∑' n, s ^ (n + 1) / (n + 1) ! * ψ ((D.toLinearMap ^ n) (D a)) := fun a s m => by
    rw [hF, (w942729 a s m).tsum_eq_zero_add]
    simp [pow_succ]
  have w085608 : ∀ a, F 0 a = ψ a := fun a => by simp [sh a 0 m0]
  have ad : ∀ a b, ∀ s ∈ ball (0 : ℂ) ρ, F s (a + b) = F s a + F s b := fun a b s m => by
    simp only [hF, map_add, mul_add, (w942729 a s m).tsum_add (w942729 b s m)]
  have cs : ∀ c, ∀ s ∈ ball (0 : ℂ) ρ, F s (algebraMap k A c) = algebraMap k ℂ c := fun c s m => by simp [sh _ s m]
  have w726233 : ∀ a, ∀ s ∈ ball (0 : ℂ) ρ, HasDerivAt (F · a) (F s (D a)) s := fun a s m => by
    rw [hF]
    refine ((hasDerivAt_tsum_of_isPreconnected (h (D a)) isOpen_ball pc (fun n t _ => ?_) (w236842 (D a)) m0 (by simp) m).const_add (ψ a)).congr_of_eventuallyEq
      (eventuallyEq_of_mem (isOpen_ball.mem_nhds m) (sh a))
    refine (((hasDerivAt_pow (n + 1) t).div_const _).mul_const _).congr_deriv ?_
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel, mul_div_mul_left _ _ (Nat.cast_ne_zero.2 n.succ_ne_zero)]
  have w222759 : ∀ a b, ∀ s ∈ ball (0 : ℂ) ρ, F s (a * b) = F s a * F s b := fun a b s m => sub_eq_zero.1 (v665726 isOpen_ball pc m0
    (S := AddSubmonoid.closure (Set.range fun (p : A × A) t => F t (p.1 * p.2) - F t p.1 * F t p.2)) (fun f p => by
      induction p using AddSubmonoid.closure_induction with
      | mem _ p =>
        obtain ⟨⟨a, b⟩, rfl⟩ := p
        refine ⟨by simp [w085608], _, add_mem (AddSubmonoid.subset_closure ⟨(a, D b), rfl⟩) (AddSubmonoid.subset_closure ⟨(b, D a), rfl⟩), fun t u =>
          ((w726233 (a * b) t u).sub ((w726233 a t u).mul (w726233 b t u))).congr_deriv ?_⟩
        rw [D.leibniz, ad _ _ t u, smul_eq_mul, smul_eq_mul, Pi.add_apply]
        ring
      | zero => exact ⟨rfl, 0, zero_mem _, fun t _ => hasDerivAt_const t 0⟩
      | add f g _ _ p q =>
        obtain ⟨p, f', p1, p2⟩ := p
        obtain ⟨q, g', w087246, w105579⟩ := q
        exact ⟨by rw [Pi.add_apply, p, q, add_zero], _, add_mem p1 w087246, fun t u => (p2 t u).add (w105579 t u)⟩) _ (AddSubmonoid.subset_closure ⟨(a, b), rfl⟩) s m)
  have : ∀ s, ∃ Ψ : A →ₐ[k] ℂ, s ∈ ball (0 : ℂ) ρ → ∀ a, Ψ a = F s a := fun s => by
    by_cases m : s ∈ ball (0 : ℂ) ρ
    · exact ⟨⟨⟨⟨⟨F s, by simpa using cs 1 s m⟩, fun a b => w222759 a b s m⟩, by simpa using cs 0 s m, fun a b => ad a b s m⟩, fun c => cs c s m⟩, fun _ _ => rfl⟩
    · exact ⟨ψ, fun u => (m u).elim⟩
  choose Φ hΦ using this
  refine ⟨Φ, AlgHom.ext fun a => (hΦ 0 m0 a).trans (w085608 a), fun s m => ⟨fun a => ?_, fun e u p n z => n ?_⟩⟩
  · rw [hΦ s m]
    exact (w726233 a s m).congr_of_eventuallyEq (eventuallyEq_of_mem (isOpen_ball.mem_nhds m) fun t v => hΦ t v a)
  · rw [← w085608, ← mul_one e]
    refine v665726 isOpen_ball pc m (S := Set.range fun w t => F t (e * w)) ?_ _ ⟨1, rfl⟩ 0 m0
    rintro _ ⟨w, rfl⟩
    refine ⟨(w222759 e w s m).trans (mul_eq_zero_of_left ((hΦ s m e).symm.trans z) _), _, ⟨D w + w * u, rfl⟩, fun t v => (w726233 (e * w) t v).congr_deriv (congrArg (F t) ?_)⟩
    rw [D.leibniz, p, smul_eq_mul, smul_eq_mul]
    ring

theorem all [Finite ι] (D : Derivation k A A) (t : Algebra.adjoin k (Set.range y) = ⊤) : ∃ c B, 0 < B ∧ ∀ i, w117227 k y c B (D (y i)) := by
  choose e b h using fun i => ex t (D (y i))
  obtain ⟨c, hc⟩ := (Set.finite_range e).bddAbove
  obtain ⟨B, hB⟩ := (Set.finite_range b).bddAbove
  exact ⟨c, max B 1, lt_max_of_lt_right one_pos, fun i => (h i).mono (hc ⟨i, rfl⟩) (le_max_of_le_left (hB ⟨i, rfl⟩))⟩

end w341306.w179001
