import P.M72813
import P.M29272
import P.M57893

set_option autoImplicit false
noncomputable section
namespace w581521.w964983.B
open Matrix Complex Filter Topology Metric
open w810138 (ex)
open w581521.N (v298013 w165337 w781405 w722121)
open w581521.w964983.P (w350410 w611667)
open w581521.w964983.Y (v185148 mono w038680 w354353 w043041)
variable {D : w063846}

def w830823 (g : w427199 D.n ℂ) (C : ℝ) (c : ℕ) : Prop := ∀ y ∈ D.X,
  (∀ γ, w323984 D.L D.y₀ γ → 1 ≤ C * (1 + ‖y‖) ^ c * ‖D.w825404 (g * v930430 D γ) y‖) ∧ ∀ T : ℝ, 1 ≤ T → ∀ s : Finset (D.X → ℂ),
    (∀ φ ∈ s, ∃ γ, w323984 D.L D.y₀ γ ∧ (φ = fun x => D.w825404 (g * v930430 D γ) x.1) ∧ ‖D.w825404 (g * v930430 D γ) y‖ ≤ T) →
      (s.card : ℝ) ≤ C * ((1 + ‖y‖) * T) ^ c
abbrev w529675 (M : ℕ) (g : w427199 D.n ℂ) : Type := {φ : D.X → ℂ // ∃ γ ∈ D.w499190 M, φ = fun x => D.w825404 (g * v930430 D γ) x.1}
theorem w029762 (γ δ : w473129 D.n) : v930430 D (γ * δ) = v930430 D γ * v930430 D δ := w174642.B.w283727 γ δ
theorem w450672 : v930430 D 1 = 1 := w174642.B.w533388

theorem w488423 (cn : w731612) (lv : F.w249175) (w942729 : w240711) (M : ℕ) {g : w427199 D.n ℂ} {C : ℝ} {c : ℕ} (h : w830823 g C c) :
    ∃ (ι : Type) (G : ι → w427199 D.n ℂ) (i₁ : ι), (∀ y ∈ D.X, D.w825404 (G i₁) y = D.w825404 g y ∧ ∀ i, D.w825404 (G i) y ≠ 0) ∧
      ∀ k, 2 * c + 2 ≤ k → D.w387038 M k (fun y => ∑' i, 1 / D.w825404 (G i) y ^ k) ∧
        ∀ y ∈ D.X, Summable fun i => ‖1 / D.w825404 (G i) y ^ k‖ := by
  choose γ hγ eγ using fun φ : w529675 M g => φ.2
  have ia := fun δ (h : δ ∈ D.w499190 M) => (((lv D M).1 δ).1 h).1
  have ev : ∀ i y (hy : y ∈ D.X), D.w825404 (g * v930430 D (γ i)) y = i.1 ⟨y, hy⟩ := fun i y hy => (congrFun (eγ i) ⟨y, hy⟩).symm
  have co := fun δ h y hy => (cn D).1 _ (w611667 (ia δ h)).1 y hy _ ((w611667 (ia δ h)).2.2 y hy)
  have am := fun δ h y hy => ((w611667 (ia δ h)).2.2 y hy).1
  refine ⟨_, fun i => g * v930430 D (γ i), ⟨_, 1, one_mem _, rfl⟩, fun y hy => ⟨?_, fun i e => ?_⟩, fun k hk => ?_⟩
  · refine (ev _ y hy).trans ?_
    show D.w825404 (g * v930430 D 1) y = _
    rw [w450672, mul_one]
  · have := (h y hy).1 _ (ia _ (hγ i))
    rw [show D.w825404 (g * v930430 D (γ i)) y = 0 from e, norm_zero, mul_zero] at this
    exact absurd this (by norm_num)
  obtain ⟨s1, s2⟩ := w942729 D _ (fun i => g * v930430 D (γ i)) (fun _ _ => 1) (max C 1) c
    (fun _ => ⟨fun _ => 1, differentiableOn_const _, fun _ _ => rfl⟩) (fun y hy => ⟨fun i =>
      ⟨((h y hy).1 _ (ia _ (hγ i))).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (by positivity)) (norm_nonneg _)), norm_one.le.trans (one_le_mul_of_one_le_of_one_le (le_max_right _ _)
          (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (norm_nonneg _))
            (le_add_of_nonneg_right (norm_nonneg _)))))⟩, fun T hT s hs => by
      have := (h y hy).2 T hT (s.map (Function.Embedding.subtype _)) fun φ hφ => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hφ
        exact ⟨_, ia _ (hγ i), eγ i, hs i hi⟩
      rw [Finset.card_map] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩) k hk
  refine ⟨⟨s1, fun δ hδ y hy => ?_⟩, fun y hy => (s2 {y} (Set.singleton_subset_iff.2 hy) isCompact_singleton 1
    one_pos).elim fun _ h => (h y rfl).1⟩
  obtain ⟨r, w830936⟩ : ∃ r : ∀ δ ∈ D.w499190 M, w529675 M g → w529675 M g, ∀ δ h i, ∀ x ∈ D.X,
      D.w825404 (g * v930430 D (γ (r δ h i))) x = D.w825404 (g * v930430 D (γ i * δ)) x :=
    ⟨fun δ h i => ⟨_, γ i * δ, mul_mem (hγ i) h, rfl⟩, fun δ h i x hx => ev _ x hx⟩
  have rr : ∀ δ δ' h h', δ * δ' = 1 → ∀ i, r δ' h' (r δ h i) = i := fun δ δ' h h' e i => Subtype.ext (funext fun x => by
    rw [← ev _ x.1 x.2, ← ev _ x.1 x.2, w830936 _ _ _ _ x.2, w029762, ← mul_assoc, (co δ' h' _ x.2).2.1, w830936 _ _ _ _ (am δ' h' _ x.2),
      ← (co δ' h' _ x.2).2.1, mul_assoc, ← w029762, mul_assoc, e, mul_one])
  show ∑' i, 1 / D.w825404 (g * v930430 D (γ i)) (v089970 δ y) ^ k = D.w825404 (v930430 D δ) y ^ k * ∑' i, 1 / D.w825404 (g * v930430 D (γ i)) y ^ k
  rw [← (Equiv.mk (r δ hδ) (r δ⁻¹ (inv_mem hδ)) (rr _ _ _ _ (mul_inv_cancel _)) (rr _ _ _ _ (inv_mul_cancel _))).tsum_eq
    fun i => 1 / D.w825404 (g * v930430 D (γ i)) y ^ k, ← tsum_mul_left]
  refine tsum_congr fun i => ?_
  rw [Equiv.coe_fn_mk, w830936 _ _ _ _ hy, w029762, ← mul_assoc, (co δ hδ y hy).2.1, mul_pow, one_div, one_div, mul_inv,
    mul_left_comm, mul_inv_cancel₀ (pow_ne_zero _ (co δ hδ y hy).1), mul_one]

theorem val (w109143 : w781405) (cn : w731612) (lv : F.w249175) (w942729 : w240711) (M : ℕ) {g : w427199 D.n ℂ} {C : ℝ} {c : ℕ} (h : w830823 g C c)
    (a : D.w498032) (hg : ∀ z, D.v132842 D.y₀ * g * D.e2 (a.w366591 z) = D.v132842 D.y₀ * g) {x : w295602 D.n ℝ} (hx : x ∈ D.X) :
    ∃ k f l, 0 < k ∧ D.w387038 M k f ∧ l ≠ 0 ∧ ∀ y : ℝ → w295602 D.n ℝ, (∀ t : ℝ, 0 ≤ t → D.w062698 (a.w366591 fun _ => I * t) x (y t)) →
      Tendsto (fun t : ℝ => f (y t) / D.w825404 (D.e2 (a.w366591 fun _ => I * t)) x ^ k) atTop (𝓝 l) := by
  obtain ⟨ι, G, i₁, h1, h2⟩ := w488423 cn lv w942729 M h
  choose p hp using fun i => v185148 a (G i) 1 x
  have hp : ∀ i ζ, (p i).eval ζ = D.w825404 (G i * D.e2 (a.w366591 fun _ => ζ)) x := fun i ζ => (hp i ζ).trans (by
    rw [show (ζ • 1 : Fin a.m → ℂ) = fun _ => ζ from funext fun _ => mul_one ζ])
  choose l hl using fun i => v054060 (p i)
  have co := fun z y t => (cn D).1 _ (w038680 w109143 a z) x hx y t
  have ne : ∀ i (ζ : ℂ), 0 ≤ ζ.im → (p i).eval ζ ≠ 0 := fun i ζ hζ => by
    obtain ⟨y, t⟩ := a.pos (fun _ => ζ) (fun _ => hζ) x hx
    rw [hp, (co _ y t).2.1]
    exact mul_ne_zero ((h1 y t.1).2 i) (co _ y t).1
  have w236842 : ∀ t : ℝ, 0 ≤ t → ∀ i, ‖((p i).eval (I * t))⁻¹‖ ≤ ‖D.w825404 (G i) x‖⁻¹ := fun t ht i => by
    have := mono ((p i).comp (Polynomial.X * Polynomial.C (t : ℂ))) fun ζ hζ => by
      rw [Polynomial.eval_comp]
      exact ne i _ (by simpa using mul_nonneg ht hζ)
    simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, zero_mul] at this
    rw [hp i 0, show (a.w366591 fun _ => 0) = 0 by simp [w063846.w498032.w366591], w043041, mul_one] at this
    rw [norm_inv]
    exact inv_anti₀ (norm_pos_iff.2 ((h1 x hx).2 i)) this
  have nm : ∀ k i, ‖D.w825404 (G i) x‖⁻¹ ^ k = ‖1 / D.w825404 (G i) x ^ k‖ := fun k i => by
    rw [one_div, norm_inv, norm_pow, inv_pow]
  have l1 : l i₁ ≠ 0 := by
    rw [tendsto_nhds_unique (hl i₁) (tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun t ht =>
      congrArg Inv.inv (show D.w825404 g x = _ from ?_)))]
    · exact inv_ne_zero ((h1 x hx).1 ▸ (h1 x hx).2 i₁)
    · obtain ⟨y, t⟩ := a.pos (fun _ => I * t) (fun _ => by simpa using ht) x hx
      rw [hp, (co _ y t).2.1, (h1 y t.1).1, ← (co _ y t).2.1, w063846.w825404, w063846.w825404, ← mul_assoc (D.v132842 D.y₀), hg]
  obtain ⟨m, hm⟩ := w857491 l (2 * c + 2) (Summable.of_nonneg_of_le (fun _ => by positivity) (fun i =>
    (pow_le_pow_left₀ (norm_nonneg _) (le_of_tendsto (hl i).norm ((eventually_ge_atTop 0).mono fun t ht => w236842 t ht i))
      _).trans_eq (nm _ i)) ((h2 _ le_rfl).2 x hx)) l1
  obtain ⟨f1, f2⟩ := h2 (2 * c + 2 + m) (Nat.le_add_right _ _)
  refine ⟨_, _, _, by omega, f1, hm, fun y hy => (tendsto_tsum_of_dominated_convergence (f2 x hx)
    (fun i => (hl i).pow _) ((eventually_ge_atTop 0).mono fun t ht i => ?_)).congr'
      ((eventually_ge_atTop 0).mono fun t ht => ?_)⟩
  · rw [norm_pow, ← nm]
    exact pow_le_pow_left₀ (norm_nonneg _) (w236842 t ht i) _
  · refine Eq.trans (tsum_congr fun i => ?_) tsum_div_const
    rw [hp, (co _ _ (hy t ht)).2.1, inv_pow, mul_pow, div_div, one_div]

theorem w109001 (M : ℕ) (z : ℂ) : ‖ex (z / (2 * M))‖ = Real.exp (-(Real.pi / M * z.im)) := by
  rw [ex, norm_exp, show 2 * (Real.pi : ℂ) * I * (z / (2 * M)) = ((Real.pi / M : ℝ) : ℂ) * (I * z) by push_cast; ring,
    re_ofReal_mul]
  simp

theorem w305471 (ch : w722121) (w109143 : w781405) (cn : w731612) (w541791 : w383603) {M : ℕ} (M0 : 0 < M) (a : D.w498032) {x₀ : w295602 D.n ℝ}
    (hx : x₀ ∈ D.X) {k f} {l : ℂ} (hf : D.w387038 M k f) (w702372 : l ≠ 0)
    (h : ∀ y : ℝ → w295602 D.n ℝ, (∀ t : ℝ, 0 ≤ t → D.w062698 (a.w366591 fun _ => I * t) x₀ (y t)) →
      Tendsto (fun t : ℝ => f (y t) / D.w825404 (D.e2 (a.w366591 fun _ => I * t)) x₀ ^ k) atTop (𝓝 l)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ x in 𝓝[D.X] x₀, ∀ z y, (∀ j, R ≤ (z j).im) → D.w062698 (a.w366591 z) x y →
      ‖l‖ / 2 * ‖D.w825404 (D.e2 (a.w366591 z)) x‖ ^ k ≤ ‖f y‖ := by
  obtain ⟨η, w512593, O, w802905, w538570, -, H⟩ := w541791 D M a {x₀} M0 isCompact_singleton (Set.singleton_subset_iff.2 hx)
  obtain ⟨Θ, w464246, e, -⟩ := H k f hf
  have w179563 : D.co D.y₀ x₀ ∈ O := w538570 ⟨_, rfl, rfl⟩
  have w130284 := (w464246 (0, D.co D.y₀ x₀) ⟨mem_ball_self (Real.exp_pos _), w179563⟩).continuousAt
  have pM : 0 < Real.pi / M := div_pos Real.pi_pos (Nat.cast_pos.2 M0)
  have w654577 : Tendsto (fun t : ℝ => Real.exp (-(Real.pi / M * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop pM)
  choose! y hy using fun (t : ℝ) (ht : 0 ≤ t) => a.pos (fun _ => I * t) (fun _ => by simpa using ht) x₀ hx
  have v : Θ (0, D.co D.y₀ x₀) = l := by
    refine tendsto_nhds_unique ((w130284.tendsto.comp ((tendsto_pi_nhds.2 fun _ => ?_ :
      Tendsto (fun (t : ℝ) (_ : Fin a.m) => ex (I * t / (2 * M))) atTop (𝓝 0)).prodMk_nhds tendsto_const_nhds)).congr'
        ((eventually_ge_atTop 0).mono fun t ht => ?_)) (h y hy)
    · exact tendsto_zero_iff_norm_tendsto_zero.2 (w654577.congr fun t => by rw [w109001]; simp)
    · exact eq_div_of_mul_eq (pow_ne_zero _ ((cn D).1 _ (w038680 w109143 a _) x₀ hx _ (hy t ht)).1)
        (e x₀ hx w179563 (fun _ => I * t) _ (fun _ => by simpa using (neg_lt_zero.2 w512593).trans_le ht) (hy t ht))
  have := w130284.norm.eventually (lt_mem_nhds (show ‖l‖ / 2 < ‖Θ (0, D.co D.y₀ x₀)‖ from v ▸ half_lt_self (norm_pos_iff.2 (v ▸ w702372))))
  rw [nhds_prod_eq] at this
  obtain ⟨A, hA, B, hB, AB⟩ := eventually_prod_iff.1 this
  obtain ⟨r, w575353, hr⟩ := Metric.eventually_nhds_iff.1 hA
  obtain ⟨R, w669257, hR⟩ := ((eventually_ge_atTop 0).and (w654577.eventually (gt_mem_nhds w575353))).exists
  refine ⟨R, w669257, ?_⟩
  filter_upwards [(((ch D).1 _ w350410).1 x₀ hx).eventually (hB.and (w802905.mem_nhds w179563)), self_mem_nhdsWithin] with x b hX z y hz t
  rw [← e x hX b.2 z y (fun j => (neg_lt_zero.2 w512593).trans_le (w669257.trans (hz j))) t, norm_mul, norm_pow]
  refine mul_le_mul_of_nonneg_right (AB (hr ?_) b.1).le (by positivity)
  rw [dist_zero_right, pi_norm_lt_iff w575353]
  exact fun j => (w109001 M _).trans_lt
    ((Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (hz j) pM.le))).trans_lt hR)

theorem comp (w109143 : w781405) (a : D.w498032) {z z' : Fin a.m → ℂ} {x x' y} (hx : x ∈ D.X) (t : D.w062698 (a.w366591 z') x x') :
    D.w062698 (a.w366591 z) x' y ↔ D.w062698 (a.w366591 (z + z')) x y := by
  have := w354353 w109143 hx (w038680 w109143 a z') t (y' := y) (w038680 w109143 a z)
  rwa [← (w109143 D).2.1] at this

def shift (hc : IsClosed D.X) (w109143 : w781405) (a : D.w498032) {R : ℝ} (w669257 : 0 ≤ R) {K : Set (w295602 D.n ℝ)} (hK : IsCompact K)
    (s : K ⊆ a.K) : D.w498032 where
  m := a.m
  N := a.N
  K := {y | ∃ x ∈ K, D.w062698 (a.w366591 fun _ => I * R) x y}
  w115587 := ⟨by
    obtain ⟨B, hB⟩ := a.w236842
    have c1 : Continuous (v337716 : w295602 D.n ℝ → _) := continuous_pi fun i => continuous_ofReal.comp (continuous_apply i)
    have c2 : Continuous D.w046811 := (w174642.B.w447472 D.L ℂ).continuous_of_finiteDimensional.comp c1
    have w915672 : Continuous D.v132842 := (((c2.const_smul I).add (c2.pow 2)).const_smul (2 : ℂ)⁻¹).neg.congr fun _ => rfl
    have w905775 : Continuous fun p : w295602 D.n ℝ × w295602 D.n ℝ => v337716 p.2 - D.e2 (a.w366591 fun _ => I * R) *ᵥ v337716 p.1 :=
      (c1.comp continuous_snd).sub (continuous_const.matrix_mulVec (c1.comp continuous_fst))
    have := ((hK.prod (isCompact_closedBall (-∑ j, (R / 2) • fun i => (a.N j i : ℝ)) B)).inter_right
      ((hc.preimage continuous_snd).inter (isClosed_eq ((w915672.comp continuous_snd).matrix_mulVec w905775) w905775))).image
        continuous_snd
    refine (congrArg IsCompact (Set.ext fun y => ⟨?_, ?_⟩)).mp this
    · rintro ⟨p, ⟨m, t⟩, rfl⟩
      exact ⟨p.1, m.1, t⟩
    · rintro ⟨x, hx, t⟩
      refine ⟨(x, y), ⟨⟨hx, ?_⟩, t⟩, rfl⟩
      rw [mem_closedBall, dist_eq_norm, sub_neg_eq_add]
      exact hB (fun _ => R) (fun _ => w669257) x (s hx) y t, fun _ ⟨_, _, t⟩ => t.1⟩
  ind := a.ind
  w067924 := a.w067924
  pos := a.pos
  w236842 := by
    obtain ⟨B, hB⟩ := a.w236842
    refine ⟨B + ‖∑ j, (R / 2) • fun i => (a.N j i : ℝ)‖, fun t ht x' ⟨x, hx, t1⟩ y t2 => ?_⟩
    have w823203 := (comp w109143 a (z := fun j => I * t j) (a.w115587.2 (s hx)) t1).1 t2
    rw [show ((fun j => I * t j) + fun _ => I * R : Fin a.m → ℂ) = fun j => I * (t j + R : ℝ) from funext fun j => by
      simp [mul_add]] at w823203
    refine le_trans (le_of_eq_of_le (congrArg _ ?_) (norm_sub_le _ _)) (add_le_add
      (hB (fun j => t j + R) (fun j => add_nonneg (ht j) w669257) x (s hx) y w823203) le_rfl)
    simp only [add_div, add_smul, Finset.sum_add_distrib]
    abel

theorem w701320 (hc : Lie.w725101) (ch : w722121) (w109143 : w781405) (lv : F.w249175) (cn : w731612) (w092225 : w388141) (w942729 : w240711) (w541791 : w383603) (sq : w930604)
    (w727136 : w067304) (w356599 : w826153) : w412839 := by
  intro D M P c U y₁ M0 c0 hU
  refine (w304660 {y | y ∈ D.v460018 U y₁ ∧ D.v035323 P c y} {a : D.w498032 | a.K ⊆ D.v460018 U y₁ ∧ (∀ j, w684624 (a.N j) ∈ U) ∧
    ∃ k f, 0 < k ∧ D.w387038 M k f ∧ w135607 a k f} w063846.w498032.set fun 𝒰 hS => ?_).imp fun 𝒞 h =>
      ⟨h.2.1, fun y a b => h.2.2 y ⟨a, b⟩, h.1⟩
  obtain ⟨a, b, x₀, h, pb, hN, w752815, w374815, -, ev⟩ := sq D P c U y₁ 𝒰 c0 hU hS
  obtain ⟨g, C, c', g1, g2⟩ := w356599 D b x₀ h pb
  have hx := pb.mem.1
  choose ρ hρ using fun j => (Submodule.mem_span_range_iff_exists_fun ℝ).1 ((pb.top _).1 (hN j).2)
  obtain ⟨k, f, l, w450000, hf, w702372, w344057⟩ := val w109143 cn lv w942729 M g2 a (fun z => by
    refine (congrArg (D.v132842 D.y₀ * g * D.e2 ·) (funext fun q => ?_)).trans (g1 fun i => ∑ j, z j * ρ j i)
    have : ∀ j, (a.N j q : ℂ) = ∑ i, ρ j i * (b.N i q : ℂ) := fun j => by
      simpa [w729349, w684624] using congrArg ofReal (congrFun (hρ j) q).symm
    simp only [w063846.w498032.w366591, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, this, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm) hx
  obtain ⟨R, w669257, w962180⟩ := w305471 ch w109143 cn w541791 M0 a hx hf w702372 w344057
  have up := fun x hx => a.pos (fun _ => I * R) (fun _ => by simpa using w669257) x hx
  have co := fun x hx y t => (cn D).1 _ (w038680 w109143 a fun _ => I * R) x hx y t
  have w271445 : 0 < ‖D.w825404 (D.e2 (a.w366591 fun _ => I * R)) x₀‖ := (up x₀ hx).elim fun y t => norm_pos_iff.2 (co _ hx y t).1
  have w391106 : ContinuousOn (D.w825404 (D.e2 (a.w366591 fun _ => I * R))) D.X := by
    obtain ⟨φ, p1, p2⟩ := ((w092225 D).2.1 (D.e2 (a.w366591 fun _ => I * R))).1
    exact (p1.continuousOn.comp ((ch D).1 _ w350410).1 (Set.mapsTo_image _ _)).congr p2
  obtain ⟨r, w575353, hr⟩ := (nhdsWithin_hasBasis nhds_basis_closedBall D.X).mem_iff.1
    (w962180.and ((w391106 x₀ hx).norm.eventually (lt_mem_nhds (half_lt_self w271445))))
  obtain ⟨-, -, -, -, ws, -⟩ := w727136 D a U y₁ hU fun j => (hN j).1
  refine ⟨shift (hc _ _ _ D.mem).2.2.2.1 w109143 a w669257 (a.w115587.1.inter_left (isClosed_closedBall (x := x₀) (ε := r)))
    Set.inter_subset_right, ⟨fun y ⟨x, m, t⟩ => ws _ x y (w752815 m.2) t, fun j => (hN j).1, k, f, w450000, hf, _,
      mul_pos (half_pos (norm_pos_iff.2 w702372)) (pow_pos (half_pos w271445) k), fun x' ⟨x, m, t⟩ (z : Fin a.m → ℂ) y
        (hz : ∀ j : Fin a.m, 0 ≤ (z j).im) (t' : D.w062698 (a.w366591 z) x' y) => (?_ : _ * ‖D.w825404 (D.e2 (a.w366591 z)) x'‖ ^ k ≤ _)⟩,
    mem_of_superset (ev R _ (closedBall_mem_nhds x₀ w575353)) fun y ⟨x, m, t, ht, tr⟩ => ?_⟩
  · have hX := a.w115587.2 m.2
    obtain ⟨n1, w570428⟩ := hr ⟨m.1, hX⟩
    refine le_trans ?_ (n1 _ y (fun j => by simpa using hz j) ((comp w109143 a (z := z) hX t).1 t'))
    rw [(w109143 D).2.1 a z fun _ => I * R, (co x hX x' t).2.1 (D.e2 (a.w366591 z)), norm_mul, mul_pow, mul_assoc, mul_comm (_ ^ k)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos w271445).le w570428.le k)
      (pow_nonneg (norm_nonneg _) k)) (half_pos (norm_pos_iff.2 w702372)).le
  · obtain ⟨x', t'⟩ := up x (a.w115587.2 m.2)
    refine ⟨fun j => t j - R, fun j => sub_nonneg.2 (ht j), x', ⟨x, m, t'⟩,
      (comp w109143 a (z := fun j => I * (t j - R : ℝ)) (a.w115587.2 m.2) t').2 ?_⟩
    rwa [show ((fun j => I * (t j - R : ℝ)) + fun _ => I * R : Fin a.m → ℂ) = fun j => I * t j from funext fun j => by
      simp [mul_sub]]

theorem w038768 (sq : w930604) : w149537 := fun D P c c0 =>
  (w304660 {y | D.v035323 P c y} Set.univ w063846.w498032.set fun 𝒰 hS => by
    obtain ⟨a, -, x₀, -, -, -, -, -, -, ev⟩ := sq D P c ⊤ D.y₀ 𝒰 c0 ⟨w350410, fun _ _ _ _ => trivial, fun _ _ => L.w889875⟩
      (mem_of_superset hS fun y h => ⟨⟨h.1, L.w889875⟩, h⟩)
    exact ⟨a, trivial, mem_of_superset (ev 0 _ univ_mem) fun y ⟨x, m, t, ht, tr⟩ => ⟨t, ht, x, m.2, tr⟩⟩).imp
      fun _ h => h.2

end w581521.w964983.B
