import P.M17357
import P.M09232

namespace w239205.T

open CategoryTheory AlgebraicGeometry Matrix w217432 w242173.K Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : w870640} {e : w340002 →+* ℂ} {B : w589644 M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ v790910.w300491 B (e.comp (algebraMap M w340002))} {σ : RingAut ℂ}
namespace w660796

open Metric

theorem w284578.congr {f f' : (Fin g → ℂ) → ℝ} {x} (h : w284578 f x) (k : ∀ᶠ y in 𝓝 x, f' y = f y) :
    w284578 f' x := h.imp fun _ h => (h.and k).mono fun _ a => ⟨a.1.1, a.2.trans a.1.2⟩

theorem w284578.add {f f' : (Fin g → ℂ) → ℝ} {x} (h : w284578 f x) (k : w284578 f' x) :
    w284578 (fun y => f y + f' y) x := by
  obtain ⟨F, h⟩ := h
  obtain ⟨G, k⟩ := k
  exact ⟨F + G, (h.and k).mono fun _ a => ⟨a.1.1.add a.2.1, by simp [a.1.2, a.2.2]⟩⟩

theorem v885381 (k : v885827 Λ) : ∃ D : ℝ, ∀ x, ∃ l ∈ Λ, ‖x - l‖ ≤ D := by
  let L := AddSubgroup.toIntSubmodule Λ
  have : DiscreteTopology L := k.1
  have : IsZLattice ℝ L := ⟨k.2⟩
  obtain ⟨D, hD⟩ := (IsZLattice.isCompact_range_of_periodic L (infDist · (Λ : Set (Fin g → ℂ)))
    (continuous_infDist_pt _) fun z w hw => by
      have := infDist_image (Isometry.of_dist_eq fun a b => dist_add_right a b w) (x := z)
        (t := (Λ : Set (Fin g → ℂ)))
      rwa [show (fun a => a + w) '' (Λ : Set (Fin g → ℂ)) = Λ from Set.ext fun y =>
        ⟨fun ⟨a, ha, e⟩ => e ▸ add_mem ha hw, fun hy => ⟨y - w, sub_mem hy hw, sub_add_cancel _ _⟩⟩]
        at this).bddAbove
  refine ⟨D + 1, fun x => ?_⟩
  obtain ⟨l, l1, w079641⟩ := (infDist_lt_iff ⟨0, Λ.zero_mem⟩).1 ((hD ⟨x, rfl⟩).trans_lt (lt_add_one D))
  exact ⟨l, l1, (dist_eq_norm x l ▸ w079641).le⟩

theorem trans {φ} (h : w111766 Λ R) (m : w555373 Λ R φ) {W q W' q' l z} (a : R W q) (a' : R W' q')
    (hl : l ∈ Λ) (hz : z ∈ W) (hz' : z + l ∈ W') :
    w284578 (fun y => φ W' q' (y + l) - φ W q y) z := by
  have b := h.w443008 l hl _ _ a'
  obtain ⟨c, c1, c2⟩ := h.rel _ _ _ _ a b
  obtain ⟨d, d1, d2⟩ := h.rel _ _ _ _ b a
  rw [Set.inter_comm] at d1 d2
  have o := (h.w499379 _ _ a).1.inter (h.w499379 _ _ b).1
  have k : ∀ y ∈ W ∩ (· + l) ⁻¹' W', c y ≠ 0 ∧ φ W' q' (y + l) - φ W q y = Real.log ‖c y‖ :=
    fun y hy => by
      have n := o.mem_nhds hy
      have fr := ((h.w499379 _ _ a).2.2 y hy.1).and_eventually n
      have t1 := (c1.continuousOn.continuousAt n).tendsto
      have e1 : d y * c y = 1 := tendsto_nhds_unique_of_frequently_eq
        ((d1.continuousOn.continuousAt n).tendsto.mul t1) tendsto_const_nhds (fr.mono fun x hx => by
          have := d2 x hx.2
          rw [c2 x hx.2, smul_smul] at this
          exact smul_left_injective ℂ hx.1 (this.symm.trans (one_smul _ _).symm))
      have c0 := right_ne_zero_of_mul_eq_one e1
      have e2 : Real.exp (φ W q y) * ‖c y‖ = Real.exp (φ W' q' (y + l)) :=
        tendsto_nhds_unique_of_frequently_eq
          (((m.cont _ _ a).continuousAt ((h.w499379 _ _ a).1.mem_nhds hy.1)).tendsto.rexp.mul t1.norm)
          (ContinuousAt.comp (f := (· + l)) ((m.cont _ _ a').continuousAt
            ((h.w499379 _ _ a').1.mem_nhds hy.2)) (by fun_prop)).tendsto.rexp (fr.mono fun x hx => by
            have := m.rel _ _ _ _ a a' l hl x hx.2.1 hx.2.2
            rw [c2 x hx.2, norm_smul, ← mul_assoc] at this
            exact mul_right_cancel₀ (norm_ne_zero_iff.2 hx.1) this)
      have := congrArg Real.log e2
      rw [Real.log_mul (Real.exp_ne_zero _) (norm_ne_zero_iff.2 c0), Real.log_exp, Real.log_exp] at this
      exact ⟨c0, by linarith⟩
  have n := o.mem_nhds ⟨hz, hz'⟩
  have c0 := (k z ⟨hz, hz'⟩).1
  refine ⟨fun y => Complex.log (c y / c z) + Real.log ‖c z‖, ?_⟩
  filter_upwards [n, ((c1.continuousOn.continuousAt n).div_const (c z)).eventually
    (Complex.isOpen_slitPlane.mem_nhds (by simp [c0]))]
    with y hy hs
  refine ⟨(((c1.differentiableAt (o.mem_nhds hy)).mul_const (c z)⁻¹).clog hs).add_const _, ?_⟩
  rw [(k y hy).2, Complex.add_re, Complex.log_re, Complex.ofReal_re, norm_div,
    Real.log_div (norm_ne_zero_iff.2 (k y hy).1) (norm_ne_zero_iff.2 c0), sub_add_cancel]

theorem v537254 {r D : ℝ} (hr : 0 < r) (hD : ∀ x, ∃ l ∈ Λ, ‖x - l‖ ≤ D)
    (Ψ : (Fin g → ℂ) → (Fin g → ℂ) → ℝ) (hc : ∀ x, Continuous (Ψ x))
    (rel : ∀ x x', ∀ l ∈ Λ, ∀ y ∈ ball x (10 * r), y + l ∈ ball x' (10 * r) →
      w284578 (fun z => Ψ x' (z + l) - Ψ x z) y) :
    ∃ (u : (Fin g → ℂ) → ℝ) (H : Matrix (Fin g) (Fin g) ℂ), Continuous u ∧
      (∀ l ∈ Λ, ∀ x, u (x + l) = u x) ∧ H.IsHermitian ∧
      ∀ x, w284578 (fun y => Ψ x y + u y + -(Real.pi / 2 * (v229546 H y y).re)) x := by
  obtain ⟨ρ, h⟩ := w871586 (g := g) hr
  obtain ⟨s1, s2⟩ := h.solve hD
  have nb : ∀ (x : Fin g → ℂ) {a : ℝ}, 0 < a → ∀ᶠ y in 𝓝 x, y ∈ ball x (a * r) := fun x _ ha =>
    ball_mem_nhds x (mul_pos ha hr)
  let G := fun x => w691979 ρ (Ψ x) x - Ψ x x
  have g1 : ∀ x, ∀ l ∈ Λ, ∀ y ∈ ball x (8 * r), G (y + l) = w691979 ρ (Ψ x) y - Ψ x y :=
    fun x l hl y hy => by
      have e1 := h.w182711 (x := y) hr fun z hz => rel x (y + l) l hl z
        (ball_subset_ball' (by linarith [mem_ball.1 hy]) hz)
        (by rw [mem_ball, dist_add_right]; linarith [mem_ball.1 hz])
      have e2 := h.add (f := fun z => Ψ (y + l) (z + l) - Ψ x z) (by have := hc; fun_prop) (hc x) y
      have w694113 : w691979 ρ (Ψ (y + l)) (y + l) = _ := (h.congr fun t _ => by
        rw [sub_add_cancel, sub_add_eq_add_sub]).trans e2
      simp only [G]
      linarith
  obtain ⟨u, m, u1, w780697, w991243⟩ := s1 G (continuous_iff_continuousAt.2 fun x =>
    ((h.v275329 (hc x)).continuous.sub (hc x)).continuousAt.congr ((nb x (a := 8) (by norm_num)).mono
      fun y hy => by simpa using (g1 x 0 Λ.zero_mem y hy).symm))
    fun l hl x => g1 x l hl x (mem_ball_self (by positivity))
  let P := fun x y => Ψ x y + u y
  have pc : ∀ x, Continuous (P x) := fun x => (hc x).add u1
  have p1 : ∀ x, ∀ y ∈ ball x (8 * r), w691979 ρ (P x) y = P x y + m := fun x y hy => by
    have := g1 x 0 Λ.zero_mem y hy
    rw [add_zero] at this
    rw [h.add (hc x) u1, w991243, this]
    ring
  have p2 : ∀ x, ∀ y ∈ ball x (8 * r), ContDiffAt ℝ (⊤ : ℕ∞) (P x) y := fun x y hy =>
    ((h.v275329 (pc x)).sub (contDiff_const (c := m))).contDiffAt.congr_of_eventuallyEq
      (Filter.mem_of_superset (isOpen_ball.mem_nhds hy) fun z hz => eq_sub_of_add_eq (p1 x z hz).symm)
  have l1 : ∀ v w x, ∀ l ∈ Λ, ∀ y ∈ ball x (8 * r),
      w499190 (P (y + l)) (y + l) v w = w499190 (P x) y v w := fun v w x l hl y hy => by
    have a := rel x (y + l) l hl y (ball_subset_ball (by linarith) hy) (mem_ball_self (by positivity))
    rw [w921306 (f' := fun z => P x z + (Ψ (y + l) (z + l) - Ψ x z)) (.of_forall fun z => by
      simp only [P, w780697 l hl]; ring), w246466 (p2 x y hy) a.w942729, a.w499190, add_zero]
  have w079641 : ∀ v w x, w499190 (P x) x v w = w499190 (P 0) 0 v w := fun v w => by
    choose Q w087246 w105579 w358612 using fun x => v036057 le_rfl (by positivity : 0 < 4 * r) (by linarith) (p2 x)
    have w862949 : ∀ x, ∀ y ∈ ball x (4 * r), w499190 (P y) y v w = w499190 (Q x) y v w := fun x y hy => by
      have a := l1 v w x 0 Λ.zero_mem y (ball_subset_ball (by linarith) hy)
      have b := w921306 (f := P x) (f' := Q x) (x := y) (l := 0)
        (Filter.mem_of_superset (isOpen_ball.mem_nhds hy) fun z hz => by simpa using (w358612 x z hz).symm) v w
      rw [add_zero] at a b
      exact a.trans b
    refine s2 (fun x => w499190 (P x) x v w) (continuous_iff_continuousAt.2 fun x =>
      (w493094 (w087246 x) v w).continuousAt.congr ((nb x (by norm_num)).mono
        fun y hy => (w862949 x y hy).symm)) (fun l hl x => l1 v w x l hl x (mem_ball_self (by positivity)))
      fun x => ?_
    have a : w284578 (fun _ => m) x := ⟨fun _ => m, .of_forall fun _ => ⟨differentiableAt_const _, rfl⟩⟩
    have b := w921306 (f := w691979 ρ (Q x)) (f' := fun z => P x z + m) (x := x) (l := 0)
      ((nb x one_pos).mono fun z hz => by
        rw [add_zero, ← p1 x z (ball_subset_ball (by linarith) hz)]
        refine h.congr fun t ht => w358612 x _ ?_
        have := dist_triangle (z - t) z x
        rw [dist_eq_norm (z - t) z, sub_sub_cancel_left, norm_neg] at this
        rw [mem_ball] at hz ⊢
        linarith) v w
    rw [add_zero, h.w278436 (w087246 x) (w105579 x), w246466 (p2 x x (mem_ball_self (by positivity))) a.w942729,
      a.w499190, add_zero] at b
    rw [← b]
    refine h.congr fun t ht => w862949 x _ ?_
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
    linarith
  have p0 := p2 0 0 (mem_ball_self (by positivity))
  let J : (Fin g → ℂ) →L[ℝ] (Fin g → ℂ) := Complex.I • ContinuousLinearMap.id ℝ _
  let B := fderiv ℝ (fderiv ℝ (P 0)) 0
  obtain ⟨H, h1, h2, h3⟩ := w098123 (B + B.bilinearComp J J)
    (fun v w => by simp [B, J, symm p0 v, symm p0 (Complex.I • v)])
    fun v w => by simp [J, smul_smul, add_comm]
  refine ⟨u, H, u1, w780697, h1, fun x => w495365 (by positivity : 0 < 8 * r)
    (fun y hy => (p2 x y hy).add h2.contDiffAt) fun y hy v w => ?_⟩
  have a := l1 v w x 0 Λ.zero_mem y hy
  rw [add_zero, w079641] at a
  rw [w246466 (p2 x y hy) h2.contDiffAt, ← a, h3, w499190, w727300 p0, w727300 p0]
  simp [B, J]

end w660796

open w660796 Metric in
theorem w111766.flat (h : w111766 Λ R) (k : v885827 Λ) : ∃ (φ : _) (H : Matrix (Fin g) (Fin g) ℂ),
    w555373 Λ R φ ∧ H.IsHermitian ∧ ∀ W q, R W q → ∀ x ∈ W, ∃ f : (Fin g → ℂ) → ℂ, ∀ᶠ z in 𝓝 x,
      DifferentiableAt ℂ f z ∧ φ W q z = Real.pi / 2 * (v229546 H z z).re + (f z).re := by
  obtain ⟨φ, m⟩ := h.w361798 k
  obtain ⟨D, hD⟩ := v885381 k
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ > 0, ∀ x, ∃ W q, R W q ∧ ball x δ ⊆ W := by
    choose W q a b using h.ex
    obtain ⟨δ, δ0, hδ⟩ := lebesgue_number_lemma_of_metric (isCompact_closedBall 0 D)
      (fun x => (h.w499379 _ _ (b x)).1) fun x _ => Set.mem_iUnion.2 ⟨x, a x⟩
    refine ⟨δ, δ0, fun x => ?_⟩
    obtain ⟨l, l1, w079641⟩ := hD x
    obtain ⟨i, hi⟩ := hδ _ (mem_closedBall_zero_iff.2 w079641)
    exact ⟨_, _, h.w443008 _ (neg_mem l1) _ _ (b i), fun y hy => hi (by
      rwa [mem_ball, sub_eq_add_neg, dist_add_right])⟩
  choose W q a b using hδ
  have lt : 10 * (δ / 20) < δ := by linarith
  choose Ψ p1 _ w042049 using fun x => w354365 (by positivity) lt ((m.cont _ _ (a x)).mono (b x))
  have b' := fun x => (ball_subset_ball lt.le).trans (b x)
  obtain ⟨u, H, u1, w780697, h1, h2⟩ := v537254 (r := δ / 20) (by positivity) hD Ψ p1 fun x x' l hl y hy hy' => by
    refine (trans h m (a x) (a x') hl (b' x hy) (b' x' hy')).congr ?_
    filter_upwards [isOpen_ball.mem_nhds hy, (continuous_add_const l).continuousAt.eventually
      (isOpen_ball.mem_nhds hy')] with z c d
    rw [w042049 _ _ c, w042049 _ _ d]
  refine ⟨fun W q z => φ W q z + u z, H, ⟨fun W q c => (m.cont W q c).add u1.continuousOn,
    fun W q W' q' c c' l hl z hz hz' => ?_⟩, h1, fun W' q' c x hx => ?_⟩
  · rw [w780697 l hl, Real.exp_add, Real.exp_add, mul_right_comm, m.rel _ _ _ _ c c' l hl z hz hz',
      mul_right_comm]
  · obtain ⟨f, hf⟩ := (h2 x).add (trans h m (a x) c Λ.zero_mem (b x (mem_ball_self δ0))
      (by rwa [add_zero]))
    refine ⟨f, ?_⟩
    filter_upwards [hf, ball_mem_nhds x (by positivity : 0 < 10 * (δ / 20))] with z c d
    refine ⟨c.1, ?_⟩
    rw [← c.2, w042049 _ _ d, add_zero]
    ring

end w239205.T
