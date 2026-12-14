import P.M07258
import P.M96404

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.M
open Matrix Filter Topology w581521.L w581521.E w581521.E.w590302
variable {r : ℕ} [Fact r.Prime] {D : w063846} {Z : w295602 D.n ℚ_[r]}

theorem w048850 {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℚ_[r] 𝔸] {G : Submonoid 𝔸} {X Y : 𝔸} (b : w488775 G) (h : w599387 r G X) (h' : w599387 r G Y) :
    w599387 r G (X * Y - Y * X) := by
  choose k w456038 a a1 a2 using fun i : ℕ => ((eventually_ge_atTop i).and (h (1 / (i + 1)) Nat.one_div_pos_of_nat)).exists
  choose g g1 g2 w731638 using fun i => (b _ (a1 i)).2
  have ta : Tendsto a atTop (𝓝 X) := tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ => norm_nonneg _) (fun i => (a2 i).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  have tg : Tendsto g atTop (𝓝 1) := tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (g := fun i => ‖(r : ℚ_[r]) ^ k i • a i‖)
    (fun _ => norm_nonneg _) (fun i => by
      rw [← g2 i, add_mul, one_mul, sub_add_cancel_left, norm_neg]; exact w962180 (b _ (g1 i)).1 _)
    (by simpa using (((w978236 (l := r)).comp (tendsto_atTop_mono w456038 tendsto_id)).smul ta).norm))
  refine w599387.v417229.mem_of_tendsto (mul_one (X * Y - Y * X) ▸ ((ta.mul_const Y).sub (ta.const_mul Y)).mul tg) (.of_forall fun i => ?_)
  have := (w590302.v833398 r G).smul_mem ((r : ℚ_[r]) ^ k i)⁻¹ ((w590302.v833398 r G).sub_mem (h'.conj b (a1 i) (g1 i) (g2 i)) h')
  rwa [show (1 + (r : ℚ_[r]) ^ k i • a i) * Y * g i - Y = (r : ℚ_[r]) ^ k i • ((a i * Y - Y * a i) * g i) by
    rw [← smul_mul_assoc, smul_sub, ← smul_mul_assoc, ← mul_smul_comm]
    linear_combination (norm := noncomm_ring) Y * g2 i, inv_smul_smul₀ (pow_ne_zero _ w702372)] at this
theorem w946844 (h : IsNilpotent (ad D.L ℚ_[r] Z)) : ∃ a : ℚ_[r] → w427199 D.n ℚ_[r], Continuous a ∧ a 0 = ad D.L _ Z ∧
    ∀ t, w959722 D (t • Z) = 1 + t • a t := by
  obtain ⟨N, e⟩ := h
  refine ⟨fun t => ∑ m ∈ Finset.range (N + 1), t ^ m • ((m + 1).factorial : ℚ)⁻¹ • ad D.L _ Z ^ (m + 1), by fun_prop,
    by simp [Finset.sum_range_succ'], fun t => ?_⟩
  rw [w959722, w758509, IsNilpotent.exp_eq_sum (k := N + 2) (by rw [smul_pow, pow_add _ N, pow_add _ N, e, zero_mul, smul_zero]),
    Finset.sum_range_succ', add_comm, Finset.smul_sum]
  exact congrArg₂ _ (by simp) (Finset.sum_congr rfl fun m _ => by rw [smul_pow, smul_comm, smul_smul t, pow_succ' t])
theorem w894540 (h : IsNilpotent (ad D.L ℚ_[r] Z)) : w959722 D Z * w959722 D (-Z) = 1 := by rw [w959722, w959722, w846479]; exact h.exp_mul_exp_neg_self
theorem w575481 (h : IsNilpotent (ad D.L ℚ_[r] Z)) (t : ℚ_[r]) : IsNilpotent (ad D.L _ (t • Z)) := w758509 t Z ▸ h.smul t
def w766109 (h : IsNilpotent (ad D.L ℚ_[r] Z)) (t : ℚ_[r]) : GL (Fin D.n) ℚ_[r] :=
  ⟨w959722 D (t • Z), w959722 D (-(t • Z)), w894540 (w575481 h t), mul_eq_one_comm.1 (w894540 (w575481 h t))⟩
theorem w697604 (h : IsNilpotent (ad D.L ℚ_[r] Z)) : Continuous (w766109 h) ∧ w766109 h 0 = 1 := by
  obtain ⟨a, c, -, e⟩ := w946844 h
  have : Continuous fun t : ℚ_[r] => w959722 D (t • Z) := by simp only [e]; fun_prop
  exact ⟨Units.continuous_iff.2 ⟨this, (this.comp continuous_neg).congr fun t => congrArg (w959722 D) (neg_smul t Z)⟩,
    Units.ext ((e 0).trans (by simp))⟩

theorem w955998 : w971083 := by
  intro D r _ S N hN w902116
  let G : Submonoid (w427199 D.n ℚ_[r]) :=
    { carrier := {g | w954675 D.L g ∧ (g ∈ S ∧ ‖g‖ ≤ 1) ∧ ∃ g', (g' ∈ S ∧ ‖g'‖ ≤ 1) ∧ g * g' = 1}
      one_mem' := ⟨fun x => by simp, ⟨one_mem _, v551004⟩, 1, ⟨one_mem _, v551004⟩, mul_one 1⟩
      mul_mem' := fun {g k} ⟨a, b, g', c, d⟩ ⟨a', b', k', c', d'⟩ => ⟨a.mul a', ⟨mul_mem b.1 b'.1, (w110838 b.2 _).trans b'.2⟩, k' * g',
        ⟨mul_mem c'.1 c.1, (w110838 c'.2 _).trans c.2⟩, by rw [mul_assoc, ← mul_assoc k, d', one_mul, d]⟩ }
  have w236842 : w488775 G := fun g ⟨a, b, g', c, d⟩ => ⟨b.2, g', ⟨a.v308409 d, c, g, b, mul_eq_one_comm.1 d⟩, d, mul_eq_one_comm.1 d⟩
  have al := w902116 ((w590302.v833398 r G).comap (w447472 D.L ℚ_[r])) (fun x a y b => show w599387 r G (ad D.L _ (ad D.L _ x *ᵥ y)) from
    w343292 x y ▸ w048850 w236842 a b) fun Z m ε e => by
      obtain ⟨n, s⟩ := hN Z m
      obtain ⟨a, c, a0, w986238⟩ := w946844 n
      have k : ∀ᶠ t : ℚ_[r] in 𝓝 0, w959722 D (t • Z) ∈ S ∧ ‖w959722 D (t • Z)‖ ≤ 1 := by
        filter_upwards [((continuous_id.smul c).norm.tendsto 0).eventually_lt_const (u := 1) (by simp)] with t h
        exact ⟨s t, (w244725 (by simpa [w986238] using h)).choose_spec.2.1⟩
      filter_upwards [w978236.eventually k, (neg_zero (G := ℚ_[r]) ▸ w978236.neg).eventually k, v952861 (l := r) ‖ad D.L ℚ_[r] Z‖ (pow_pos (w575353 (l := r)) 2),
        w978236.eventually (Metric.tendsto_nhds.1 (c.tendsto 0) ε e)] with j w456038 w475049 w303567 w824431
      have hm := w232733 (L := D.L) (y := (r : ℚ_[r]) ^ j • Z) (by rw [w758509, norm_smul, norm_pow]; exact w303567.le)
      have := w760162 (w575481 n (r ^ j)) (mul_one 1)
      rw [one_mul, mul_one, one_mul, mul_one] at this
      rw [this] at hm
      rw [neg_smul] at w475049
      exact ⟨_, w986238 _ ▸ show w959722 D _ ∈ G from ⟨hm, w456038, _, w475049, w894540 (w575481 n _)⟩, by rwa [a0, dist_eq_norm] at w824431⟩
  obtain ⟨ε, e0, h⟩ := w590302.w955998 (l := r) w236842 {g | w954675 D.L g} (fun g m x w382937 => m.1.mul w382937) fun X t a h1 h2 h3 => by
    obtain ⟨y, rfl⟩ := w541783.w107538 D.mem X t a h1 h2 h3
    exact al.ge (x := y) trivial
  refine ⟨ε, e0, fun g w412269 d => Metric.mem_closure_iff.2 fun ε' e' => ?_⟩
  obtain ⟨k, m, d'⟩ := h g w412269.2 ((w015743 e0).2 d).le ε' e'
  exact ⟨k, m.2.1.1, by rwa [dist_comm, dist_eq_norm]⟩

theorem w070423 {K : Type} [Field K] [CharZero K] {h Z : w295602 D.n K} {m : ℤ} (m0 : m ≠ 0) (w : Z ∈ w654877 (ad D.L _ h) m) :
    IsNilpotent (ad D.L K Z) := by
  have e := w343292 (L := D.L) h Z
  rw [w719129.1 w, w758509] at e
  generalize ad D.L _ h = H, ad D.L _ Z = B at e
  by_contra n
  refine Set.infinite_of_injective_forall_mem (f := fun j : ℕ => (j * m : K)) (fun i j e =>
    Nat.cast_injective (mul_right_cancel₀ (Int.cast_ne_zero.2 m0) e)) (fun j => Module.End.hasEigenvalue_of_hasEigenvector
      (x := B ^ j) ⟨Module.End.mem_eigenspace_iff.2 ?_, fun z => n ⟨j, z⟩⟩)
    (Module.End.finite_hasEigenvalue (LinearMap.mulLeft K H - LinearMap.mulRight K H))
  change H * B ^ j - B ^ j * H = _
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show H * B ^ (j + 1) - B ^ (j + 1) * H = (H * B ^ j - B ^ j * H) * B + B ^ j * (H * B - B * H) by rw [pow_succ]; noncomm_ring,
      ih, ← e, smul_mul_assoc, mul_smul_comm, ← pow_succ, ← add_smul, Nat.cast_succ, add_one_mul]
theorem w305212 {h : w295602 D.n ℚ_[r]} (t : ⨆ k, w654877 (ad D.L _ h) k = ⊤) (w : Z ∈ w654877 (ad D.L _ h) 2)
    (al : ∀ W : Submodule ℚ_[r] (w295602 D.n ℚ_[r]), Z ∈ W → (∀ b, ∀ w ∈ W, ad D.L _ b *ᵥ w ∈ W) → W = ⊤) (W) (s : Lie.Sub D.L W)
    (n : ∀ Y ∈ {Y | ∃ m ≠ 0, Y ∈ w654877 (ad D.L _ h) m}, Y ∈ W) : W = ⊤ := by
  obtain ⟨U, hU⟩ : ∃ U : Submodule ℚ_[r] (w295602 D.n ℚ_[r]), ∀ x, x ∈ U ↔ ∀ W, Lie.Sub D.L W ∧
    (∀ Y ∈ {Y | ∃ m ≠ 0, Y ∈ w654877 (ad D.L _ h) m}, Y ∈ W) → x ∈ W := ⟨sInf _, fun _ => Submodule.mem_sInf⟩
  have u1 : Lie.Sub D.L U := fun x a y b => (hU _).2 fun W c => c.1 x ((hU x).1 a W c) y ((hU y).1 b W c)
  have w780697 : ∀ Y m, m ≠ 0 → Y ∈ w654877 (ad D.L _ h) m → Y ∈ U := fun Y m a b => (hU Y).2 fun W c => c.2 Y ⟨m, a, b⟩
  suffices H : ⊤ ≤ (w541783.w271790 (U : Set _) U).comap (w447472 D.L ℚ_[r]) from
    eq_top_iff.2 fun x _ => (hU x).1 ((al U (w780697 Z 2 two_ne_zero w) fun b => H (x := b) trivial).ge trivial) W ⟨s, n⟩
  refine t.ge.trans (iSup_le fun m b w841755 y my => show ad D.L _ b *ᵥ y ∈ U from ?_)
  obtain rfl | m0 := eq_or_ne m 0
  · refine ((hU y).1 my (U ⊓ U.comap (ad D.L _ b).mulVecLin) ⟨fun x a y c => ⟨u1 x a.1 y c.1, ?_⟩, fun Y ⟨m, a, c⟩ =>
      ⟨w780697 Y m a c, w780697 _ m a (w719129.2 ?_)⟩⟩).2
    · show ad D.L _ b *ᵥ ad D.L _ x *ᵥ y ∈ U
      rw [v511422]
      exact U.add_mem (u1 _ a.2 y c.1) (u1 x a.1 _ c.2)
    · rw [mulVecLin_apply, v511422, w719129.1 w841755, w719129.1 c]; simp [w611040, mulVec_smul]
  · exact u1 b (w780697 b m m0 w841755) y my

end w581521.w926680.M
